module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Universal Pure-`ℕ` Cycle-Product, Harmonic-Sum AM–GM & Weierstrass Sandwich, Exact Node-Sum Energy Conservation, and Exact `mod q^2` Markov Transition-Cost Budgets (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ k ≥ 1`, ZERO `Real.log`, ZERO Baker/PNT/Sieves)

This module develops four pure-`ℕ`/`ℤ` global cycle laws for generalized affine Syracuse maps
`2 ^ v_j * x_{j+1} = q * x_j ± c` (`∀ q ≥ 3` odd, `∀ c ≥ 1` odd, `∀ k ≥ 1`), with ZERO real
numbers, ZERO `Real.log`, ZERO `rpow`, ZERO Baker/PNT, and ZERO valley sieves:

1. **§1. Exact Pure-`ℕ` Cycle Product, Two-Sided `x_min`/`x_max` Exponential Sandwich, Pure-`ℕ`
   AM–GM / Binomial / Weierstrass Harmonic-Sum (`∑ 1 / x_j`) Sandwich, and AM–HM Cycle-Average Bound**:
   - Proves elementary integer Young (`(n+1) A^n B ≤ B^(n+1) + n A^(n+1)`), pure-`ℕ` AM–GM
     (`k^k * prodSeq a k ≤ (sumSeq a k)^k`), and pure-`ℕ` AM–HM
     (`k^2 * prodSeq x k ≤ sumSeq x k * harmNumSeq x k`) from first principles in `ℕ`/`ℤ`.
   - `exact_affine_plus_cycle_product` & `exact_affine_minus_cycle_product`:
     `2 ^ qShiftSum v k * prodSeq x k = prodSeq (fun j => q * x j ± c) k`.
   - `universal_affine_plus_xmin_xmax_exponential_sandwich` & `minus`:
     Pure-`ℕ` two-sided exponential bounds `2 ^ S * m ^ k ≤ (q * m + c) ^ k` (strict `<` on every
     non-constant cycle!) and `(q * M + c) ^ k ≤ 2 ^ S * M ^ k`, plus exact duals for `q x - c`.
   - `universal_affine_plus_harmonic_amgm_and_average_sandwich`:
     - Pure-`ℕ` AM–GM harmonic lower bound `2 ^ S * (k * P) ^ k ≤ (q * k * P + c * H) ^ k`,
     - Exact binomial harmonic upper bound `q ^ k * P + c * q ^ (k - 1) * H ≤ 2 ^ S * P` (and
       `+ c ^ k` for `2 ≤ k`, hitting **LITERAL EXACT EQUALITY** on EVERY `k = 2` cycle!),
     - Pure-`ℕ` AM–HM cycle-average lower bound `c * k ^ 2 * q ^ (k - 1) ≤ (2 ^ S - q ^ k) * sumSeq x k`
       (strict `<` for `2 ≤ k`!).
   - `universal_affine_minus_harmonic_weierstrass_and_amgm_sandwich`:
     - Pure-`ℕ` Weierstrass harmonic lower bound `q ^ k * P ≤ 2 ^ S * P + c * q ^ (k - 1) * H`,
     - Pure-`ℕ` AM–GM harmonic upper bound `2 ^ S * (k * P) ^ k ≤ (q * k * P - c * H) ^ k`.
2. **§2. Exact Global Cycle Node-Sum Energy Conservation (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ k ≥ 1`)**:
   - `exact_affine_plus_node_sum_energy_conservation` & `minus`:
     `∑_{2^v > q} (2^v - q) x_{j+1} = ∑_{2^v < q} (q - 2^v) x_{j+1} + k * c` (and exact dual `q x - c`).
3. **§3. Universal Exact `mod M` (`ord_M(2)`) Markov Transition-Cost Cycle Budget & Exact `mod 9` / `mod 25` Laws**:
   - `universal_qx_pm_one_coprime_nodes`: `Nat.Coprime q (x j)` on EVERY `q x ± 1` cycle (`∀ q ≥ 3` odd).
   - `universal_mod_transition_cost_budget`: For ANY odd `M ≥ 3` with multiplicative order `o = ord_M(2)`,
     `sumSeq (fun j => cost (x j) (x (j+1))) k ≤ qShiftSum v k` AND `o ∣ (qShiftSum v k - sumSeq cost k)`!
   - `universal_collatz_mod9_transition_budget_and_frequency_laws`: Exact `mod 9` (`o = 6`) budget on
     EVERY `3x + 1` cycle + sharp high-cost transition-frequency bounds on nontrivial `3x + 1` cycles:
     `3^k * 32^#{cost9 ≥ 6} < 5^k` (`< 14.74%`), `3^k * 16^#{cost9 ≥ 5} < 5^k` (`< 18.43%`),
     `3^k * 8^#{cost9 ≥ 4} < 5^k` (`< 24.57%`)!
   - `universal_three_x_minus_one_mod9_and_five_x_plus_one_mod25_transition_budgets`: Exact `mod 9`
     (`o = 6`) budget on EVERY `3x - 1` cycle AND exact `mod 25` (`o = 20`) budget on EVERY `5x + 1`
     cycle — hitting **LITERAL EXACT EQUALITY (`diff = 0`)** on ALL 5 genuine positive cycles!
4. **§4. Mandatory Triple Falsification & Exact Sharpness Attainments**:
   - `3x - 1 {5, 7}` & `{17..91}`, ALL 3 genuine positive `5x + 1` cycles `{1, 3}`, `{13, 33, 83}`,
     `{17, 43, 27}`, affine `k = 2` exact harmonic equalities (`3x + 7 {5, 11}`, `3x + 11 {1, 7}`),
     and `ℤ_{(2)}` rational `1`-cycle `1 / 13` (`3x + 13 {1}`) breaking `cost9Plus` and `cost9 ≥ 4`!
-/

@[expose] public section

namespace UniversalHarmonicProductEnergyAndModQSquareTheory

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory

/-! ## §0. Pure-`ℕ` Affine Chains, Products, Harmonic Numerators, and `mod 9` / `mod 25` Cost Maps -/

/-- A `k`-step positive odd affine `q x + c` Syracuse chain (`2 ^ v i * x (i + 1) = q * x i + c`). -/
def AffinePlusCycleChain (q c : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k, 0 < x i ∧ x i % 2 = 1) ∧
  (∀ i < k, 1 ≤ v i ∧ 2 ^ v i * x (i + 1) = q * x i + c)

/-- A `k`-step positive odd affine `q x - c` Syracuse chain (`2 ^ v i * x (i + 1) = q * x i - c`). -/
def AffineMinusCycleChain (q c : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k, 0 < x i ∧ x i % 2 = 1) ∧
  (∀ i < k, 1 ≤ v i ∧ c < q * x i ∧ 2 ^ v i * x (i + 1) = q * x i - c)

/-- Pure-`ℕ` finite prefix sum `∑_{j=0}^{k-1} f j`. -/
def sumSeq (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumSeq f k + f k

/-- Pure-`ℕ` finite prefix product `∏_{j=0}^{k-1} f j`. -/
def prodSeq (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prodSeq f k * f k

/-- Pure-`ℕ` numerator of `∑_{j=0}^{k-1} 1 / x j` over common denominator `prodSeq x k`,
recursively `harmNumSeq x (k + 1) = harmNumSeq x k * x k + prodSeq x k`. -/
def harmNumSeq (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => harmNumSeq x k * x k + prodSeq x k

/-- Exact minimal positive shift `r ∈ {1..6}` solving `2 ^ r * b ≡ 3 * a + 1 (mod 9)` (`3 ∤ a, b`). -/
def cost9Plus (a b : ℕ) : ℕ :=
  if a % 3 = 1 then
    match b % 9 with | 2 => 1 | 1 => 2 | 5 => 3 | 7 => 4 | 8 => 5 | 4 => 6 | _ => 1
  else
    match b % 9 with | 8 => 1 | 4 => 2 | 2 => 3 | 1 => 4 | 5 => 5 | 7 => 6 | _ => 1

/-- Exact minimal positive shift `r ∈ {1..6}` solving `2 ^ r * b ≡ 3 * a - 1 (mod 9)` (`3 ∤ a, b`). -/
def cost9Minus (a b : ℕ) : ℕ :=
  if a % 3 = 1 then
    match b % 9 with | 1 => 1 | 5 => 2 | 7 => 3 | 8 => 4 | 4 => 5 | 2 => 6 | _ => 1
  else
    match b % 9 with | 7 => 1 | 8 => 2 | 4 => 3 | 2 => 4 | 1 => 5 | 5 => 6 | _ => 1

/-- Recursive minimal `r ∈ {1..bound}` satisfying `(2 ^ r * bm) % M = rhs` (returns `0` if none). -/
def findMinShiftModAux (M rhs bm : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let prev := findMinShiftModAux M rhs bm r
    if prev ≠ 0 then prev
    else if (2 ^ (r + 1) * bm) % M = rhs then r + 1 else 0

/-- Exact minimal positive shift `r ∈ {1..20}` solving `2 ^ r * b ≡ 5 * a + 1 (mod 25)` (`5 ∤ b`). -/
def cost25Plus (a b : ℕ) : ℕ :=
  findMinShiftModAux 25 ((5 * (a % 5) + 1) % 25) (b % 25) 20

/-- Number of transitions `j < k` whose `cost (x j) (x (j + 1))` is at least `t`. -/
def countCostGe (t : ℕ) (cost : ℕ → ℕ → ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countCostGe t cost x k + if t ≤ cost (x k) (x (k + 1)) then 1 else 0

/-! ### Private Arithmetic Helpers for `sumSeq`, `prodSeq`, `harmNumSeq`, AM–GM, and AM–HM -/

private theorem sumSeq_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → sumSeq f k = sumSeq g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [sumSeq]
    rw [sumSeq_congr k (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]

private theorem sumSeq_add (f g : ℕ → ℕ) :
    ∀ k, sumSeq (fun j => f j + g j) k = sumSeq f k + sumSeq g k
  | 0 => rfl
  | k + 1 => by simp only [sumSeq, sumSeq_add f g k]; omega

private theorem sumSeq_const (c : ℕ) :
    ∀ k, sumSeq (fun _ => c) k = k * c
  | 0 => by simp [sumSeq]
  | k + 1 => by simp only [sumSeq, sumSeq_const c k, Nat.succ_mul]

private theorem sumSeq_mul_left (c : ℕ) (f : ℕ → ℕ) :
    ∀ k, sumSeq (fun j => c * f j) k = c * sumSeq f k
  | 0 => by simp [sumSeq]
  | k + 1 => by simp only [sumSeq, sumSeq_mul_left c f k, Nat.mul_add]

private theorem sumSeq_le_sumSeq {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j ≤ g j) → sumSeq f k ≤ sumSeq g k
  | 0, _ => le_rfl
  | k + 1, h => by
    simp only [sumSeq]
    have h1 := sumSeq_le_sumSeq k (fun j hj => h j (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem sumSeq_shift_one {f : ℕ → ℕ} {k : ℕ} (hcyc : f k = f 0) :
    sumSeq (fun j => f (j + 1)) k = sumSeq f k := by
  have hgen : ∀ n, sumSeq (fun j => f (j + 1)) n + f 0 = sumSeq f n + f n := by
    intro n; induction n with
    | zero => simp [sumSeq]
    | succ n ih => simp only [sumSeq]; omega
  have h := hgen k
  rw [hcyc] at h; omega

private theorem qShiftSum_eq_sumSeq (v : ℕ → ℕ) :
    ∀ k, qShiftSum v k = sumSeq v k
  | 0 => rfl
  | k + 1 => by simp only [qShiftSum, sumSeq, qShiftSum_eq_sumSeq v k]

private theorem prodSeq_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → prodSeq f k = prodSeq g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [prodSeq]
    rw [prodSeq_congr k (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]

private theorem prodSeq_mul (f g : ℕ → ℕ) :
    ∀ k, prodSeq (fun j => f j * g j) k = prodSeq f k * prodSeq g k
  | 0 => by simp [prodSeq]
  | k + 1 => by simp only [prodSeq, prodSeq_mul f g k]; ring

private theorem prodSeq_const (c : ℕ) :
    ∀ k, prodSeq (fun _ => c) k = c ^ k
  | 0 => rfl
  | k + 1 => by simp only [prodSeq, prodSeq_const c k, pow_succ]

private theorem prodSeq_pos {f : ℕ → ℕ} :
    ∀ k, (∀ j < k, 0 < f j) → 0 < prodSeq f k
  | 0, _ => Nat.one_pos
  | k + 1, h => by
    simp only [prodSeq]
    exact Nat.mul_pos (prodSeq_pos k (fun j hj => h j (by omega))) (h k (Nat.lt_succ_self k))

private theorem prodSeq_le_prodSeq {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j ≤ g j) → prodSeq f k ≤ prodSeq g k
  | 0, _ => le_rfl
  | k + 1, h => by
    simp only [prodSeq]
    exact Nat.mul_le_mul (prodSeq_le_prodSeq k (fun j hj => h j (by omega))) (h k (Nat.lt_succ_self k))

private theorem prodSeq_lt_prodSeq {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, 0 < g j) → (∀ j < k, f j ≤ g j) → (∃ j < k, f j < g j) →
      prodSeq f k < prodSeq g k
  | 0, _, _, ⟨j, hj, _⟩ => by omega
  | k + 1, hgpos, hle, ⟨j, hjk, hlt⟩ => by
    simp only [prodSeq]
    by_cases hjeq : j = k
    · subst hjeq
      have h1 : prodSeq f j ≤ prodSeq g j := prodSeq_le_prodSeq j (fun i hi => hle i (by omega))
      have hp : 0 < prodSeq g j := prodSeq_pos j (fun i hi => hgpos i (by omega))
      exact lt_of_le_of_lt (Nat.mul_le_mul_right (f j) h1) (Nat.mul_lt_mul_of_pos_left hlt hp)
    · have h1 : prodSeq f k < prodSeq g k :=
        prodSeq_lt_prodSeq k (fun i hi => hgpos i (by omega)) (fun i hi => hle i (by omega)) ⟨j, by omega, hlt⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (prodSeq f k) (hle k (Nat.lt_succ_self k)))
        (Nat.mul_lt_mul_of_pos_right h1 (hgpos k (Nat.lt_succ_self k)))

private theorem prodSeq_two_pow (v : ℕ → ℕ) :
    ∀ k, prodSeq (fun j => 2 ^ v j) k = 2 ^ qShiftSum v k
  | 0 => rfl
  | k + 1 => by simp only [prodSeq, qShiftSum, prodSeq_two_pow v k, pow_add]

private theorem prodSeq_shift_one {f : ℕ → ℕ} {k : ℕ} (hcyc : f k = f 0) (hf0 : 0 < f 0) :
    prodSeq (fun j => f (j + 1)) k = prodSeq f k := by
  have hgen : ∀ n, prodSeq (fun j => f (j + 1)) n * f 0 = prodSeq f n * f n := by
    intro n; induction n with
    | zero => simp [prodSeq]
    | succ n ih =>
      simp only [prodSeq]
      calc prodSeq (fun j => f (j + 1)) n * f (n + 1) * f 0
          = prodSeq (fun j => f (j + 1)) n * f 0 * f (n + 1) := by ring
        _ = prodSeq f n * f n * f (n + 1) := by rw [ih]
  have h := hgen k
  rw [hcyc] at h
  exact Nat.eq_of_mul_eq_mul_right hf0 h

/-- Elementary pure-`ℤ` Young / Bernoulli inequality: `(n + 1) A^n B ≤ B^(n + 1) + n A^(n + 1)`. -/
private theorem young_ineq_int (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ n : ℕ, ((n : ℤ) + 1) * A ^ n * B ≤ B ^ (n + 1) + (n : ℤ) * A ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := young_ineq_int A B hA hB n
    have hAn : 0 ≤ A ^ n := pow_nonneg hA n
    have hBmul : ((n : ℤ) + 1) * A ^ n * B * B ≤ (B ^ (n + 1) + (n : ℤ) * A ^ (n + 1)) * B :=
      mul_le_mul_of_nonneg_right ih hB
    have hsq : 0 ≤ ((n : ℤ) + 1) * A ^ n * (B - A) ^ 2 := by
      have h1 : 0 ≤ ((n : ℤ) + 1) * A ^ n := by positivity
      exact mul_nonneg h1 (sq_nonneg (B - A))
    have hpowA : A ^ (n + 1) = A ^ n * A := pow_succ A n
    have hpowA2 : A ^ (n + 2) = A ^ n * A * A := by rw [pow_succ, pow_succ]
    have hpowB2 : B ^ (n + 2) = B ^ (n + 1) * B := pow_succ B (n + 1)
    push_cast
    rw [hpowB2, hpowA2, hpowA]
    rw [hpowA] at hBmul
    linarith [show ((n : ℤ) + 1) * A ^ n * (B - A) ^ 2 =
        ((n : ℤ) + 1) * A ^ n * B * B - 2 * ((n : ℤ) + 1) * (A ^ n * A) * B +
        ((n : ℤ) + 1) * (A ^ n * A * A) by ring,
      show (B ^ (n + 1) + (n : ℤ) * (A ^ n * A)) * B =
        B ^ (n + 1) * B + (n : ℤ) * (A ^ n * A) * B by ring]

/-- Pure-`ℕ` AM–GM inequality: `k ^ k * prodSeq a k ≤ (sumSeq a k) ^ k` (`∀ a : ℕ → ℕ, ∀ k : ℕ`). -/
private theorem am_gm_nat (a : ℕ → ℕ) :
    ∀ k : ℕ, k ^ k * prodSeq a k ≤ (sumSeq a k) ^ k
  | 0 => by simp [prodSeq, sumSeq]
  | 1 => by simp [prodSeq, sumSeq]
  | k + 1 + 1 => by
    set m := k + 1
    have hm_pos : 0 < m := Nat.succ_pos k
    have ih : m ^ m * prodSeq a m ≤ (sumSeq a m) ^ m := am_gm_nat a m
    set S := sumSeq a m
    set b := a m
    set P := prodSeq a m
    -- Apply `young_ineq_int` to `A = (m + 1) * S`, `B = m * (S + b)`, exponent `m`:
    have hy := young_ineq_int (((m : ℤ) + 1) * (S : ℤ)) ((m : ℤ) * ((S : ℤ) + (b : ℤ)))
      (by positivity) (by positivity) m
    have hstep_z : (m : ℤ) * ((m : ℤ) + 1) ^ (m + 1) * (S : ℤ) ^ m * (b : ℤ) ≤
        (m : ℤ) * (m : ℤ) ^ m * ((S : ℤ) + (b : ℤ)) ^ (m + 1) := by
      have h1 : ((m : ℤ) + 1) * (((m : ℤ) + 1) * (S : ℤ)) ^ m * ((m : ℤ) * ((S : ℤ) + (b : ℤ))) -
          (m : ℤ) * (((m : ℤ) + 1) * (S : ℤ)) ^ (m + 1) =
          (m : ℤ) * ((m : ℤ) + 1) ^ (m + 1) * (S : ℤ) ^ m * (b : ℤ) := by
        rw [mul_pow, mul_pow, pow_succ ((m : ℤ) + 1) m, pow_succ (S : ℤ) m]; ring
      have h2 : ((m : ℤ) * ((S : ℤ) + (b : ℤ))) ^ (m + 1) =
          (m : ℤ) * (m : ℤ) ^ m * ((S : ℤ) + (b : ℤ)) ^ (m + 1) := by
        rw [mul_pow, pow_succ (m : ℤ) m]; ring
      linarith
    have hstep_nat : m * ((m + 1) ^ (m + 1) * S ^ m * b) ≤ m * (m ^ m * (S + b) ^ (m + 1)) := by
      have : ((m * ((m + 1) ^ (m + 1) * S ^ m * b) : ℕ) : ℤ) ≤
          ((m * (m ^ m * (S + b) ^ (m + 1)) : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have hstep : (m + 1) ^ (m + 1) * S ^ m * b ≤ m ^ m * (S + b) ^ (m + 1) :=
      Nat.le_of_mul_le_mul_left hstep_nat hm_pos
    have hmm_pos : 0 < m ^ m := Nat.pow_pos hm_pos
    have hmul : m ^ m * ((m + 1) ^ (m + 1) * (P * b)) ≤ m ^ m * (S + b) ^ (m + 1) := by
      calc m ^ m * ((m + 1) ^ (m + 1) * (P * b))
          = (m + 1) ^ (m + 1) * (m ^ m * P) * b := by ring
        _ ≤ (m + 1) ^ (m + 1) * S ^ m * b :=
            Nat.mul_le_mul_right b (Nat.mul_le_mul_left ((m + 1) ^ (m + 1)) ih)
        _ ≤ m ^ m * (S + b) ^ (m + 1) := hstep
    have hfin := Nat.le_of_mul_le_mul_left hmul hmm_pos
    simpa [prodSeq, sumSeq, m, S, b, P] using hfin

/-- Pure-`ℕ` AM–HM inequality: `k ^ 2 * prodSeq x k ≤ sumSeq x k * harmNumSeq x k`. -/
private theorem am_hm_nat (x : ℕ → ℕ) :
    ∀ k : ℕ, (∀ j < k, 0 < x j) → k ^ 2 * prodSeq x k ≤ sumSeq x k * harmNumSeq x k
  | 0, _ => by simp [prodSeq, sumSeq, harmNumSeq]
  | 1, _ => by simp [prodSeq, sumSeq, harmNumSeq]
  | k + 1 + 1, hx => by
    set m := k + 1
    have ih := am_hm_nat x m (fun j hj => hx j (by omega))
    set P := prodSeq x m
    set S := sumSeq x m
    set H := harmNumSeq x m
    set y := x m
    have hPpos : 0 < P := prodSeq_pos m (fun j hj => hx j (by omega))
    have hHpos : 0 < H := by
      dsimp only [H, m]
      simp only [harmNumSeq]
      have hPk : 0 < prodSeq x k := prodSeq_pos k (fun j hj => hx j (by omega))
      omega
    have hcross : 2 * m * y * P ≤ y ^ 2 * H + S * P := by
      have hid : (H : ℤ) * ((y : ℤ) ^ 2 * (H : ℤ) + (S : ℤ) * (P : ℤ) - 2 * (m : ℤ) * (y : ℤ) * (P : ℤ)) =
          ((y : ℤ) * (H : ℤ) - (m : ℤ) * (P : ℤ)) ^ 2 + (P : ℤ) * ((S : ℤ) * (H : ℤ) - (m : ℤ) ^ 2 * (P : ℤ)) := by
        ring
      have hih_z : (m : ℤ) ^ 2 * (P : ℤ) ≤ (S : ℤ) * (H : ℤ) := by exact_mod_cast ih
      have hnn : 0 ≤ (H : ℤ) * ((y : ℤ) ^ 2 * (H : ℤ) + (S : ℤ) * (P : ℤ) - 2 * (m : ℤ) * (y : ℤ) * (P : ℤ)) := by
        rw [hid]; nlinarith [sq_nonneg ((y : ℤ) * (H : ℤ) - (m : ℤ) * (P : ℤ))]
      have hHz : (0 : ℤ) < (H : ℤ) := by omega
      have hdiff : 0 ≤ (y : ℤ) ^ 2 * (H : ℤ) + (S : ℤ) * (P : ℤ) - 2 * (m : ℤ) * (y : ℤ) * (P : ℤ) := by nlinarith
      have hle_z : ((2 * m * y * P : ℕ) : ℤ) ≤ ((y ^ 2 * H + S * P : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast hle_z
    have hstep : (m + 1) ^ 2 * (P * y) ≤ (S + y) * (H * y + P) := by
      have h1 : (m + 1) ^ 2 * (P * y) = m ^ 2 * P * y + 2 * m * y * P + y * P := by ring
      have h2 : (S + y) * (H * y + P) = S * H * y + (y ^ 2 * H + S * P) + y * P := by ring
      rw [h1, h2]
      have h3 : m ^ 2 * P * y ≤ S * H * y := Nat.mul_le_mul_right y ih
      omega
    simpa [prodSeq, sumSeq, harmNumSeq, m, P, S, H, y] using hstep

/-- Exact divisibility and quotient-sum representation of `harmNumSeq x k`:
for positive `x`, `x j ∣ prodSeq x k` for every `j < k` AND `sumSeq (fun j => prodSeq x k / x j) k = harmNumSeq x k`. -/
private theorem harmNumSeq_eq_sumSeq_div (x : ℕ → ℕ) :
    ∀ k, (∀ j < k, 0 < x j) →
      (∀ j < k, x j ∣ prodSeq x k) ∧
      sumSeq (fun j => prodSeq x k / x j) k = harmNumSeq x k
  | 0, _ => ⟨fun _ hj => by omega, rfl⟩
  | k + 1, hx => by
    obtain ⟨hdvd_prev, hsum_prev⟩ := harmNumSeq_eq_sumSeq_div x k (fun j hj => hx j (by omega))
    have hdvd : ∀ j < k + 1, x j ∣ prodSeq x (k + 1) := by
      intro j hj
      simp only [prodSeq]
      by_cases hjk : j = k
      · subst hjk; exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (hdvd_prev j (by omega)) (x k)
    refine ⟨hdvd, ?_⟩
    simp only [sumSeq, harmNumSeq, prodSeq]
    have hlast : prodSeq x k * x k / x k = prodSeq x k := Nat.mul_div_cancel _ (hx k (Nat.lt_succ_self k))
    have hprefix : sumSeq (fun j => prodSeq x k * x k / x j) k = sumSeq (fun j => prodSeq x k / x j) k * x k := by
      have hpt : ∀ j < k, prodSeq x k * x k / x j = (prodSeq x k / x j) * x k := by
        intro j hj
        obtain ⟨t, ht⟩ := hdvd_prev j hj
        have hxj : 0 < x j := hx j (by omega)
        rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hxj, Nat.mul_div_cancel_left _ hxj]
      rw [sumSeq_congr k hpt]
      have hcomm : sumSeq (fun j => (prodSeq x k / x j) * x k) k =
          sumSeq (fun j => x k * (prodSeq x k / x j)) k := sumSeq_congr k (fun j _ => mul_comm _ _)
      rw [hcomm, sumSeq_mul_left, mul_comm]
    rw [hlast, hprefix, hsum_prev]

/-- Exact pure-`ℕ` binomial lower bound on `prodSeq (fun j => q * x j + c) k`:
1. For `1 ≤ k`: `q ^ k * prodSeq x k + c * q ^ (k - 1) * harmNumSeq x k ≤ prodSeq (fun j => q * x j + c) k`,
2. For `2 ≤ k`: `q ^ k * prodSeq x k + c * q ^ (k - 1) * harmNumSeq x k + c ^ k ≤ prodSeq (fun j => q * x j + c) k`. -/
private theorem prodSeq_linear_plus_lower (q c : ℕ) (x : ℕ → ℕ) :
    ∀ k, (1 ≤ k → q ^ k * prodSeq x k + c * q ^ (k - 1) * harmNumSeq x k ≤ prodSeq (fun j => q * x j + c) k) ∧
         (2 ≤ k → q ^ k * prodSeq x k + c * q ^ (k - 1) * harmNumSeq x k + c ^ k ≤ prodSeq (fun j => q * x j + c) k)
  | 0 => ⟨fun h => by omega, fun h => by omega⟩
  | 1 => ⟨fun _ => by simp [prodSeq, harmNumSeq], fun h => by omega⟩
  | 2 => ⟨fun _ => by
      simp only [prodSeq, harmNumSeq, show (2 : ℕ) - 1 = 1 by decide]
      have : q ^ 2 * (1 * x 0 * x 1) + c * q ^ 1 * ((0 * x 0 + 1) * x 1 + 1 * x 0) + c ^ 2 =
          1 * (q * x 0 + c) * (q * x 1 + c) := by ring
      omega,
    fun _ => by
      simp only [prodSeq, harmNumSeq, show (2 : ℕ) - 1 = 1 by decide]
      have : q ^ 2 * (1 * x 0 * x 1) + c * q ^ 1 * ((0 * x 0 + 1) * x 1 + 1 * x 0) + c ^ 2 =
          1 * (q * x 0 + c) * (q * x 1 + c) := by ring
      omega⟩
  | k + 3 => by
    set m := k + 2
    have ihm := (prodSeq_linear_plus_lower q c x m).2 (by omega)
    have hstep : q ^ (m + 1) * prodSeq x (m + 1) + c * q ^ m * harmNumSeq x (m + 1) + c ^ (m + 1) ≤
        prodSeq (fun j => q * x j + c) (m + 1) := by
      simp only [prodSeq, harmNumSeq]
      have hmul : (q ^ m * prodSeq x m + c * q ^ (m - 1) * harmNumSeq x m + c ^ m) * (q * x m + c) ≤
          prodSeq (fun j => q * x j + c) m * (q * x m + c) :=
        Nat.mul_le_mul_right (q * x m + c) ihm
      have hqm : q * q ^ (m - 1) = q ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hexp : (q ^ m * prodSeq x m + c * q ^ (m - 1) * harmNumSeq x m + c ^ m) * (q * x m + c) =
          q ^ (m + 1) * (prodSeq x m * x m) + c * q ^ m * (harmNumSeq x m * x m + prodSeq x m) + c ^ (m + 1) +
          (c ^ 2 * q ^ (m - 1) * harmNumSeq x m + c ^ m * q * x m) := by
        calc (q ^ m * prodSeq x m + c * q ^ (m - 1) * harmNumSeq x m + c ^ m) * (q * x m + c)
            = (q ^ m * q) * (prodSeq x m * x m) + c * (q * q ^ (m - 1)) * (harmNumSeq x m * x m) +
              c * q ^ m * prodSeq x m + (c ^ m * c) +
              (c ^ 2 * q ^ (m - 1) * harmNumSeq x m + c ^ m * q * x m) := by ring
          _ = q ^ (m + 1) * (prodSeq x m * x m) + c * q ^ m * (harmNumSeq x m * x m + prodSeq x m) +
              c ^ (m + 1) + (c ^ 2 * q ^ (m - 1) * harmNumSeq x m + c ^ m * q * x m) := by
              rw [hqm, ← pow_succ q m, ← pow_succ c m]; ring
      omega
    exact ⟨fun _ => le_trans (Nat.le_add_right _ _) hstep, fun _ => hstep⟩

/-- Exact pure-`ℕ` Weierstrass product inequality on `prodSeq (fun j => q * x j - c) k`:
for `1 ≤ k` and `∀ j < k, c ≤ q * x j`,
`q ^ k * prodSeq x k ≤ prodSeq (fun j => q * x j - c) k + c * q ^ (k - 1) * harmNumSeq x k`. -/
private theorem prodSeq_linear_minus_weierstrass (q c : ℕ) (x : ℕ → ℕ) :
    ∀ k, 1 ≤ k → (∀ j < k, c ≤ q * x j) →
      q ^ k * prodSeq x k ≤ prodSeq (fun j => q * x j - c) k + c * q ^ (k - 1) * harmNumSeq x k
  | 0, hk, _ => by omega
  | 1, _, hle => by
    simp only [prodSeq, harmNumSeq, pow_one, Nat.sub_self, pow_zero, one_mul, zero_mul, zero_add, mul_one]
    have := hle 0 (by decide); omega
  | k + 2, _, hle => by
    set m := k + 1
    have ih := prodSeq_linear_minus_weierstrass q c x m (by omega) (fun j hj => hle j (by omega))
    have hxm : c ≤ q * x m := hle m (Nat.lt_succ_self m)
    set P := prodSeq x m
    set Q := prodSeq (fun j => q * x j - c) m
    set H := harmNumSeq x m
    have hih_z : (q : ℤ) ^ m * (P : ℤ) ≤ (Q : ℤ) + (c : ℤ) * (q : ℤ) ^ (m - 1) * (H : ℤ) := by
      exact_mod_cast ih
    have hqm_z : (q : ℤ) * (q : ℤ) ^ (m - 1) = (q : ℤ) ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hqxm_nn : (0 : ℤ) ≤ (q : ℤ) * (x m : ℤ) - (c : ℤ) := by
      have : (c : ℤ) ≤ (q : ℤ) * (x m : ℤ) := by exact_mod_cast hxm
      linarith
    have hid : ((q : ℤ) * (x m : ℤ) - (c : ℤ)) * (Q : ℤ) +
        (c : ℤ) * (q : ℤ) ^ m * ((H : ℤ) * (x m : ℤ) + (P : ℤ)) -
        (q : ℤ) ^ (m + 1) * ((P : ℤ) * (x m : ℤ)) =
        ((q : ℤ) * (x m : ℤ) - (c : ℤ)) * ((Q : ℤ) + (c : ℤ) * (q : ℤ) ^ (m - 1) * (H : ℤ) - (q : ℤ) ^ m * (P : ℤ)) +
        (c : ℤ) ^ 2 * (q : ℤ) ^ (m - 1) * (H : ℤ) := by
      calc ((q : ℤ) * (x m : ℤ) - (c : ℤ)) * (Q : ℤ) +
            (c : ℤ) * (q : ℤ) ^ m * ((H : ℤ) * (x m : ℤ) + (P : ℤ)) -
            (q : ℤ) ^ (m + 1) * ((P : ℤ) * (x m : ℤ))
          = ((q : ℤ) * (x m : ℤ) - (c : ℤ)) * (Q : ℤ) +
            (c : ℤ) * ((q : ℤ) * (q : ℤ) ^ (m - 1)) * (H : ℤ) * (x m : ℤ) +
            (c : ℤ) * (q : ℤ) ^ m * (P : ℤ) -
            ((q : ℤ) ^ m * (q : ℤ)) * ((P : ℤ) * (x m : ℤ)) := by rw [hqm_z, pow_succ (q : ℤ) m]; ring
        _ = ((q : ℤ) * (x m : ℤ) - (c : ℤ)) * ((Q : ℤ) + (c : ℤ) * (q : ℤ) ^ (m - 1) * (H : ℤ) - (q : ℤ) ^ m * (P : ℤ)) +
            (c : ℤ) ^ 2 * (q : ℤ) ^ (m - 1) * (H : ℤ) := by ring
    have hnn : 0 ≤ ((q : ℤ) * (x m : ℤ) - (c : ℤ)) * (Q : ℤ) +
        (c : ℤ) * (q : ℤ) ^ m * ((H : ℤ) * (x m : ℤ) + (P : ℤ)) -
        (q : ℤ) ^ (m + 1) * ((P : ℤ) * (x m : ℤ)) := by
      rw [hid]
      have h1 : 0 ≤ ((q : ℤ) * (x m : ℤ) - (c : ℤ)) *
          ((Q : ℤ) + (c : ℤ) * (q : ℤ) ^ (m - 1) * (H : ℤ) - (q : ℤ) ^ m * (P : ℤ)) :=
        mul_nonneg hqxm_nn (by linarith)
      have h2 : 0 ≤ (c : ℤ) ^ 2 * (q : ℤ) ^ (m - 1) * (H : ℤ) := by positivity
      linarith
    have hsub_z : ((q * x m - c : ℕ) : ℤ) = (q : ℤ) * (x m : ℤ) - (c : ℤ) := by
      rw [Nat.cast_sub hxm]; push_cast; rfl
    have hfin_z : ((q ^ (m + 1) * (P * x m) : ℕ) : ℤ) ≤
        ((Q * (q * x m - c) + c * q ^ m * (H * x m + P) : ℕ) : ℤ) := by
      push_cast [hsub_z]; linarith
    have hfin : q ^ (m + 1) * (P * x m) ≤ Q * (q * x m - c) + c * q ^ m * (H * x m + P) := by
      exact_mod_cast hfin_z
    simpa [prodSeq, harmNumSeq, m, P, Q, H] using hfin

/-! ## §1. Exact Cycle Products, `x_min`/`x_max` Exponential Sandwiches, & Pure-`ℕ` Harmonic/Average Laws -/

section CycleProductAndHarmonicSandwich

/-- **EXACT UNIVERSAL `q x + c` CYCLE-PRODUCT IDENTITY (`∀ q, c, k`)**:
On EVERY positive `k`-step `q x + c` cycle (`x k = x 0`):
**`2 ^ qShiftSum v k * prodSeq x k = prodSeq (fun j => q * x j + c) k`**! -/
theorem exact_affine_plus_cycle_product {q c k : ℕ} {x v : ℕ → ℕ}
    (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0) :
    2 ^ qShiftSum v k * prodSeq x k = prodSeq (fun j => q * x j + c) k := by
  have hshift := prodSeq_shift_one (f := x) (k := k) hcyc (hchain.1 0 (Nat.zero_le k)).1
  rw [← hshift, ← prodSeq_two_pow, ← prodSeq_mul]
  exact prodSeq_congr k (fun j hj => (hchain.2 j hj).2)

/-- **EXACT UNIVERSAL `q x - c` CYCLE-PRODUCT IDENTITY (`∀ q, c, k`)**:
On EVERY positive `k`-step `q x - c` cycle (`x k = x 0`):
**`2 ^ qShiftSum v k * prodSeq x k = prodSeq (fun j => q * x j - c) k`**! -/
theorem exact_affine_minus_cycle_product {q c k : ℕ} {x v : ℕ → ℕ}
    (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0) :
    2 ^ qShiftSum v k * prodSeq x k = prodSeq (fun j => q * x j - c) k := by
  have hshift := prodSeq_shift_one (f := x) (k := k) hcyc (hchain.1 0 (Nat.zero_le k)).1
  rw [← hshift, ← prodSeq_two_pow, ← prodSeq_mul]
  exact prodSeq_congr k (fun j hj => (hchain.2 j hj).2.2)

/-- **UNIVERSAL PURE-`ℕ` `x_min` / `x_max` EXPONENTIAL SANDWICH (`q x + c`, `∀ q, c, k`, ZERO `Real.log`)**:
On EVERY positive `k`-step `q x + c` cycle (`x k = x 0`):
1. If `∀ j < k, m ≤ x j`: **`2 ^ S * m ^ k ≤ (q * m + c) ^ k`** (strict `<` if `0 < c ∧ 0 < m ∧ ∃ j < k, m < x j`!),
2. If `∀ j < k, x j ≤ M`: **`(q * M + c) ^ k ≤ 2 ^ S * M ^ k`** (strict `<` if `0 < c ∧ ∃ j < k, x j < M`!). -/
theorem universal_affine_plus_xmin_xmax_exponential_sandwich {q c k m M : ℕ} {x v : ℕ → ℕ}
    (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0)
    (hm : ∀ j < k, m ≤ x j) (hM : ∀ j < k, x j ≤ M) :
    2 ^ qShiftSum v k * m ^ k ≤ (q * m + c) ^ k ∧
    (q * M + c) ^ k ≤ 2 ^ qShiftSum v k * M ^ k ∧
    (0 < c → 0 < m → (∃ j < k, m < x j) → 2 ^ qShiftSum v k * m ^ k < (q * m + c) ^ k) ∧
    (0 < c → (∃ j < k, x j < M) → (q * M + c) ^ k < 2 ^ qShiftSum v k * M ^ k) := by
  have hprod := exact_affine_plus_cycle_product hchain hcyc
  have hPpos : 0 < prodSeq x k := prodSeq_pos k (fun j hj => (hchain.1 j (by omega)).1)
  have hlow_step : ∀ j < k, (q * x j + c) * m ≤ x j * (q * m + c) := by
    intro j hj
    have hmj := hm j hj
    have h1 : (q * x j + c) * m = q * x j * m + c * m := by ring
    have h2 : x j * (q * m + c) = q * x j * m + c * x j := by ring
    rw [h1, h2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left c hmj) _
  have hhi_step : ∀ j < k, x j * (q * M + c) ≤ (q * x j + c) * M := by
    intro j hj
    have hjM := hM j hj
    have h1 : x j * (q * M + c) = q * x j * M + c * x j := by ring
    have h2 : (q * x j + c) * M = q * x j * M + c * M := by ring
    rw [h1, h2]; exact Nat.add_le_add_left (Nat.mul_le_mul_left c hjM) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmul : prodSeq x k * (2 ^ qShiftSum v k * m ^ k) ≤ prodSeq x k * (q * m + c) ^ k := by
      calc prodSeq x k * (2 ^ qShiftSum v k * m ^ k)
          = (2 ^ qShiftSum v k * prodSeq x k) * m ^ k := by ring
        _ = prodSeq (fun j => q * x j + c) k * prodSeq (fun _ => m) k := by rw [hprod, prodSeq_const]
        _ = prodSeq (fun j => (q * x j + c) * m) k := (prodSeq_mul _ _ k).symm
        _ ≤ prodSeq (fun j => x j * (q * m + c)) k := prodSeq_le_prodSeq k hlow_step
        _ = prodSeq x k * prodSeq (fun _ => q * m + c) k := prodSeq_mul _ _ k
        _ = prodSeq x k * (q * m + c) ^ k := by rw [prodSeq_const]
    exact Nat.le_of_mul_le_mul_left hmul hPpos
  · have hmul : prodSeq x k * (q * M + c) ^ k ≤ prodSeq x k * (2 ^ qShiftSum v k * M ^ k) := by
      calc prodSeq x k * (q * M + c) ^ k
          = prodSeq x k * prodSeq (fun _ => q * M + c) k := by rw [prodSeq_const]
        _ = prodSeq (fun j => x j * (q * M + c)) k := (prodSeq_mul _ _ k).symm
        _ ≤ prodSeq (fun j => (q * x j + c) * M) k := prodSeq_le_prodSeq k hhi_step
        _ = prodSeq (fun j => q * x j + c) k * prodSeq (fun _ => M) k := prodSeq_mul _ _ k
        _ = (2 ^ qShiftSum v k * prodSeq x k) * M ^ k := by rw [hprod, prodSeq_const]
        _ = prodSeq x k * (2 ^ qShiftSum v k * M ^ k) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hPpos
  · intro hc _ ⟨j, hjk, hmj_lt⟩
    have hstrict : (q * x j + c) * m < x j * (q * m + c) := by
      have h1 : (q * x j + c) * m = q * x j * m + c * m := by ring
      have h2 : x j * (q * m + c) = q * x j * m + c * x j := by ring
      rw [h1, h2]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hmj_lt hc) _
    have hmul : prodSeq x k * (2 ^ qShiftSum v k * m ^ k) < prodSeq x k * (q * m + c) ^ k := by
      calc prodSeq x k * (2 ^ qShiftSum v k * m ^ k)
          = prodSeq (fun j => (q * x j + c) * m) k := by rw [prodSeq_mul, prodSeq_const, ← hprod]; ring
        _ < prodSeq (fun j => x j * (q * m + c)) k :=
            prodSeq_lt_prodSeq k (fun i hi => Nat.mul_pos (hchain.1 i (by omega)).1 (by omega))
              hlow_step ⟨j, hjk, hstrict⟩
        _ = prodSeq x k * (q * m + c) ^ k := by rw [prodSeq_mul, prodSeq_const]
    exact Nat.lt_of_mul_lt_mul_left hmul
  · intro hc ⟨j, hjk, hjM_lt⟩
    have hMpos : 0 < M := by have := (hchain.1 j (by omega)).1; omega
    have hstrict : x j * (q * M + c) < (q * x j + c) * M := by
      have h1 : x j * (q * M + c) = q * x j * M + c * x j := by ring
      have h2 : (q * x j + c) * M = q * x j * M + c * M := by ring
      rw [h1, h2]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hjM_lt hc) _
    have hmul : prodSeq x k * (q * M + c) ^ k < prodSeq x k * (2 ^ qShiftSum v k * M ^ k) := by
      calc prodSeq x k * (q * M + c) ^ k
          = prodSeq (fun j => x j * (q * M + c)) k := by rw [prodSeq_mul, prodSeq_const]
        _ < prodSeq (fun j => (q * x j + c) * M) k :=
            prodSeq_lt_prodSeq k (fun i _ => Nat.mul_pos (by omega) hMpos)
              hhi_step ⟨j, hjk, hstrict⟩
        _ = prodSeq x k * (2 ^ qShiftSum v k * M ^ k) := by rw [prodSeq_mul, prodSeq_const, ← hprod]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **UNIVERSAL PURE-`ℕ` `x_min` / `x_max` EXPONENTIAL SANDWICH (`q x - c`, `∀ q, c, k`, ZERO `Real.log`)**:
On EVERY positive `k`-step `q x - c` cycle (`x k = x 0`):
1. If `∀ j < k, m ≤ x j` and `c ≤ q * m`: **`(q * m - c) ^ k ≤ 2 ^ S * m ^ k`**,
2. If `∀ j < k, x j ≤ M` and `c ≤ q * M`: **`2 ^ S * M ^ k ≤ (q * M - c) ^ k`**. -/
theorem universal_affine_minus_xmin_xmax_exponential_sandwich {q c k m M : ℕ} {x v : ℕ → ℕ}
    (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0)
    (hm : ∀ j < k, m ≤ x j) (hqm : c ≤ q * m)
    (hM : ∀ j < k, x j ≤ M) (hqM : c ≤ q * M) :
    (q * m - c) ^ k ≤ 2 ^ qShiftSum v k * m ^ k ∧
    2 ^ qShiftSum v k * M ^ k ≤ (q * M - c) ^ k := by
  have hprod := exact_affine_minus_cycle_product hchain hcyc
  have hPpos : 0 < prodSeq x k := prodSeq_pos k (fun j hj => (hchain.1 j (by omega)).1)
  have hlow_step : ∀ j < k, x j * (q * m - c) ≤ (q * x j - c) * m := by
    intro j hj
    have hmj := hm j hj
    have hqx := (hchain.2 j hj).2.1
    have h1 : x j * (q * m - c) + c * x j = q * x j * m := by
      rw [Nat.mul_sub_left_distrib]
      have : x j * c ≤ x j * (q * m) := Nat.mul_le_mul_left _ hqm
      have : x j * (q * m) = q * x j * m := by ring
      have : c * x j = x j * c := mul_comm _ _
      omega
    have h2 : (q * x j - c) * m + c * m = q * x j * m := by
      rw [Nat.mul_sub_right_distrib]
      have : c * m ≤ q * x j * m := Nat.mul_le_mul_right m (le_of_lt hqx)
      omega
    have h3 : c * m ≤ c * x j := Nat.mul_le_mul_left c hmj
    omega
  have hhi_step : ∀ j < k, (q * x j - c) * M ≤ x j * (q * M - c) := by
    intro j hj
    have hjM := hM j hj
    have hqx := (hchain.2 j hj).2.1
    have h1 : (q * x j - c) * M + c * M = q * x j * M := by
      rw [Nat.mul_sub_right_distrib]
      have : c * M ≤ q * x j * M := Nat.mul_le_mul_right M (le_of_lt hqx)
      omega
    have h2 : x j * (q * M - c) + c * x j = q * x j * M := by
      rw [Nat.mul_sub_left_distrib]
      have : x j * c ≤ x j * (q * M) := Nat.mul_le_mul_left _ hqM
      have : x j * (q * M) = q * x j * M := by ring
      have : c * x j = x j * c := mul_comm _ _
      omega
    have h3 : c * x j ≤ c * M := Nat.mul_le_mul_left c hjM
    omega
  refine ⟨?_, ?_⟩
  · have hmul : prodSeq x k * (q * m - c) ^ k ≤ prodSeq x k * (2 ^ qShiftSum v k * m ^ k) := by
      calc prodSeq x k * (q * m - c) ^ k
          = prodSeq (fun j => x j * (q * m - c)) k := by rw [prodSeq_mul, prodSeq_const]
        _ ≤ prodSeq (fun j => (q * x j - c) * m) k := prodSeq_le_prodSeq k hlow_step
        _ = prodSeq x k * (2 ^ qShiftSum v k * m ^ k) := by rw [prodSeq_mul, prodSeq_const, ← hprod]; ring
    exact Nat.le_of_mul_le_mul_left hmul hPpos
  · have hmul : prodSeq x k * (2 ^ qShiftSum v k * M ^ k) ≤ prodSeq x k * (q * M - c) ^ k := by
      calc prodSeq x k * (2 ^ qShiftSum v k * M ^ k)
          = prodSeq (fun j => (q * x j - c) * M) k := by rw [prodSeq_mul, prodSeq_const, ← hprod]; ring
        _ ≤ prodSeq (fun j => x j * (q * M - c)) k := prodSeq_le_prodSeq k hhi_step
        _ = prodSeq x k * (q * M - c) ^ k := by rw [prodSeq_mul, prodSeq_const]
    exact Nat.le_of_mul_le_mul_left hmul hPpos

/-- **UNIVERSAL PURE-`ℕ` HARMONIC-SUM AM–GM, BINOMIAL, & AM–HM CYCLE-AVERAGE SANDWICH (`q x + c`, `∀ q, c, k ≥ 1`)**:
On EVERY positive `k`-step `q x + c` cycle (`1 ≤ k`, `x k = x 0`), setting `S := qShiftSum v k`,
`P := prodSeq x k`, and `H := harmNumSeq x k`:
1. **Pure-`ℕ` AM–GM Harmonic Lower Bound**: **`2 ^ S * (k * P) ^ k ≤ (q * k * P + c * H) ^ k`**,
2. **Pure-`ℕ` Binomial Harmonic Upper Bound**: **`q ^ k * P + c * q ^ (k - 1) * H ≤ 2 ^ S * P`**
   (and for `2 ≤ k`: **`q ^ k * P + c * q ^ (k - 1) * H + c ^ k ≤ 2 ^ S * P`**, hitting
   **LITERAL EXACT EQUALITY** on EVERY `k = 2` cycle!),
3. **Pure-`ℕ` AM–HM Cycle-Average Lower Bound**:
   **`c * k ^ 2 * q ^ (k - 1) ≤ (2 ^ S - q ^ k) * sumSeq x k`** (strict `<` whenever `2 ≤ k` and `0 < c`)! -/
theorem universal_affine_plus_harmonic_amgm_and_average_sandwich {q c k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let P := prodSeq x k
    let H := harmNumSeq x k
    2 ^ S * (k * P) ^ k ≤ (q * k * P + c * H) ^ k ∧
    q ^ k * P + c * q ^ (k - 1) * H ≤ 2 ^ S * P ∧
    (2 ≤ k → q ^ k * P + c * q ^ (k - 1) * H + c ^ k ≤ 2 ^ S * P) ∧
    c * k ^ 2 * q ^ (k - 1) ≤ (2 ^ S - q ^ k) * sumSeq x k ∧
    (2 ≤ k → 0 < c → c * k ^ 2 * q ^ (k - 1) < (2 ^ S - q ^ k) * sumSeq x k) := by
  set S := qShiftSum v k
  set P := prodSeq x k
  set H := harmNumSeq x k
  have hxpos : ∀ j < k, 0 < x j := fun j hj => (hchain.1 j (by omega)).1
  have hPpos : 0 < P := prodSeq_pos k hxpos
  have hprod : 2 ^ S * P = prodSeq (fun j => q * x j + c) k := exact_affine_plus_cycle_product hchain hcyc
  obtain ⟨hdvd, hHdiv⟩ := harmNumSeq_eq_sumSeq_div x k hxpos
  -- 1. Pure-`ℕ` AM–GM on `a j := q * P + c * (P / x j)`:
  have hamgm : 2 ^ S * (k * P) ^ k ≤ (q * k * P + c * H) ^ k := by
    set a : ℕ → ℕ := fun j => q * P + c * (P / x j)
    have hsum_a : sumSeq a k = q * k * P + c * H := by
      dsimp only [a]
      rw [sumSeq_add, sumSeq_const, sumSeq_mul_left, hHdiv]; ring
    have hprod_a : prodSeq a k = 2 ^ S * P ^ k := by
      have hpt : ∀ j < k, x j * a j = (q * x j + c) * P := by
        intro j hj
        dsimp only [a]
        have hxdiv : x j * (P / x j) = P := Nat.mul_div_cancel' (hdvd j hj)
        calc x j * (q * P + c * (P / x j))
            = q * x j * P + c * (x j * (P / x j)) := by ring
          _ = q * x j * P + c * P := by rw [hxdiv]
          _ = (q * x j + c) * P := by ring
      have hmul : P * prodSeq a k = P * (2 ^ S * P ^ k) := by
        calc P * prodSeq a k = prodSeq (fun j => x j * a j) k := (prodSeq_mul x a k).symm
          _ = prodSeq (fun j => (q * x j + c) * P) k := prodSeq_congr k hpt
          _ = prodSeq (fun j => q * x j + c) k * prodSeq (fun _ => P) k := prodSeq_mul _ _ k
          _ = (2 ^ S * P) * P ^ k := by rw [hprod, prodSeq_const]
          _ = P * (2 ^ S * P ^ k) := by ring
      exact Nat.eq_of_mul_eq_mul_left hPpos hmul
    have hbase := am_gm_nat a k
    rw [hsum_a, hprod_a] at hbase
    calc 2 ^ S * (k * P) ^ k = k ^ k * (2 ^ S * P ^ k) := by rw [Nat.mul_pow]; ring
      _ ≤ (q * k * P + c * H) ^ k := hbase
  -- 2. Binomial lower bounds on `prodSeq (q * x + c) k`:
  have hbin1 : q ^ k * P + c * q ^ (k - 1) * H ≤ 2 ^ S * P := by
    rw [hprod]; exact (prodSeq_linear_plus_lower q c x k).1 hk
  have hbin2 : 2 ≤ k → q ^ k * P + c * q ^ (k - 1) * H + c ^ k ≤ 2 ^ S * P := by
    intro hk2; rw [hprod]; exact (prodSeq_linear_plus_lower q c x k).2 hk2
  -- 3. Pure-`ℕ` AM–HM cycle-average lower bound:
  have hamhm : k ^ 2 * P ≤ sumSeq x k * H := am_hm_nat x k hxpos
  have hqle : q ^ k ≤ 2 ^ S := by
    have : q ^ k * P ≤ 2 ^ S * P := by omega
    exact Nat.le_of_mul_le_mul_right this hPpos
  have hsub_mul : (2 ^ S - q ^ k) * P = 2 ^ S * P - q ^ k * P := Nat.sub_mul (2 ^ S) (q ^ k) P
  have havg_le : c * k ^ 2 * q ^ (k - 1) ≤ (2 ^ S - q ^ k) * sumSeq x k := by
    have hmul : P * (c * k ^ 2 * q ^ (k - 1)) ≤ P * ((2 ^ S - q ^ k) * sumSeq x k) := by
      calc P * (c * k ^ 2 * q ^ (k - 1))
          = c * q ^ (k - 1) * (k ^ 2 * P) := by ring
        _ ≤ c * q ^ (k - 1) * (sumSeq x k * H) := Nat.mul_le_mul_left _ hamhm
        _ = (c * q ^ (k - 1) * H) * sumSeq x k := by ring
        _ ≤ ((2 ^ S - q ^ k) * P) * sumSeq x k := Nat.mul_le_mul_right _ (by omega)
        _ = P * ((2 ^ S - q ^ k) * sumSeq x k) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hPpos
  have havg_lt : 2 ≤ k → 0 < c → c * k ^ 2 * q ^ (k - 1) < (2 ^ S - q ^ k) * sumSeq x k := by
    intro hk2 hc
    have h2 := hbin2 hk2
    have hck_pos : 0 < c ^ k := Nat.pow_pos hc
    have hSsum_pos : 0 < sumSeq x k := by
      cases k with
      | zero => omega
      | succ k' => simp only [sumSeq]; have := hxpos k' (Nat.lt_succ_self k'); omega
    have hstrict_H : c * q ^ (k - 1) * H < (2 ^ S - q ^ k) * P := by omega
    have hmul : P * (c * k ^ 2 * q ^ (k - 1)) < P * ((2 ^ S - q ^ k) * sumSeq x k) := by
      calc P * (c * k ^ 2 * q ^ (k - 1))
          = c * q ^ (k - 1) * (k ^ 2 * P) := by ring
        _ ≤ c * q ^ (k - 1) * (sumSeq x k * H) := Nat.mul_le_mul_left _ hamhm
        _ = (c * q ^ (k - 1) * H) * sumSeq x k := by ring
        _ < ((2 ^ S - q ^ k) * P) * sumSeq x k := Nat.mul_lt_mul_of_pos_right hstrict_H hSsum_pos
        _ = P * ((2 ^ S - q ^ k) * sumSeq x k) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hamgm, hbin1, hbin2, havg_le, havg_lt⟩

/-- **UNIVERSAL PURE-`ℕ` WEIERSTRASS & AM–GM HARMONIC-SUM SANDWICH (`q x - c`, `∀ q, c, k ≥ 1`)**:
On EVERY positive `k`-step `q x - c` cycle (`1 ≤ k`, `x k = x 0`), setting `S := qShiftSum v k`,
`P := prodSeq x k`, and `H := harmNumSeq x k`:
1. **Pure-`ℕ` Weierstrass Harmonic Lower Bound**: **`q ^ k * P ≤ 2 ^ S * P + c * q ^ (k - 1) * H`**,
2. **Pure-`ℕ` AM–GM Harmonic Upper Bound**:
   **`c * H ≤ q * k * P ∧ 2 ^ S * (k * P) ^ k ≤ (q * k * P - c * H) ^ k`**! -/
theorem universal_affine_minus_harmonic_weierstrass_and_amgm_sandwich {q c k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    let P := prodSeq x k
    let H := harmNumSeq x k
    q ^ k * P ≤ 2 ^ S * P + c * q ^ (k - 1) * H ∧
    c * H ≤ q * k * P ∧
    2 ^ S * (k * P) ^ k ≤ (q * k * P - c * H) ^ k := by
  set S := qShiftSum v k
  set P := prodSeq x k
  set H := harmNumSeq x k
  have hxpos : ∀ j < k, 0 < x j := fun j hj => (hchain.1 j (by omega)).1
  have hPpos : 0 < P := prodSeq_pos k hxpos
  have hprod : 2 ^ S * P = prodSeq (fun j => q * x j - c) k := exact_affine_minus_cycle_product hchain hcyc
  have hweier : q ^ k * P ≤ 2 ^ S * P + c * q ^ (k - 1) * H := by
    rw [hprod]
    exact prodSeq_linear_minus_weierstrass q c x k hk (fun j hj => le_of_lt (hchain.2 j hj).2.1)
  obtain ⟨hdvd, hHdiv⟩ := harmNumSeq_eq_sumSeq_div x k hxpos
  have hterm_le : ∀ j < k, c * (P / x j) ≤ q * P := by
    intro j hj
    have hqx : c ≤ q * x j := le_of_lt (hchain.2 j hj).2.1
    have hxdiv : x j * (P / x j) = P := Nat.mul_div_cancel' (hdvd j hj)
    have hmul : x j * (c * (P / x j)) ≤ x j * (q * P) := by
      calc x j * (c * (P / x j)) = c * (x j * (P / x j)) := by ring
        _ = c * P := by rw [hxdiv]
        _ ≤ (q * x j) * P := Nat.mul_le_mul_right P hqx
        _ = x j * (q * P) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (hxpos j hj)
  have hcH_le : c * H ≤ q * k * P := by
    have h1 : sumSeq (fun j => c * (P / x j)) k ≤ sumSeq (fun _ => q * P) k :=
      sumSeq_le_sumSeq k hterm_le
    rw [sumSeq_mul_left, hHdiv, sumSeq_const] at h1
    calc c * H ≤ k * (q * P) := h1
      _ = q * k * P := by ring
  set a : ℕ → ℕ := fun j => q * P - c * (P / x j)
  have hsum_a : sumSeq a k = q * k * P - c * H := by
    have hadd : sumSeq a k + c * H = q * k * P := by
      have hpt : ∀ j < k, a j + c * (P / x j) = q * P := fun j hj => Nat.sub_add_cancel (hterm_le j hj)
      have hs := sumSeq_congr k hpt
      rw [sumSeq_add, sumSeq_mul_left, hHdiv, sumSeq_const] at hs
      calc sumSeq a k + c * H = k * (q * P) := hs
        _ = q * k * P := by ring
    omega
  have hprod_a : prodSeq a k = 2 ^ S * P ^ k := by
    have hpt : ∀ j < k, x j * a j = (q * x j - c) * P := by
      intro j hj
      dsimp only [a]
      have hxdiv : x j * (P / x j) = P := Nat.mul_div_cancel' (hdvd j hj)
      have hqx : c ≤ q * x j := le_of_lt (hchain.2 j hj).2.1
      have h1 : x j * (q * P - c * (P / x j)) + c * P = q * x j * P := by
        rw [Nat.mul_sub_left_distrib]
        have hle1 : x j * (c * (P / x j)) ≤ x j * (q * P) := Nat.mul_le_mul_left _ (hterm_le j hj)
        have heq1 : x j * (c * (P / x j)) = c * P := by
          calc x j * (c * (P / x j)) = c * (x j * (P / x j)) := by ring
            _ = c * P := by rw [hxdiv]
        have heq2 : x j * (q * P) = q * x j * P := by ring
        omega
      have h2 : (q * x j - c) * P + c * P = q * x j * P := by
        rw [Nat.mul_sub_right_distrib]
        have : c * P ≤ q * x j * P := Nat.mul_le_mul_right P hqx
        omega
      omega
    have hmul : P * prodSeq a k = P * (2 ^ S * P ^ k) := by
      calc P * prodSeq a k = prodSeq (fun j => x j * a j) k := (prodSeq_mul x a k).symm
        _ = prodSeq (fun j => (q * x j - c) * P) k := prodSeq_congr k hpt
        _ = prodSeq (fun j => q * x j - c) k * prodSeq (fun _ => P) k := prodSeq_mul _ _ k
        _ = (2 ^ S * P) * P ^ k := by rw [hprod, prodSeq_const]
        _ = P * (2 ^ S * P ^ k) := by ring
    exact Nat.eq_of_mul_eq_mul_left hPpos hmul
  have hamgm : 2 ^ S * (k * P) ^ k ≤ (q * k * P - c * H) ^ k := by
    have hbase := am_gm_nat a k
    rw [hsum_a, hprod_a] at hbase
    calc 2 ^ S * (k * P) ^ k = k ^ k * (2 ^ S * P ^ k) := by rw [Nat.mul_pow]; ring
      _ ≤ (q * k * P - c * H) ^ k := hbase
  exact ⟨hweier, hcH_le, hamgm⟩

end CycleProductAndHarmonicSandwich

/-! ## §2. Exact Global Cycle Node-Sum Energy Conservation (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ k ≥ 1`) -/

section NodeSumEnergyConservation

/-- **EXACT GLOBAL NODE-SUM ENERGY CONSERVATION (`q x + c`, `∀ q, c, k`)**:
On EVERY positive `k`-step `q x + c` cycle (`x k = x 0`):
**`sumSeq (fun j => if q < 2 ^ v j then (2 ^ v j - q) * x (j + 1) else 0) k = sumSeq (fun j => if 2 ^ v j < q then (q - 2 ^ v j) * x (j + 1) else 0) k + k * c`**! -/
theorem exact_affine_plus_node_sum_energy_conservation {q c k : ℕ} {x v : ℕ → ℕ}
    (hchain : AffinePlusCycleChain q c x v k) (hcyc : x k = x 0) :
    sumSeq (fun j => if q < 2 ^ v j then (2 ^ v j - q) * x (j + 1) else 0) k =
    sumSeq (fun j => if 2 ^ v j < q then (q - 2 ^ v j) * x (j + 1) else 0) k + k * c := by
  have hshift := sumSeq_shift_one (f := x) (k := k) hcyc
  have hstep_sum : sumSeq (fun j => 2 ^ v j * x (j + 1)) k = q * sumSeq x k + k * c := by
    rw [sumSeq_congr k (fun j hj => (hchain.2 j hj).2), sumSeq_add, sumSeq_mul_left, sumSeq_const]
  have hsplit : ∀ j < k,
      2 ^ v j * x (j + 1) + (if 2 ^ v j < q then (q - 2 ^ v j) * x (j + 1) else 0) =
      q * x (j + 1) + (if q < 2 ^ v j then (2 ^ v j - q) * x (j + 1) else 0) := by
    intro j _
    by_cases hgt : q < 2 ^ v j
    · have hnotlt : ¬ (2 ^ v j < q) := by omega
      simp only [hgt, hnotlt, ↓reduceIte, add_zero]
      rw [Nat.mul_sub_right_distrib]
      have : q * x (j + 1) ≤ 2 ^ v j * x (j + 1) := Nat.mul_le_mul_right _ (le_of_lt hgt)
      omega
    · by_cases hlt : 2 ^ v j < q
      · simp only [hgt, hlt, ↓reduceIte, add_zero]
        rw [Nat.mul_sub_right_distrib]
        have : 2 ^ v j * x (j + 1) ≤ q * x (j + 1) := Nat.mul_le_mul_right _ (le_of_lt hlt)
        omega
      · have heq : 2 ^ v j = q := by omega
        simp [heq]
  have htot := sumSeq_congr k hsplit
  rw [sumSeq_add, sumSeq_add, sumSeq_mul_left, hshift, hstep_sum] at htot
  omega

/-- **EXACT GLOBAL DUAL NODE-SUM ENERGY CONSERVATION (`q x - c`, `∀ q, c, k`)**:
On EVERY positive `k`-step `q x - c` cycle (`x k = x 0`):
**`sumSeq (fun j => if q < 2 ^ v j then (2 ^ v j - q) * x (j + 1) else 0) k + k * c = sumSeq (fun j => if 2 ^ v j < q then (q - 2 ^ v j) * x (j + 1) else 0) k`**! -/
theorem exact_affine_minus_node_sum_energy_conservation {q c k : ℕ} {x v : ℕ → ℕ}
    (hchain : AffineMinusCycleChain q c x v k) (hcyc : x k = x 0) :
    sumSeq (fun j => if q < 2 ^ v j then (2 ^ v j - q) * x (j + 1) else 0) k + k * c =
    sumSeq (fun j => if 2 ^ v j < q then (q - 2 ^ v j) * x (j + 1) else 0) k := by
  have hshift := sumSeq_shift_one (f := x) (k := k) hcyc
  have hstep_sum : sumSeq (fun j => 2 ^ v j * x (j + 1)) k + k * c = q * sumSeq x k := by
    have hpt : ∀ j < k, 2 ^ v j * x (j + 1) + c = q * x j := by
      intro j hj
      have h1 := (hchain.2 j hj).2.1
      have h2 := (hchain.2 j hj).2.2
      omega
    have hs := sumSeq_congr k hpt
    rw [sumSeq_add, sumSeq_const, sumSeq_mul_left] at hs
    exact hs
  have hsplit : ∀ j < k,
      2 ^ v j * x (j + 1) + (if 2 ^ v j < q then (q - 2 ^ v j) * x (j + 1) else 0) =
      q * x (j + 1) + (if q < 2 ^ v j then (2 ^ v j - q) * x (j + 1) else 0) := by
    intro j _
    by_cases hgt : q < 2 ^ v j
    · have hnotlt : ¬ (2 ^ v j < q) := by omega
      simp only [hgt, hnotlt, ↓reduceIte, add_zero]
      rw [Nat.mul_sub_right_distrib]
      have : q * x (j + 1) ≤ 2 ^ v j * x (j + 1) := Nat.mul_le_mul_right _ (le_of_lt hgt)
      omega
    · by_cases hlt : 2 ^ v j < q
      · simp only [hgt, hlt, ↓reduceIte, add_zero]
        rw [Nat.mul_sub_right_distrib]
        have : 2 ^ v j * x (j + 1) ≤ q * x (j + 1) := Nat.mul_le_mul_right _ (le_of_lt hlt)
        omega
      · have heq : 2 ^ v j = q := by omega
        simp [heq]
  have htot := sumSeq_congr k hsplit
  rw [sumSeq_add, sumSeq_add, sumSeq_mul_left, hshift] at htot
  omega

end NodeSumEnergyConservation

/-! ## §3. Universal Exact `mod M` (`ord_M(2)`) Markov Transition-Cost Budgets & `mod 9` / `mod 25` Laws -/

section ModQSquareMarkovTransitionBudgets

/-- **UNIVERSAL COPRIMALITY OF ALL CYCLE NODES WITH `q` (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, BOTH `q x ± 1`)**:
On EVERY positive `k`-step `q x + 1` or `q x - 1` cycle, EVERY node `x j` (`j ≤ k`) is coprime to `q`! -/
theorem universal_qx_pm_one_coprime_nodes {q k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hcyc : x k = x 0)
    (hchain : PosQSyrChain q x v k ∨ PosQSyrMinusChain q x v k) :
    ∀ j ≤ k, Nat.Coprime q (x j) := by
  have hcop_step : ∀ i < k, Nat.Coprime q (x (i + 1)) := by
    intro i hi
    rcases hchain with hp | hm
    · have hst := (hp.2 i hi).2
      rw [Nat.Coprime]
      set g := Nat.gcd q (x (i + 1))
      have hgq : g ∣ q := Nat.gcd_dvd_left q (x (i + 1))
      have hgx : g ∣ x (i + 1) := Nat.gcd_dvd_right q (x (i + 1))
      have hgl : g ∣ 2 ^ v i * x (i + 1) := dvd_mul_of_dvd_right hgx _
      have hgr : g ∣ q * x i := dvd_mul_of_dvd_left hgq _
      have hg1 : g ∣ 1 := by
        rw [hst] at hgl
        exact (Nat.dvd_add_right hgr).mp hgl
      exact Nat.eq_one_of_dvd_one hg1
    · have hst := (hm.2 i hi).2
      have hpos_lhs : 0 < 2 ^ v i * x (i + 1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (hm.1 (i + 1) (by omega)).1
      rw [Nat.Coprime]
      set g := Nat.gcd q (x (i + 1))
      have hgq : g ∣ q := Nat.gcd_dvd_left q (x (i + 1))
      have hgx : g ∣ x (i + 1) := Nat.gcd_dvd_right q (x (i + 1))
      have hgl : g ∣ 2 ^ v i * x (i + 1) := dvd_mul_of_dvd_right hgx _
      have hgr : g ∣ q * x i := dvd_mul_of_dvd_left hgq _
      have hadd : 2 ^ v i * x (i + 1) + 1 = q * x i := by omega
      have hg1 : g ∣ 1 := (Nat.dvd_add_right hgl).mp (hadd ▸ hgr)
      exact Nat.eq_one_of_dvd_one hg1
  intro j hj
  cases j with
  | zero => rw [← hcyc]; exact hcop_step (k - 1) (by omega) |> fun h => by rwa [show k - 1 + 1 = k by omega] at h
  | succ j' => exact hcop_step j' (by omega)

/-- Core `ord_M(2)` exact remainder/divisibility lemma for a single step (`M ≥ 3` odd). -/
private theorem single_step_ord_mod_dvd {M o v c : ℕ}
    (hM3 : 3 ≤ M) (hModd : M % 2 = 1) (ho : 1 ≤ o)
    (h2o : 2 ^ o % M = 1) (hmin : ∀ r, 1 ≤ r → r < o → 2 ^ r % M ≠ 1)
    (hv : 1 ≤ v) (hc1 : 1 ≤ c) (hco : c ≤ o) (heq : 2 ^ v % M = 2 ^ c % M) :
    c ≤ v ∧ o ∣ (v - c) := by
  have h2pow_period : ∀ t r, 2 ^ (t * o + r) % M = 2 ^ r % M := by
    intro t r; induction t with
    | zero => simp
    | succ t iht =>
      rw [show (t + 1) * o + r = o + (t * o + r) by ring, pow_add, Nat.mul_mod, h2o, one_mul, Nat.mod_mod, iht]
  set q' := (v - 1) / o
  set r' := (v - 1) % o + 1
  have hv_split : v = q' * o + r' := by
    have hdm := Nat.div_add_mod (v - 1) o
    dsimp only [q', r']; rw [mul_comm]; omega
  have hr1 : 1 ≤ r' := by dsimp only [r']; omega
  have hro : r' ≤ o := by
    have : (v - 1) % o < o := Nat.mod_lt _ (by omega)
    dsimp only [r']; omega
  have hr_mod : 2 ^ r' % M = 2 ^ c % M := by
    rw [← h2pow_period q' r', ← hv_split]; exact heq
  have hcop2 : Nat.Coprime M 2 := by
    rw [Nat.Coprime]
    have hd2 : Nat.gcd M 2 ∣ 2 := Nat.gcd_dvd_right M 2
    have hdM : Nat.gcd M 2 ∣ M := Nat.gcd_dvd_left M 2
    have hle2 : Nat.gcd M 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.gcd M 2 := Nat.gcd_pos_of_pos_right M (by decide)
    by_contra hne1
    have h2 : Nat.gcd M 2 = 2 := by omega
    rw [h2] at hdM; omega
  have hno_lt : ∀ a b, 1 ≤ a → a < b → b ≤ o → 2 ^ a % M = 2 ^ b % M → False := by
    intro a b ha hab hbo hmod
    set d := b - a
    have hd1 : 1 ≤ d := by omega
    have hdo : d < o := by omega
    have hb_eq : b = a + d := by omega
    rw [hb_eq, pow_add] at hmod
    have hdvd_diff : M ∣ (2 ^ a * 2 ^ d - 2 ^ a) := by
      have h1 := Nat.div_add_mod (2 ^ a * 2 ^ d) M
      have h2 := Nat.div_add_mod (2 ^ a) M
      have hge : 2 ^ a ≤ 2 ^ a * 2 ^ d := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      have hqge : (2 ^ a) / M ≤ (2 ^ a * 2 ^ d) / M := Nat.div_le_div_right hge
      refine ⟨(2 ^ a * 2 ^ d) / M - (2 ^ a) / M, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hfac : 2 ^ a * 2 ^ d - 2 ^ a = 2 ^ a * (2 ^ d - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hfac] at hdvd_diff
    have hdvd_d : M ∣ (2 ^ d - 1) := (Nat.Coprime.pow_right a hcop2).dvd_of_dvd_mul_left hdvd_diff
    obtain ⟨t, ht⟩ := hdvd_d
    have h2d_ge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have h2d_eq : 2 ^ d = M * t + 1 := by omega
    have hmod1 : 2 ^ d % M = 1 := by
      rw [h2d_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]
    exact hmin d hd1 hdo hmod1
  have hr_eq_c : r' = c := by
    by_contra hne
    by_cases hlt : r' < c
    · exact hno_lt r' c hr1 hlt hco hr_mod
    · exact hno_lt c r' hc1 (by omega) hro hr_mod.symm
  refine ⟨by omega, ⟨q', ?_⟩⟩
  rw [hv_split, hr_eq_c, mul_comm]; omega

/-- **UNIVERSAL EXACT `mod M` (`ord_M(2)`) MARKOV TRANSITION-COST CYCLE BUDGET (`∀ M ≥ 3` Odd, `∀ k`)**:
For ANY odd modulus `M ≥ 3` with multiplicative order `o = ord_M(2)` (`2 ^ o % M = 1` and
`∀ 1 ≤ r < o, 2 ^ r % M ≠ 1`), and ANY transition-cost map `cost : ℕ → ℕ → ℕ` matching
`2 ^ v j % M = 2 ^ cost (x j) (x (j + 1)) % M` with `1 ≤ cost (x j) (x (j + 1)) ≤ o`:
1. **`sumSeq (fun j => cost (x j) (x (j + 1))) k ≤ qShiftSum v k`**,
2. **`o ∣ (qShiftSum v k - sumSeq (fun j => cost (x j) (x (j + 1))) k)`**! -/
theorem universal_mod_transition_cost_budget {M o k : ℕ} {x v : ℕ → ℕ} {cost : ℕ → ℕ → ℕ}
    (hM3 : 3 ≤ M) (hModd : M % 2 = 1) (ho : 1 ≤ o)
    (h2o : 2 ^ o % M = 1) (hmin : ∀ r, 1 ≤ r → r < o → 2 ^ r % M ≠ 1)
    (hv1 : ∀ j < k, 1 ≤ v j)
    (hcost_rng : ∀ j < k, 1 ≤ cost (x j) (x (j + 1)) ∧ cost (x j) (x (j + 1)) ≤ o)
    (hcost_mod : ∀ j < k, 2 ^ v j % M = 2 ^ cost (x j) (x (j + 1)) % M) :
    sumSeq (fun j => cost (x j) (x (j + 1))) k ≤ qShiftSum v k ∧
    o ∣ (qShiftSum v k - sumSeq (fun j => cost (x j) (x (j + 1))) k) := by
  rw [qShiftSum_eq_sumSeq]
  induction k with
  | zero => exact ⟨le_rfl, dvd_zero o⟩
  | succ k ih =>
    obtain ⟨hle_prev, hdvd_prev⟩ := ih (fun j hj => hv1 j (by omega))
      (fun j hj => hcost_rng j (by omega)) (fun j hj => hcost_mod j (by omega))
    obtain ⟨hle_last, hdvd_last⟩ := single_step_ord_mod_dvd hM3 hModd ho h2o hmin
      (hv1 k (Nat.lt_succ_self k)) (hcost_rng k (Nat.lt_succ_self k)).1
      (hcost_rng k (Nat.lt_succ_self k)).2 (hcost_mod k (Nat.lt_succ_self k))
    simp only [sumSeq]
    refine ⟨by omega, ?_⟩
    have hsplit : sumSeq v k + v k - (sumSeq (fun j => cost (x j) (x (j + 1))) k + cost (x k) (x (k + 1))) =
        (sumSeq v k - sumSeq (fun j => cost (x j) (x (j + 1))) k) + (v k - cost (x k) (x (k + 1))) := by omega
    rw [hsplit]
    exact dvd_add hdvd_prev hdvd_last

/-- Finite verification of `cost9Plus` on all coprime `(a % 3, b % 9)`. -/
private theorem cost9Plus_spec_fin :
    ∀ a < 3, ∀ b < 9, a ≠ 0 → b % 3 ≠ 0 →
      1 ≤ cost9Plus a b ∧ cost9Plus a b ≤ 6 ∧ (2 ^ cost9Plus a b * b) % 9 = (3 * a + 1) % 9 := by
  have hall : ∀ a < 3, ∀ b < 9, a = 0 ∨ b % 3 = 0 ∨
      (1 ≤ cost9Plus a b ∧ cost9Plus a b ≤ 6 ∧ (2 ^ cost9Plus a b * b) % 9 = (3 * a + 1) % 9) := by decide
  intro a ha b hb ha0 hb3
  rcases hall a ha b hb with h | h | h
  · exact absurd h ha0
  · exact absurd h hb3
  · exact h

/-- Finite verification of `cost9Minus` on all coprime `(a % 3, b % 9)`. -/
private theorem cost9Minus_spec_fin :
    ∀ a < 3, ∀ b < 9, a ≠ 0 → b % 3 ≠ 0 →
      1 ≤ cost9Minus a b ∧ cost9Minus a b ≤ 6 ∧ (2 ^ cost9Minus a b * b) % 9 = (3 * a + 8) % 9 := by
  have hall : ∀ a < 3, ∀ b < 9, a = 0 ∨ b % 3 = 0 ∨
      (1 ≤ cost9Minus a b ∧ cost9Minus a b ≤ 6 ∧ (2 ^ cost9Minus a b * b) % 9 = (3 * a + 8) % 9) := by decide
  intro a ha b hb ha0 hb3
  rcases hall a ha b hb with h | h | h
  · exact absurd h ha0
  · exact absurd h hb3
  · exact h

/-- Finite verification of `cost25Plus` on all coprime `(a % 5, b % 25)`. -/
private theorem cost25Plus_spec_fin :
    ∀ a < 5, ∀ b < 25, b % 5 ≠ 0 →
      1 ≤ cost25Plus a b ∧ cost25Plus a b ≤ 20 ∧ (2 ^ cost25Plus a b * b) % 25 = (5 * a + 1) % 25 := by
  decide

/-- Cancellation of a coprime factor `b` (`Nat.Coprime b M`) modulo `M`. -/
private theorem mod_eq_of_mul_mod_eq {M a1 a2 b : ℕ} (hcop : Nat.Coprime b M)
    (heq : (a1 * b) % M = (a2 * b) % M) : a1 % M = a2 % M := by
  have h1 : ∀ u v, u ≤ v → (u * b) % M = (v * b) % M → u % M = v % M := by
    intro u v huv hmod
    have hdvd : M ∣ (v * b - u * b) := by
      have hm1 := Nat.div_add_mod (v * b) M
      have hm2 := Nat.div_add_mod (u * b) M
      have hge : u * b ≤ v * b := Nat.mul_le_mul_right b huv
      have hqge : (u * b) / M ≤ (v * b) / M := Nat.div_le_div_right hge
      refine ⟨(v * b) / M - (u * b) / M, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    rw [← Nat.sub_mul, mul_comm] at hdvd
    have hdvd_uv : M ∣ (v - u) := hcop.symm.dvd_of_dvd_mul_left hdvd
    obtain ⟨t, ht⟩ := hdvd_uv
    have hv_eq : v = u + M * t := by omega
    rw [hv_eq, Nat.add_mul_mod_self_left]
  by_cases hle : a1 ≤ a2
  · exact h1 a1 a2 hle heq
  · exact (h1 a2 a1 (by omega) heq.symm).symm

/-- Excess budget from `countCostGe t cost x k` when `∀ j < k, 1 ≤ cost (x j) (x (j + 1))`. -/
private theorem countCostGe_excess_le_sumSeq {t : ℕ} {cost : ℕ → ℕ → ℕ} {x : ℕ → ℕ}
    (ht : 1 ≤ t) :
    ∀ k, (∀ j < k, 1 ≤ cost (x j) (x (j + 1))) →
      (t - 1) * countCostGe t cost x k + k ≤ sumSeq (fun j => cost (x j) (x (j + 1))) k
  | 0, _ => by simp [countCostGe, sumSeq]
  | k + 1, hc1 => by
    have ih := countCostGe_excess_le_sumSeq ht k (fun j hj => hc1 j (by omega))
    have hck := hc1 k (Nat.lt_succ_self k)
    simp only [countCostGe, sumSeq]
    by_cases hge : t ≤ cost (x k) (x (k + 1))
    · simp only [hge, ↓reduceIte, Nat.mul_add, mul_one]; omega
    · simp only [hge, ↓reduceIte, add_zero]; omega

/-- **UNIVERSAL `3x + 1` EXACT `mod 9` (`ord_9(2) = 6`) MARKOV TRANSITION BUDGET & HIGH-COST FREQUENCY LAWS**:
On EVERY positive `k`-step `3x + 1` cycle (`1 ≤ k`, `x k = x 0`):
1. **`sumSeq (fun j => cost9Plus (x j) (x (j + 1))) k ≤ qShiftSum v k`** AND
   **`6 ∣ (qShiftSum v k - sumSeq (fun j => cost9Plus (x j) (x (j + 1))) k)`**,
2. Whenever `∀ j ≤ k, 2 ≤ x j` (EVERY nontrivial `3x + 1` cycle!):
   - **`3 ^ k * 32 ^ countCostGe 6 cost9Plus x k < 5 ^ k`** (`< 14.74%` for `(1→4), (2→7)`!),
   - **`3 ^ k * 16 ^ countCostGe 5 cost9Plus x k < 5 ^ k`** (`< 18.43%` for `{1→4, 2→7, 1→8, 2→5}`!),
   - **`3 ^ k * 8 ^ countCostGe 4 cost9Plus x k < 5 ^ k`** (`< 24.57%` for `{1→4, 2→7, 1→8, 2→5, 1→7, 2→1}`!)! -/
theorem universal_collatz_mod9_transition_budget_and_frequency_laws {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0) :
    sumSeq (fun j => cost9Plus (x j) (x (j + 1))) k ≤ qShiftSum v k ∧
    6 ∣ (qShiftSum v k - sumSeq (fun j => cost9Plus (x j) (x (j + 1))) k) ∧
    ((∀ j ≤ k, 2 ≤ x j) →
      3 ^ k * 32 ^ countCostGe 6 cost9Plus x k < 5 ^ k ∧
      3 ^ k * 16 ^ countCostGe 5 cost9Plus x k < 5 ^ k ∧
      3 ^ k * 8 ^ countCostGe 4 cost9Plus x k < 5 ^ k) := by
  have hcop3 := universal_qx_pm_one_coprime_nodes hk hcyc (Or.inl hchain)
  have hcost_props : ∀ j < k,
      1 ≤ cost9Plus (x j) (x (j + 1)) ∧ cost9Plus (x j) (x (j + 1)) ≤ 6 ∧
      2 ^ v j % 9 = 2 ^ cost9Plus (x j) (x (j + 1)) % 9 := by
    intro j hj
    have hcop_j : Nat.Coprime 3 (x j) := hcop3 j (by omega)
    have hcop_next : Nat.Coprime 3 (x (j + 1)) := hcop3 (j + 1) (by omega)
    have hxj3 : x j % 3 ≠ 0 := fun h0 => by
      have hd : 3 ∣ x j := Nat.dvd_of_mod_eq_zero h0
      have : Nat.gcd 3 (x j) = 3 := Nat.gcd_eq_left hd
      rw [Nat.Coprime] at hcop_j; omega
    have hxn3 : (x (j + 1) % 9) % 3 ≠ 0 := fun h0 => by
      have hmod3 : x (j + 1) % 3 = 0 := by omega
      have hd : 3 ∣ x (j + 1) := Nat.dvd_of_mod_eq_zero hmod3
      have : Nat.gcd 3 (x (j + 1)) = 3 := Nat.gcd_eq_left hd
      rw [Nat.Coprime] at hcop_next; omega
    have hspec := cost9Plus_spec_fin (x j % 3) (Nat.mod_lt _ (by decide))
      (x (j + 1) % 9) (Nat.mod_lt _ (by decide)) hxj3 hxn3
    have hcost_eq : cost9Plus (x j) (x (j + 1)) = cost9Plus (x j % 3) (x (j + 1) % 9) := by
      simp only [cost9Plus, Nat.mod_mod]
    rw [hcost_eq]
    refine ⟨hspec.1, hspec.2.1, ?_⟩
    have hstep := (hchain.2 j hj).2
    have hmul_mod : (2 ^ v j * x (j + 1)) % 9 = (2 ^ cost9Plus (x j % 3) (x (j + 1) % 9) * x (j + 1)) % 9 := by
      have h1 : (2 ^ v j * x (j + 1)) % 9 = (3 * (x j % 3) + 1) % 9 := by
        rw [hstep]
        have hdm := Nat.div_add_mod (x j) 3
        have h3eq : 3 * x j + 1 = 9 * (x j / 3) + (3 * (x j % 3) + 1) := by omega
        rw [h3eq, Nat.mul_add_mod]
      have h2 : (2 ^ cost9Plus (x j % 3) (x (j + 1) % 9) * x (j + 1)) % 9 = (3 * (x j % 3) + 1) % 9 := by
        calc (2 ^ cost9Plus (x j % 3) (x (j + 1) % 9) * x (j + 1)) % 9
            = (2 ^ cost9Plus (x j % 3) (x (j + 1) % 9) % 9 * (x (j + 1) % 9)) % 9 := Nat.mul_mod _ _ _
          _ = (2 ^ cost9Plus (x j % 3) (x (j + 1) % 9) % 9 * (x (j + 1) % 9 % 9)) % 9 := by rw [Nat.mod_mod]
          _ = (2 ^ cost9Plus (x j % 3) (x (j + 1) % 9) * (x (j + 1) % 9)) % 9 := (Nat.mul_mod _ _ _).symm
          _ = (3 * (x j % 3) + 1) % 9 := hspec.2.2
      exact h1.trans h2.symm
    have hcop9 : Nat.Coprime (x (j + 1)) 9 := by
      have h9 : (9 : ℕ) = 3 ^ 2 := by decide
      rw [h9]; exact Nat.Coprime.pow_right 2 hcop_next.symm
    exact mod_eq_of_mul_mod_eq hcop9 hmul_mod
  have hbud := universal_mod_transition_cost_budget (M := 9) (o := 6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun j hj => (hchain.2 j hj).1)
    (fun j hj => ⟨(hcost_props j hj).1, (hcost_props j hj).2.1⟩)
    (fun j hj => (hcost_props j hj).2.2)
  refine ⟨hbud.1, hbud.2, fun hge2 => ?_⟩
  have h53 : 2 ^ qShiftSum v k * 3 ^ k < 5 ^ k * 2 ^ k := by
    have haff : AffinePlusCycleChain 3 1 x v k := hchain
    have hge3 : ∀ j < k, 3 ≤ x j := fun j hj => by
      have h2 := hge2 j (by omega); have ho := (hchain.1 j (by omega)).2; omega
    have hle_sum : ∀ j < k, x j ≤ sumSeq x k := by
      have hgen : ∀ n j, j < n → x j ≤ sumSeq x n := by
        intro n; induction n with
        | zero => intro j hj; omega
        | succ n ihn =>
          intro j hj; simp only [sumSeq]
          by_cases hjn : j = n
          · subst hjn; omega
          · have := ihn j (by omega); omega
      exact fun j hj => hgen k j hj
    have hex_gt3 : ∃ j < k, 3 < x j := by
      by_cases hx0 : 3 < x 0
      · exact ⟨0, by omega, hx0⟩
      · have hx0eq : x 0 = 3 := by have := hge3 0 (by omega); omega
        have hst0 := (hchain.2 0 (by omega)).2
        rw [hx0eq] at hst0
        have hv0 := (hchain.2 0 (by omega)).1
        have hx1_gt3 : 3 < x 1 := by
          by_contra hle3
          have hx1eq : x 1 = 3 := by
            have := hge2 1 (by omega); have := (hchain.1 1 (by omega)).2; omega
          rw [hx1eq] at hst0; omega
        by_cases hk1 : k = 1
        · rw [← hk1, hcyc, hx0eq] at hx1_gt3; omega
        · exact ⟨1, by omega, hx1_gt3⟩
    have hsand := (universal_affine_plus_xmin_xmax_exponential_sandwich haff hcyc hge3 hle_sum).2.2.1
      (by decide) (by decide) hex_gt3
    have h10 : (3 * 3 + 1) ^ k = 5 ^ k * 2 ^ k := by rw [← Nat.mul_pow]
    rwa [h10] at hsand
  have hgen_freq : ∀ t, 1 ≤ t → 3 ^ k * (2 ^ (t - 1)) ^ countCostGe t cost9Plus x k < 5 ^ k := by
    intro t ht
    have hex := countCostGe_excess_le_sumSeq ht k (fun j hj => (hcost_props j hj).1)
    have hleS : (t - 1) * countCostGe t cost9Plus x k + k ≤ qShiftSum v k := le_trans hex hbud.1
    have hpow : 2 ^ ((t - 1) * countCostGe t cost9Plus x k + k) ≤ 2 ^ qShiftSum v k :=
      Nat.pow_le_pow_right (by decide) hleS
    rw [pow_add, pow_mul] at hpow
    have hmul : 2 ^ k * (3 ^ k * (2 ^ (t - 1)) ^ countCostGe t cost9Plus x k) < 2 ^ k * 5 ^ k := by
      calc 2 ^ k * (3 ^ k * (2 ^ (t - 1)) ^ countCostGe t cost9Plus x k)
          = ((2 ^ (t - 1)) ^ countCostGe t cost9Plus x k * 2 ^ k) * 3 ^ k := by ring
        _ ≤ 2 ^ qShiftSum v k * 3 ^ k := Nat.mul_le_mul_right (3 ^ k) hpow
        _ < 5 ^ k * 2 ^ k := h53
        _ = 2 ^ k * 5 ^ k := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨by simpa using hgen_freq 6 (by decide),
         by simpa using hgen_freq 5 (by decide),
         by simpa using hgen_freq 4 (by decide)⟩

/-- **UNIVERSAL `3x - 1` `mod 9` (`o = 6`) & `5x + 1` `mod 25` (`o = 20`) EXACT TRANSITION BUDGETS**:
1. On EVERY `3x - 1` cycle (`1 ≤ k`, `x k = x 0`):
   **`sumSeq (fun j => cost9Minus (x j) (x (j + 1))) k ≤ qShiftSum v k`** AND **`6 ∣ (S - sum(cost9Minus))`**
   (hitting LITERAL EXACT EQUALITY `diff = 0` on BOTH `{5, 7}` and `{17..91}`!),
2. On EVERY `5x + 1` cycle (`1 ≤ k`, `x k = x 0`):
   **`sumSeq (fun j => cost25Plus (x j) (x (j + 1))) k ≤ qShiftSum v k`** AND **`20 ∣ (S - sum(cost25Plus))`**
   (hitting LITERAL EXACT EQUALITY `diff = 0` on ALL 3 genuine `5x + 1` cycles `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`!)! -/
theorem universal_three_x_minus_one_mod9_and_five_x_plus_one_mod25_transition_budgets :
    (∀ {k : ℕ} {x v : ℕ → ℕ}, 1 ≤ k → PosQSyrMinusChain 3 x v k → x k = x 0 →
      sumSeq (fun j => cost9Minus (x j) (x (j + 1))) k ≤ qShiftSum v k ∧
      6 ∣ (qShiftSum v k - sumSeq (fun j => cost9Minus (x j) (x (j + 1))) k)) ∧
    (∀ {k : ℕ} {x v : ℕ → ℕ}, 1 ≤ k → PosQSyrChain 5 x v k → x k = x 0 →
      sumSeq (fun j => cost25Plus (x j) (x (j + 1))) k ≤ qShiftSum v k ∧
      20 ∣ (qShiftSum v k - sumSeq (fun j => cost25Plus (x j) (x (j + 1))) k)) := by
  refine ⟨?_, ?_⟩
  · intro k x v hk hchain hcyc
    have hcop3 := universal_qx_pm_one_coprime_nodes hk hcyc (Or.inr hchain)
    have hcost_props : ∀ j < k,
        1 ≤ cost9Minus (x j) (x (j + 1)) ∧ cost9Minus (x j) (x (j + 1)) ≤ 6 ∧
        2 ^ v j % 9 = 2 ^ cost9Minus (x j) (x (j + 1)) % 9 := by
      intro j hj
      have hcop_j : Nat.Coprime 3 (x j) := hcop3 j (by omega)
      have hcop_next : Nat.Coprime 3 (x (j + 1)) := hcop3 (j + 1) (by omega)
      have hxj3 : x j % 3 ≠ 0 := fun h0 => by
        have : Nat.gcd 3 (x j) = 3 := Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h0)
        rw [Nat.Coprime] at hcop_j; omega
      have hxn3 : (x (j + 1) % 9) % 3 ≠ 0 := fun h0 => by
        have : Nat.gcd 3 (x (j + 1)) = 3 := Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero (by omega : x (j + 1) % 3 = 0))
        rw [Nat.Coprime] at hcop_next; omega
      have hspec := cost9Minus_spec_fin (x j % 3) (Nat.mod_lt _ (by decide))
        (x (j + 1) % 9) (Nat.mod_lt _ (by decide)) hxj3 hxn3
      have hcost_eq : cost9Minus (x j) (x (j + 1)) = cost9Minus (x j % 3) (x (j + 1) % 9) := by
        simp only [cost9Minus, Nat.mod_mod]
      rw [hcost_eq]
      refine ⟨hspec.1, hspec.2.1, ?_⟩
      have hstep := (hchain.2 j hj).2
      have hpos_lhs : 0 < 2 ^ v j * x (j + 1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (hchain.1 (j + 1) (by omega)).1
      have hmul_mod : (2 ^ v j * x (j + 1)) % 9 = (2 ^ cost9Minus (x j % 3) (x (j + 1) % 9) * x (j + 1)) % 9 := by
        have h1 : (2 ^ v j * x (j + 1)) % 9 = (3 * (x j % 3) + 8) % 9 := by
          rw [hstep]
          have hdm := Nat.div_add_mod (x j) 3
          have h3eq : (3 * x j - 1) + 9 = 9 * (x j / 3) + (3 * (x j % 3) + 8) := by omega
          calc (3 * x j - 1) % 9 = ((3 * x j - 1) + 9) % 9 := (Nat.add_mod_right _ 9).symm
            _ = (9 * (x j / 3) + (3 * (x j % 3) + 8)) % 9 := by rw [h3eq]
            _ = (3 * (x j % 3) + 8) % 9 := Nat.mul_add_mod _ _ _
        have h2 : (2 ^ cost9Minus (x j % 3) (x (j + 1) % 9) * x (j + 1)) % 9 = (3 * (x j % 3) + 8) % 9 := by
          calc (2 ^ cost9Minus (x j % 3) (x (j + 1) % 9) * x (j + 1)) % 9
              = (2 ^ cost9Minus (x j % 3) (x (j + 1) % 9) % 9 * (x (j + 1) % 9)) % 9 := Nat.mul_mod _ _ _
            _ = (2 ^ cost9Minus (x j % 3) (x (j + 1) % 9) % 9 * (x (j + 1) % 9 % 9)) % 9 := by rw [Nat.mod_mod]
            _ = (2 ^ cost9Minus (x j % 3) (x (j + 1) % 9) * (x (j + 1) % 9)) % 9 := (Nat.mul_mod _ _ _).symm
            _ = (3 * (x j % 3) + 8) % 9 := hspec.2.2
        exact h1.trans h2.symm
      have hcop9 : Nat.Coprime (x (j + 1)) 9 := by
        have h9 : (9 : ℕ) = 3 ^ 2 := by decide
        rw [h9]; exact Nat.Coprime.pow_right 2 hcop_next.symm
      exact mod_eq_of_mul_mod_eq hcop9 hmul_mod
    exact universal_mod_transition_cost_budget (M := 9) (o := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun j hj => (hchain.2 j hj).1)
      (fun j hj => ⟨(hcost_props j hj).1, (hcost_props j hj).2.1⟩)
      (fun j hj => (hcost_props j hj).2.2)
  · intro k x v hk hchain hcyc
    have hcop5 := universal_qx_pm_one_coprime_nodes hk hcyc (Or.inl hchain)
    have hcost_props : ∀ j < k,
        1 ≤ cost25Plus (x j) (x (j + 1)) ∧ cost25Plus (x j) (x (j + 1)) ≤ 20 ∧
        2 ^ v j % 25 = 2 ^ cost25Plus (x j) (x (j + 1)) % 25 := by
      intro j hj
      have hcop_next : Nat.Coprime 5 (x (j + 1)) := hcop5 (j + 1) (by omega)
      have hxn5 : (x (j + 1) % 25) % 5 ≠ 0 := fun h0 => by
        have : Nat.gcd 5 (x (j + 1)) = 5 := Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero (by omega : x (j + 1) % 5 = 0))
        rw [Nat.Coprime] at hcop_next; omega
      have hspec := cost25Plus_spec_fin (x j % 5) (Nat.mod_lt _ (by decide))
        (x (j + 1) % 25) (Nat.mod_lt _ (by decide)) hxn5
      have hcost_eq : cost25Plus (x j) (x (j + 1)) = cost25Plus (x j % 5) (x (j + 1) % 25) := by
        simp only [cost25Plus, Nat.mod_mod]
      rw [hcost_eq]
      refine ⟨hspec.1, hspec.2.1, ?_⟩
      have hstep := (hchain.2 j hj).2
      have hmul_mod : (2 ^ v j * x (j + 1)) % 25 = (2 ^ cost25Plus (x j % 5) (x (j + 1) % 25) * x (j + 1)) % 25 := by
        have h1 : (2 ^ v j * x (j + 1)) % 25 = (5 * (x j % 5) + 1) % 25 := by
          rw [hstep]
          have hdm := Nat.div_add_mod (x j) 5
          have h5eq : 5 * x j + 1 = 25 * (x j / 5) + (5 * (x j % 5) + 1) := by omega
          rw [h5eq, Nat.mul_add_mod]
        have h2 : (2 ^ cost25Plus (x j % 5) (x (j + 1) % 25) * x (j + 1)) % 25 = (5 * (x j % 5) + 1) % 25 := by
          calc (2 ^ cost25Plus (x j % 5) (x (j + 1) % 25) * x (j + 1)) % 25
              = (2 ^ cost25Plus (x j % 5) (x (j + 1) % 25) % 25 * (x (j + 1) % 25)) % 25 := Nat.mul_mod _ _ _
            _ = (2 ^ cost25Plus (x j % 5) (x (j + 1) % 25) % 25 * (x (j + 1) % 25 % 25)) % 25 := by rw [Nat.mod_mod]
            _ = (2 ^ cost25Plus (x j % 5) (x (j + 1) % 25) * (x (j + 1) % 25)) % 25 := (Nat.mul_mod _ _ _).symm
            _ = (5 * (x j % 5) + 1) % 25 := hspec.2.2
        exact h1.trans h2.symm
      have hcop25 : Nat.Coprime (x (j + 1)) 25 := by
        have h25 : (25 : ℕ) = 5 ^ 2 := by decide
        rw [h25]; exact Nat.Coprime.pow_right 2 hcop_next.symm
      exact mod_eq_of_mul_mod_eq hcop25 hmul_mod
    exact universal_mod_transition_cost_budget (M := 25) (o := 20) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun j hj => (hchain.2 j hj).1)
      (fun j hj => ⟨(hcost_props j hj).1, (hcost_props j hj).2.1⟩)
      (fun j hj => (hcost_props j hj).2.2)

end ModQSquareMarkovTransitionBudgets

/-! ## §4. Mandatory Triple Falsification & Exact Sharpness Attainments -/

section TripleFalsificationAndSharpness

/-- **Falsification 1 (`3x - 1 {5, 7}` & `{17..91}` Exact `mod 9` Equality, Weierstrass, AM–GM, & Energy)**:
Certifies BOTH genuine positive `3x - 1` cycles:
1. `{5, 7}` (`k = 2, S = 3`): EXACT `mod 9` equality `cost9Minus 5 7 + cost9Minus 7 5 = 1 + 2 = 3 = S`,
   exact Weierstrass `9 * 35 ≤ 8 * 35 + 3 * 12`, exact AM–GM `8 * (2 * 35)^2 ≤ (3 * 2 * 35 - 12)^2`,
   and exact node-sum energy conservation `(4 - 3) * 5 + 2 * 1 = (3 - 2) * 7 = 7`!
2. `{17, 25, 37, 55, 41, 61, 91}` (`k = 7, S = 11`): EXACT `mod 9` equality `sum(cost9Minus) = 11 = S`
   (`1 + 1 + 1 + 2 + 1 + 1 + 4 = 11`) AND exact node-sum energy conservation `269 = 269`! -/
theorem falsification_three_x_minus_one_exact_mod9_energy_and_weierstrass :
    syracuseMinusIter 2 5 = 5 ∧
    cost9Minus 5 7 + cost9Minus 7 5 = 3 ∧
    3 ^ 2 * (5 * 7) ≤ 2 ^ 3 * (5 * 7) + 3 * (5 + 7) ∧
    2 ^ 3 * (2 * (5 * 7)) ^ 2 ≤ (3 * 2 * (5 * 7) - (5 + 7)) ^ 2 ∧
    (4 - 3) * 5 + 2 * 1 = (3 - 2) * 7 ∧
    syracuseMinusIter 7 17 = 17 ∧
    cost9Minus 17 25 + cost9Minus 25 37 + cost9Minus 37 55 + cost9Minus 55 41 +
      cost9Minus 41 61 + cost9Minus 61 91 + cost9Minus 91 17 = 11 ∧
    (4 - 3) * 41 + (16 - 3) * 17 + 7 * 1 = (3 - 2) * (25 + 37 + 55 + 61 + 91) := by
  decide

/-- **Falsification 2 (ALL 3 Genuine Positive `5x + 1` Cycles: Exact `mod 25` Equality, `k = 2` Harmonic Equality, & Energy)**:
Certifies ALL THREE genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`):
1. `{1, 3}` (`k = 2, S = 5`): EXACT `mod 25` equality `1 + 4 = 5 = S`, LITERAL EXACT `k = 2` binomial
   harmonic equality `5^2 * 3 + 5 * (1 + 3) + 1 = 2^5 * 3 = 96`, and exact node-sum energy `11 = 11`!
2. `{13, 33, 83}` (`k = 3, S = 7`): EXACT `mod 25` equality `1 + 1 + 5 = 7 = S` & exact energy `351 = 351`!
3. `{17, 43, 27}` (`k = 3, S = 7`): EXACT `mod 25` equality `1 + 3 + 3 = 7 = S` & exact energy `132 = 132`! -/
theorem falsification_five_x_plus_one_all_three_exact_mod25_and_harmonic :
    syracuseFiveIter 2 1 = 1 ∧
    cost25Plus 1 3 + cost25Plus 3 1 = 5 ∧
    5 ^ 2 * (1 * 3) + 1 * 5 ^ 1 * (1 + 3) + 1 ^ 2 = 2 ^ 5 * (1 * 3) ∧
    (16 - 5) * 1 = (5 - 2) * 3 + 2 * 1 ∧
    syracuseFiveIter 3 13 = 13 ∧
    cost25Plus 13 33 + cost25Plus 33 83 + cost25Plus 83 13 = 7 ∧
    (32 - 5) * 13 = (5 - 2) * (33 + 83) + 3 * 1 ∧
    syracuseFiveIter 3 17 = 17 ∧
    cost25Plus 17 43 + cost25Plus 43 27 + cost25Plus 27 17 = 7 ∧
    (8 - 5) * (27 + 17) = (5 - 2) * 43 + 3 * 1 := by
  decide

/-- **Falsification 3 (Affine `k = 2` Exact Harmonic Equality & `ℤ_{(2)}` Rational `1 / 13` Separation)**:
1. `3x + 7 {5, 11}` (`k = 2, S = 4`) & `3x + 11 {1, 7}` (`k = 2, S = 6`): LITERAL EXACT `k = 2` binomial
   harmonic equalities `3^2 * 55 + 7 * 3 * 16 + 7^2 = 2^4 * 55 = 880` and `3^2 * 7 + 11 * 3 * 8 + 11^2 = 2^6 * 7 = 448`!
2. `ℤ_{(2)}` rational `1`-cycle **`1 / 13`** (`3x + 13 {1}`, `v = 4, k = 1, S = 4`):
   - `2 ^ 4 * 1 = 3 * 1 + 13` yet `cost9Plus 1 1 = 2 ≠ 4` (proving `cost9Plus` is strictly `c = 1`-specific!),
   - AND `3 ^ 1 * 8 ^ 1 = 24 > 5 ^ 1` (violating the nontrivial `3x + 1` `cost9 ≥ 4` frequency bound,
     proving `c = 1` + `x ≥ 2` positivity hypotheses are indispensable!)! -/
theorem falsification_affine_and_rational_cycles_exact_k2_and_mod9_separation :
    (2 ^ 1 * 11 = 3 * 5 + 7 ∧ 2 ^ 3 * 5 = 3 * 11 + 7 ∧
      3 ^ 2 * (5 * 11) + 7 * 3 * (5 + 11) + 7 ^ 2 = 2 ^ 4 * (5 * 11) ∧
      (8 - 3) * 5 = (3 - 2) * 11 + 2 * 7) ∧
    (2 ^ 1 * 7 = 3 * 1 + 11 ∧ 2 ^ 5 * 1 = 3 * 7 + 11 ∧
      3 ^ 2 * (1 * 7) + 11 * 3 * (1 + 7) + 11 ^ 2 = 2 ^ 6 * (1 * 7) ∧
      (32 - 3) * 1 = (3 - 2) * 7 + 2 * 11) ∧
    (2 ^ 4 * 1 = 3 * 1 + 13 ∧ cost9Plus 1 1 = 2 ∧ ¬ (2 ^ 4 % 9 = 2 ^ 2 % 9) ∧ 5 ^ 1 < 3 ^ 1 * 8 ^ 1) := by
  decide

end TripleFalsificationAndSharpness

end UniversalHarmonicProductEnergyAndModQSquareTheory

end
