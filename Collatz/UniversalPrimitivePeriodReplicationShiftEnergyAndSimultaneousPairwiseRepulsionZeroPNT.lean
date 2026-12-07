module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalSignedWNAFGapCollapseAndRationalTwoAdicCycleRepulsionZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Primitive-Period Cyclotomic Replication, Shift-Exponential / `L^2`-Variance Steiner Rigidity, and Simultaneous `(2, q)`-Adic Pairwise Node Self-Repulsion (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ k ≥ 1`, ZERO `Real.log`, ZERO Baker/PNT/Sieves)

This module establishes four universal pure-`ℕ`/`ℤ` structural laws across ALL odd `q ≥ 3`,
ALL odd affine shifts `c ≥ 1`, and ALL cycle lengths `k ≥ 1`, with ZERO real numbers,
ZERO `Real.log`, ZERO Baker/PNT, and ZERO valley sieves:

1. **§1. Universal `m`-Fold Cyclic Replication Factorization & Primitive-Period `IFF` Rigidity**:
   - `geomFactor A B m = ∑_{r=0}^{m-1} A^{m-1-r} B^r` with exact telescoping `(B - A) * geomFactor A B m = B^m - A^m`.
   - `exact_mfold_cyclic_replication_factorization`: Whenever `v` is `d`-periodic (`∀ i, v (i + d) = v i`),
     for EVERY `m : ℕ`: `qShiftSum v (m * d) = m * qShiftSum v d` AND
     `cycNumW q v (m * d) = cycNumW q v d * geomFactor (q ^ d) (2 ^ qShiftSum v d) m`!
   - `universal_cycle_primitive_period_iff_aperiodic_shifts` (BOTH `q x + c` AND `q x - c`):
     - Any node repeat `x i = x j` (`i < j < k`) extracts an EXACT sub-period `d = Nat.gcd (j - i) k`
       (`1 ≤ d < k, d ∣ k`) of BOTH `x` and `v`!
     - **PRIMITIVITY `↔` SHIFT APERIODICITY**:
       `(∀ i < k, ∀ j < k, x i = x j → i = j) ↔ (∀ d, 1 ≤ d → d < k → d ∣ k → ∃ i < k, v ((i + d) % k) ≠ v i)`!
     - Every primitive `k ≥ 2` cycle has NON-CONSTANT shifts and pairwise distinct rotated `cycNumW`!
2. **§2. Exact Shift-Exponential (`∑ 2^{v_j}`) & Shift-`L^2` (`∑ v_j^2`) Sandwiches with `IFF` Constant / Steiner `1`-Circuit Rigidity**:
   - `universal_shift_exponential_and_variance_sandwiches`: For ANY `1 ≤ k` and `∀ i < k, 1 ≤ v i`:
     - Pure-`ℕ` AM–GM lower bound: **`k ^ k * 2 ^ S ≤ (sumTwoPow v k) ^ k`**,
     - Exact sharp exponential ceiling: **`sumTwoPow v k ≤ 2 * (k - 1) + 2 ^ (S - k + 1)`**,
       with **EXACT EQUALITY `↔ ∃ j₀ < k, ∀ i < k, i ≠ j₀ → v i = 1`**!
     - Pure-`ℕ` Cauchy–Schwarz lower bound: **`S ^ 2 ≤ k * sumSq v k`**,
       with **EXACT EQUALITY `↔ ∀ i < k, ∀ j < k, v i = v j`**!
     - Exact sharp `L^2` ceiling: **`sumSq v k ≤ (k - 1) + (S - k + 1) ^ 2`**,
       with **EXACT EQUALITY `↔ ∃ j₀ < k, ∀ i < k, i ≠ j₀ → v i = 1`**!
   - `primitive_cycle_strict_shift_variance_and_node_sum_coupling`: Every primitive `k ≥ 2` cycle satisfies
     STRICT `S ^ 2 < k * sumSq v k` AND two-sided shift-weight coupling `m * sumTwoPow v k ≤ q * sumVal x k + k * c ≤ M * sumTwoPow v k`.
3. **§3. Universal Simultaneous `(2, q)`-Adic & `(2, 3)`-Adic Pairwise Node Self-Repulsion**:
   - `universal_simultaneous_two_q_adic_pairwise_self_repulsion`: For ANY two distinct nodes `x i ≠ x j`
     of ANY `k`-step `q x ± c` cycle (`3 ≤ q` odd, `1 ≤ c`, `2 ≤ k`) with `2 ^ a ∣ |x i - x j|` and `q ^ b ∣ |x i - x j|`:
     **`(q - 2) * 2 ^ (k - 1 + a) * q ^ b * D ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1))`**!
   - `collatz_and_qx_minus_one_zero_constant_simultaneous_pairwise_repulsion`:
     - On EVERY nontrivial `3x + 1` cycle (`∀ r ≤ k, 2 ≤ x r`), for ALL distinct nodes `x i ≠ x j`:
       **`3 * (2 ^ S - 3 ^ k) * |x i - x j| < 2 * 5 ^ k`** AND **`3 ^ (b + 1) * 2 ^ a < 2 * 5 ^ k`**!
     - On EVERY `q x - 1` cycle (`3 ≤ q` odd, `2 ≤ k`):
       **`(q - 2) * 2 ^ (k - 1 + a) * q ^ b * (q ^ k - 2 ^ S) < q ^ (2 * k - 1)`**!
4. **§4. Mandatory Triple Falsification & Exact Attainments**:
   - `3x - 1 {5, 7}` (double Steiner equality + replication) vs `{17..91}` (strict variance/exponential),
   - ALL 3 genuine positive `5x + 1` cycles (`{1, 3}` & `{13, 33, 83}` double Steiner equality vs `{17, 43, 27}` strict!),
   - **`ℤ_{(2)}` rational `2`-cycle `{1/145, 37/145}` (`3x + 145 {1, 37}`)**: attains `3 ^ 2 ∣ (37 - 1)` (`v_3 = 2 = k`!)
     AND BREAKS `3 ^ (b + 1) * 2 ^ a < 2 * 5 ^ k` (`108 > 50`), proving `c = 1` + `x ≥ 2` are indispensable!
-/

@[expose] public section

namespace UniversalPrimitivePeriodReplicationAndPairwiseRepulsion

open UniversalNineFourthsAndAllOddQEntropy
open UniversalSignedWNAFGapCollapseAndRationalRepulsion
open UniversalNegativeRationalRepulsionAndDualQXTheory

/-! ## §0. Fundamental Definitions -/

/-- Positive odd affine `q x + c` Syracuse chain (`2 ^ v i * x (i + 1) = q * x i + c`). -/
def AffPlusChain (q c : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k, 0 < x i ∧ x i % 2 = 1) ∧
  (∀ i < k, 1 ≤ v i ∧ 2 ^ v i * x (i + 1) = q * x i + c)

/-- Positive odd affine `q x - c` Syracuse chain (`2 ^ v i * x (i + 1) = q * x i - c`). -/
def AffMinusChain (q c : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i ≤ k, 0 < x i ∧ x i % 2 = 1) ∧
  (∀ i < k, 1 ≤ v i ∧ c < q * x i ∧ 2 ^ v i * x (i + 1) = q * x i - c)

/-- Pure-`ℕ` geometric-series factor `∑_{r=0}^{m-1} A^{m-1-r} B^r`. -/
def geomFactor (A B : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => A * geomFactor A B m + B ^ m

/-- Fundamental cycle numerator `∑_{i=0}^{k-1} q^{k-1-i} 2^{V_i}`. -/
def cycNumW (q : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => q * cycNumW q v k + 2 ^ qShiftSum v k

/-- Prefix sum `∑_{j=0}^{k-1} f j`. -/
def sumVal (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumVal f k + f k

/-- Sum of shift powers `∑_{j=0}^{k-1} 2 ^ v j`. -/
def sumTwoPow (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumTwoPow v k + 2 ^ v k

/-- Sum of squared shifts `∑_{j=0}^{k-1} (v j) ^ 2`. -/
def sumSq (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumSq v k + (v k) ^ 2

/-! ### Private Arithmetic & Algebraic Helpers -/

private theorem qShiftSum_congrW {v w : ℕ → ℕ} :
    ∀ k, (∀ i < k, v i = w i) → qShiftSum v k = qShiftSum w k
  | 0, _ => rfl
  | k + 1, h => by
    rw [qShiftSum, qShiftSum, qShiftSum_congrW k (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

private theorem qShiftSum_splitW (v : ℕ → ℕ) (a : ℕ) :
    ∀ b, qShiftSum v (a + b) = qShiftSum v a + qShiftSum (fun i => v (a + i)) b
  | 0 => by simp [qShiftSum]
  | b + 1 => by
    rw [← Nat.add_assoc, qShiftSum, qShiftSum_splitW v a b, qShiftSum]; omega

private theorem cycNumW_congr {q : ℕ} {v w : ℕ → ℕ} :
    ∀ k, (∀ i < k, v i = w i) → cycNumW q v k = cycNumW q w k
  | 0, _ => rfl
  | k + 1, h => by
    rw [cycNumW, cycNumW, cycNumW_congr k (fun i hi => h i (by omega)), qShiftSum_congrW k (fun i hi => h i (by omega))]

private theorem cycNumW_split (q : ℕ) (v : ℕ → ℕ) (a : ℕ) :
    ∀ b, cycNumW q v (a + b) =
      q ^ b * cycNumW q v a + 2 ^ qShiftSum v a * cycNumW q (fun i => v (a + i)) b
  | 0 => by simp [cycNumW]
  | b + 1 => by
    rw [← Nat.add_assoc, cycNumW, cycNumW_split q v a b, qShiftSum_splitW v a b, cycNumW, pow_add, pow_succ']
    ring

private theorem sumVal_congr {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j = g j) → sumVal f k = sumVal g k
  | 0, _ => rfl
  | k + 1, h => by
    rw [sumVal, sumVal, sumVal_congr k (fun j hj => h j (by omega)), h k (Nat.lt_succ_self k)]

private theorem sumVal_add (f g : ℕ → ℕ) :
    ∀ k, sumVal (fun j => f j + g j) k = sumVal f k + sumVal g k
  | 0 => rfl
  | k + 1 => by rw [sumVal, sumVal, sumVal, sumVal_add f g k]; omega

private theorem sumVal_const (c : ℕ) :
    ∀ k, sumVal (fun _ => c) k = k * c
  | 0 => by simp [sumVal]
  | k + 1 => by rw [sumVal, sumVal_const c k, Nat.succ_mul]

private theorem sumVal_mul_left (c : ℕ) (f : ℕ → ℕ) :
    ∀ k, sumVal (fun j => c * f j) k = c * sumVal f k
  | 0 => by simp [sumVal]
  | k + 1 => by rw [sumVal, sumVal, sumVal_mul_left c f k, Nat.mul_add]

private theorem sumVal_le_sumVal {f g : ℕ → ℕ} :
    ∀ k, (∀ j < k, f j ≤ g j) → sumVal f k ≤ sumVal g k
  | 0, _ => le_rfl
  | k + 1, h => by
    rw [sumVal, sumVal]
    have h1 := sumVal_le_sumVal k (fun j hj => h j (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem sumVal_shift_one {f : ℕ → ℕ} {k : ℕ} (hcyc : f k = f 0) :
    sumVal (fun j => f (j + 1)) k = sumVal f k := by
  have hgen : ∀ n, sumVal (fun j => f (j + 1)) n + f 0 = sumVal f n + f n := by
    intro n; induction n with
    | zero => simp [sumVal]
    | succ n ih => rw [sumVal, sumVal]; omega
  have h := hgen k; rw [hcyc] at h; omega

/-- Euclidean period-GCD lemma (`0` extra imports!): if `f` has periods `a` and `b`, it has period `Nat.gcd a b`. -/
private theorem period_gcd_of_periods {α : Type*} {f : ℕ → α} :
    ∀ (s a b : ℕ), a + b ≤ s → (∀ n, f (n + a) = f n) → (∀ n, f (n + b) = f n) →
      ∀ n, f (n + Nat.gcd a b) = f n := by
  intro s; induction s with
  | zero =>
    intro a b hs _ _ n
    have : a = 0 := by omega
    have : b = 0 := by omega
    subst a; subst b; simp
  | succ s ih =>
    intro a b hs ha hb
    cases a with
    | zero => simpa using hb
    | succ a' =>
      set a := a' + 1
      have ha_mul : ∀ t n, f (n + t * a) = f n := by
        intro t; induction t with
        | zero => intro n; simp
        | succ t iht =>
          intro n; rw [show n + (t + 1) * a = (n + t * a) + a by ring, ha, iht]
      by_cases hab : a ≤ b
      · have hmod_per : ∀ n, f (n + b % a) = f n := by
          intro n
          have hdm := Nat.div_add_mod b a
          calc f (n + b % a) = f ((n + b % a) + (b / a) * a) := (ha_mul (b / a) _).symm
            _ = f (n + b) := by congr 1; rw [mul_comm (b / a) a]; omega
            _ = f n := hb n
        have hlt : b % a < a := Nat.mod_lt b (Nat.succ_pos a')
        rw [Nat.gcd_rec a b]
        exact ih (b % a) a (by omega) hmod_per ha
      · cases b with
        | zero => simpa using ha
        | succ b' =>
          set b := b' + 1
          have hb_mul : ∀ t n, f (n + t * b) = f n := by
            intro t; induction t with
            | zero => intro n; simp
            | succ t iht =>
              intro n; rw [show n + (t + 1) * b = (n + t * b) + b by ring, hb, iht]
          have hmod_per : ∀ n, f (n + a % b) = f n := by
            intro n
            have hdm := Nat.div_add_mod a b
            calc f (n + a % b) = f ((n + a % b) + (a / b) * b) := (hb_mul (a / b) _).symm
              _ = f (n + a) := by congr 1; rw [mul_comm (a / b) b]; omega
              _ = f n := ha n
          have hlt : a % b < b := Nat.mod_lt a (Nat.succ_pos b')
          rw [Nat.gcd_comm a b, Nat.gcd_rec b a]
          exact ih (a % b) b (by omega) hmod_per hb

/-- Pure-`ℤ` Young / Bernoulli inequality for AM–GM of shift powers. -/
private theorem young_ineq_w41 (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ n : ℕ, ((n : ℤ) + 1) * A ^ n * B ≤ B ^ (n + 1) + (n : ℤ) * A ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := young_ineq_w41 A B hA hB n
    have hAn : 0 ≤ A ^ n := pow_nonneg hA n
    have hBmul : ((n : ℤ) + 1) * A ^ n * B * B ≤ (B ^ (n + 1) + (n : ℤ) * A ^ (n + 1)) * B :=
      mul_le_mul_of_nonneg_right ih hB
    have hsq : 0 ≤ ((n : ℤ) + 1) * A ^ n * (B - A) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hAn) (sq_nonneg (B - A))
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

/-! ## §1. Universal `m`-Fold Cyclic Replication Factorization & Primitive-Period `IFF` Rigidity -/

section ReplicationAndPrimitivePeriod

/-- **EXACT TELESCOPING IDENTITY FOR `geomFactor A B m`**:
1. If `A ≤ B`: **`(B - A) * geomFactor A B m = B ^ m - A ^ m`**,
2. If `B ≤ A`: **`(A - B) * geomFactor A B m = A ^ m - B ^ m`**! -/
theorem exact_geomFactor_telescoping (A B : ℕ) :
    ∀ m, (A ≤ B → (B - A) * geomFactor A B m = B ^ m - A ^ m) ∧
         (B ≤ A → (A - B) * geomFactor A B m = A ^ m - B ^ m)
  | 0 => ⟨fun _ => by simp [geomFactor], fun _ => by simp [geomFactor]⟩
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := exact_geomFactor_telescoping A B m
    refine ⟨fun hAB => ?_, fun hBA => ?_⟩
    · have hpow : A ^ m ≤ B ^ m := Nat.pow_le_pow_left hAB m
      have hpow1 : A ^ (m + 1) ≤ B ^ (m + 1) := Nat.pow_le_pow_left hAB (m + 1)
      have hz : ((B - A : ℕ) : ℤ) * (geomFactor A B (m + 1) : ℤ) = ((B ^ (m + 1) - A ^ (m + 1) : ℕ) : ℤ) := by
        have hih_z : ((B - A : ℕ) : ℤ) * (geomFactor A B m : ℤ) = (B : ℤ) ^ m - (A : ℤ) ^ m := by
          have := ih1 hAB
          have h1 : (((B - A) * geomFactor A B m : ℕ) : ℤ) = ((B ^ m - A ^ m : ℕ) : ℤ) := by exact_mod_cast this
          rw [Nat.cast_mul, Nat.cast_sub hpow] at h1; push_cast at h1; exact h1
        rw [geomFactor, Nat.cast_sub hpow1]
        push_cast [Nat.cast_sub hAB]
        calc ((B : ℤ) - (A : ℤ)) * ((A : ℤ) * (geomFactor A B m : ℤ) + (B : ℤ) ^ m)
            = (A : ℤ) * (((B : ℤ) - (A : ℤ)) * (geomFactor A B m : ℤ)) + ((B : ℤ) - (A : ℤ)) * (B : ℤ) ^ m := by ring
          _ = (A : ℤ) * ((B : ℤ) ^ m - (A : ℤ) ^ m) + ((B : ℤ) - (A : ℤ)) * (B : ℤ) ^ m := by
              rw [Nat.cast_sub hAB] at hih_z; rw [hih_z]
          _ = (B : ℤ) ^ (m + 1) - (A : ℤ) ^ (m + 1) := by rw [pow_succ' (B : ℤ) m, pow_succ' (A : ℤ) m]; ring
      exact_mod_cast hz
    · have hpow : B ^ m ≤ A ^ m := Nat.pow_le_pow_left hBA m
      have hpow1 : B ^ (m + 1) ≤ A ^ (m + 1) := Nat.pow_le_pow_left hBA (m + 1)
      have hz : ((A - B : ℕ) : ℤ) * (geomFactor A B (m + 1) : ℤ) = ((A ^ (m + 1) - B ^ (m + 1) : ℕ) : ℤ) := by
        have hih_z : ((A - B : ℕ) : ℤ) * (geomFactor A B m : ℤ) = (A : ℤ) ^ m - (B : ℤ) ^ m := by
          have := ih2 hBA
          have h1 : (((A - B) * geomFactor A B m : ℕ) : ℤ) = ((A ^ m - B ^ m : ℕ) : ℤ) := by exact_mod_cast this
          rw [Nat.cast_mul, Nat.cast_sub hpow] at h1; push_cast at h1; exact h1
        rw [geomFactor, Nat.cast_sub hpow1]
        push_cast [Nat.cast_sub hBA]
        calc ((A : ℤ) - (B : ℤ)) * ((A : ℤ) * (geomFactor A B m : ℤ) + (B : ℤ) ^ m)
            = (A : ℤ) * (((A : ℤ) - (B : ℤ)) * (geomFactor A B m : ℤ)) + ((A : ℤ) - (B : ℤ)) * (B : ℤ) ^ m := by ring
          _ = (A : ℤ) * ((A : ℤ) ^ m - (B : ℤ) ^ m) + ((A : ℤ) - (B : ℤ)) * (B : ℤ) ^ m := by
              rw [Nat.cast_sub hBA] at hih_z; rw [hih_z]
          _ = (A : ℤ) ^ (m + 1) - (B : ℤ) ^ (m + 1) := by rw [pow_succ' (A : ℤ) m, pow_succ' (B : ℤ) m]; ring
      exact_mod_cast hz

/-- **EXACT `m`-FOLD CYCLIC REPLICATION FACTORIZATION OF `qShiftSum` & `cycNumW`**:
Whenever `v` is `d`-periodic (`∀ i, v (i + d) = v i`), for EVERY `m : ℕ`:
1. **`qShiftSum v (m * d) = m * qShiftSum v d`**,
2. **`cycNumW q v (m * d) = cycNumW q v d * geomFactor (q ^ d) (2 ^ qShiftSum v d) m`**! -/
theorem exact_mfold_cyclic_replication_factorization {q d : ℕ} {v : ℕ → ℕ}
    (hper : ∀ i, v (i + d) = v i) :
    ∀ m, qShiftSum v (m * d) = m * qShiftSum v d ∧
         cycNumW q v (m * d) = cycNumW q v d * geomFactor (q ^ d) (2 ^ qShiftSum v d) m := by
  have hper_mul : ∀ t i, v (t * d + i) = v i := by
    intro t; induction t with
    | zero => intro i; simp
    | succ t iht =>
      intro i; rw [show (t + 1) * d + i = (t * d + i) + d by ring, hper, iht]
  intro m; induction m with
  | zero => simp [qShiftSum, cycNumW, geomFactor]
  | succ m ih =>
    have hstep_sum : qShiftSum v ((m + 1) * d) = (m + 1) * qShiftSum v d := by
      rw [Nat.succ_mul, qShiftSum_splitW v (m * d) d, ih.1,
        qShiftSum_congrW d (fun i _ => hper_mul m i), Nat.succ_mul]
    refine ⟨hstep_sum, ?_⟩
    rw [Nat.succ_mul, cycNumW_split q v (m * d) d, ih.1, ih.2,
      cycNumW_congr d (fun i _ => hper_mul m i), geomFactor, pow_mul]
    ring

/-- **UNIVERSAL PRIMITIVE-PERIOD `IFF` SHIFT-APERIODICITY THEOREM (`∀ q, c, k ≥ 1`, BOTH `q x ± c`)**:
On EVERY positive `k`-step `q x + c` or `q x - c` cycle (`1 ≤ k`, `x k = x 0`):
1. **Exact Sub-Period Extraction**: If `x i = x j` (`i < j < k`), then `d := Nat.gcd (j - i) k` satisfies
   `1 ≤ d ∧ d < k ∧ d ∣ k ∧ (∀ r < k, x ((r + d) % k) = x r ∧ v ((r + d) % k) = v r)`!
2. **PRIMITIVITY `↔` SHIFT APERIODICITY**:
   **`(∀ i < k, ∀ j < k, x i = x j → i = j) ↔ (∀ d, 1 ≤ d → d < k → d ∣ k → ∃ i < k, v ((i + d) % k) ≠ v i)`**!
3. **Non-Constant Shift Corollary (`2 ≤ k`)**: Every primitive `k`-step cycle (`2 ≤ k`) has
   **`∃ i < k, ∃ j < k, v i ≠ v j`**! -/
theorem universal_cycle_primitive_period_iff_aperiodic_shifts {q c k : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hcyc : x k = x 0)
    (hchain : AffPlusChain q c x v k ∨ AffMinusChain q c x v k) :
    (∀ i j, i < j → j < k → x i = x j →
      let d := Nat.gcd (j - i) k
      1 ≤ d ∧ d < k ∧ d ∣ k ∧ ∀ r < k, x ((r + d) % k) = x r ∧ v ((r + d) % k) = v r) ∧
    ((∀ i < k, ∀ j < k, x i = x j → i = j) ↔
      (∀ d, 1 ≤ d → d < k → d ∣ k → ∃ i < k, v ((i + d) % k) ≠ v i)) ∧
    (2 ≤ k → (∀ i < k, ∀ j < k, x i = x j → i = j) → ∃ i < k, ∃ j < k, v i ≠ v j) := by
  set X : ℕ → ℕ := fun n => x (n % k)
  set V : ℕ → ℕ := fun n => v (n % k)
  have hX_per : ∀ n, X (n + k) = X n := fun n => by dsimp only [X]; rw [Nat.add_mod_right]
  have hV_per : ∀ n, V (n + k) = V n := fun n => by dsimp only [V]; rw [Nat.add_mod_right]
  have hX_odd : ∀ n, 0 < X n ∧ X n % 2 = 1 := by
    intro n; dsimp only [X]
    rcases hchain with hp | hm
    · exact hp.1 (n % k) (le_of_lt (Nat.mod_lt _ (by omega)))
    · exact hm.1 (n % k) (le_of_lt (Nat.mod_lt _ (by omega)))
  have hX_next : ∀ n, x (n % k + 1) = X (n + 1) := by
    intro n; dsimp only [X]
    have hlt : n % k < k := Nat.mod_lt _ (by omega)
    have hmod : (n + 1) % k = (n % k + 1) % k := by
      rw [Nat.add_mod n 1 k, ← Nat.mod_mod n k, ← Nat.add_mod, Nat.mod_mod]
    by_cases hlast : n % k + 1 < k
    · rw [hmod, Nat.mod_eq_of_lt hlast]
    · have heq : n % k + 1 = k := by omega
      rw [hmod, heq, Nat.mod_self, hcyc]
  have hstep_det : ∀ a b, X a = X b → V a = V b ∧ X (a + 1) = X (b + 1) := by
    intro a b hab
    have hodd_a := (hX_odd (a + 1)).2
    have hodd_b := (hX_odd (b + 1)).2
    have hmul : 2 ^ V a * X (a + 1) = 2 ^ V b * X (b + 1) := by
      rcases hchain with hp | hm
      · have ha := (hp.2 (a % k) (Nat.mod_lt _ (by omega))).2
        have hb := (hp.2 (b % k) (Nat.mod_lt _ (by omega))).2
        rw [hX_next a] at ha; rw [hX_next b] at hb
        dsimp only [X, V] at hab ⊢
        rw [ha, hb, hab]
      · have ha := (hm.2 (a % k) (Nat.mod_lt _ (by omega))).2.2
        have hb := (hm.2 (b % k) (Nat.mod_lt _ (by omega))).2.2
        rw [hX_next a] at ha; rw [hX_next b] at hb
        dsimp only [X, V] at hab ⊢
        rw [ha, hb, hab]
    have hu1 := twoVal_unique hodd_a hmul
    have hu2 := twoVal_unique hodd_b (rfl : 2 ^ V b * X (b + 1) = _)
    exact ⟨hu1.1.symm.trans hu2.1, hu1.2.symm.trans hu2.2⟩
  have hfwd_eq : ∀ a b, X a = X b → ∀ t, X (a + t) = X (b + t) ∧ V (a + t) = V (b + t) := by
    intro a b hab t
    have hX_t : ∀ t, X (a + t) = X (b + t) := by
      intro t; induction t with
      | zero => simpa using hab
      | succ t iht => exact (hstep_det (a + t) (b + t) iht).2
    exact ⟨hX_t t, (hstep_det (a + t) (b + t) (hX_t t)).1⟩
  have hextract : ∀ i j, i < j → j < k → x i = x j →
      let d := Nat.gcd (j - i) k
      1 ≤ d ∧ d < k ∧ d ∣ k ∧ ∀ r < k, x ((r + d) % k) = x r ∧ v ((r + d) % k) = v r := by
    intro i j hij hjk hxij
    set p := j - i
    set d := Nat.gcd p k
    have hXiXj : X i = X j := by dsimp only [X]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hjk]; exact hxij
    have hX_p : ∀ n, X (n + p) = X n := by
      intro n
      have hmul_k : ∀ y m, X (y + m * k) = X y := by
        intro y m; induction m with
        | zero => simp
        | succ m ihm => rw [show y + (m + 1) * k = (y + m * k) + k by ring, hX_per, ihm]
      set t := n + i * k - i
      have hit : i + t = n + i * k := by
        have : i ≤ i * k := Nat.le_mul_of_pos_right i (by omega)
        dsimp only [t]; omega
      have hjt : j + t = (n + p) + i * k := by dsimp only [p]; omega
      have heq := (hfwd_eq i j hXiXj t).1
      rw [hit, hjt, hmul_k n i, hmul_k (n + p) i] at heq
      exact heq.symm
    have hX_d : ∀ n, X (n + d) = X n := period_gcd_of_periods (p + k) p k le_rfl hX_p hX_per
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right p (by omega)
    have hd_le_p : d ≤ p := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p k)
    have hd_lt_k : d < k := by dsimp only [p] at hd_le_p; omega
    have hd_dvd : d ∣ k := Nat.gcd_dvd_right p k
    refine ⟨hd_pos, hd_lt_k, hd_dvd, fun r hr => ?_⟩
    have hXr : X (r + d) = X r := hX_d r
    have hVr : V (r + d) = V r := (hstep_det (r + d) r hXr).1
    dsimp only [X, V] at hXr hVr
    rw [Nat.mod_eq_of_lt hr] at hXr hVr
    exact ⟨hXr, hVr⟩
  -- Forward `k`-step equation on `(X, V)` to prove `d`-periodic `V` implies `X d = X 0`!
  have hfwd_X : ∀ n,
      (AffPlusChain q c x v k → 2 ^ qShiftSum V n * X n = q ^ n * X 0 + c * cycNumW q V n) ∧
      (AffMinusChain q c x v k → 2 ^ qShiftSum V n * X n + c * cycNumW q V n = q ^ n * X 0) := by
    intro n; induction n with
    | zero => exact ⟨fun _ => by simp [qShiftSum, cycNumW], fun _ => by simp [qShiftSum, cycNumW]⟩
    | succ n ih =>
      refine ⟨fun hp => ?_, fun hm => ?_⟩
      · have hprev := ih.1 hp
        have hst := (hp.2 (n % k) (Nat.mod_lt _ (by omega))).2
        rw [hX_next n] at hst
        simp only [qShiftSum, cycNumW, pow_add, pow_succ']
        calc 2 ^ qShiftSum V n * 2 ^ V n * X (n + 1)
            = 2 ^ qShiftSum V n * (2 ^ V n * X (n + 1)) := by ring
          _ = 2 ^ qShiftSum V n * (q * X n + c) := by dsimp only [X, V]; rw [hst]
          _ = q * (2 ^ qShiftSum V n * X n) + c * 2 ^ qShiftSum V n := by ring
          _ = q * (q ^ n * X 0 + c * cycNumW q V n) + c * 2 ^ qShiftSum V n := by rw [hprev]
          _ = q * q ^ n * X 0 + c * (q * cycNumW q V n + 2 ^ qShiftSum V n) := by ring
      · have hprev := ih.2 hm
        have hlt := (hm.2 (n % k) (Nat.mod_lt _ (by omega))).2.1
        have hst := (hm.2 (n % k) (Nat.mod_lt _ (by omega))).2.2
        rw [hX_next n] at hst
        have hadd : 2 ^ V n * X (n + 1) + c = q * X n := by dsimp only [X, V] at hst ⊢; omega
        simp only [qShiftSum, cycNumW, pow_add, pow_succ']
        calc 2 ^ qShiftSum V n * 2 ^ V n * X (n + 1) + c * (q * cycNumW q V n + 2 ^ qShiftSum V n)
            = 2 ^ qShiftSum V n * (2 ^ V n * X (n + 1) + c) + q * (c * cycNumW q V n) := by ring
          _ = 2 ^ qShiftSum V n * (q * X n) + q * (c * cycNumW q V n) := by rw [hadd]
          _ = q * (2 ^ qShiftSum V n * X n + c * cycNumW q V n) := by ring
          _ = q * (q ^ n * X 0) := by rw [hprev]
          _ = q * q ^ n * X 0 := by ring
  have hiff : (∀ i < k, ∀ j < k, x i = x j → i = j) ↔
      (∀ d, 1 ≤ d → d < k → d ∣ k → ∃ i < k, v ((i + d) % k) ≠ v i) := by
    constructor
    · intro hprim d hd1 hdk hdvd
      by_contra hno; push Not at hno
      have hV_d : ∀ i, V (i + d) = V i := by
        intro i; dsimp only [V]
        have h1 : (i + d) % k = (i % k + d) % k := by
          rw [Nat.add_mod i d k, ← Nat.mod_mod i k, ← Nat.add_mod, Nat.mod_mod]
        rw [h1]; exact hno (i % k) (Nat.mod_lt _ (by omega))
      -- Compare `k`-step equation starting at `0` vs starting at `d` (`X_d n := X (n + d)`):
      have hXd_eq : X d = X 0 := by
        have hV_shift : ∀ i, V (d + i) = V i := fun i => by rw [add_comm]; exact hV_d i
        have hfwd_d : ∀ n,
            (AffPlusChain q c x v k → 2 ^ qShiftSum V n * X (d + n) = q ^ n * X d + c * cycNumW q V n) ∧
            (AffMinusChain q c x v k → 2 ^ qShiftSum V n * X (d + n) + c * cycNumW q V n = q ^ n * X d) := by
          intro n; induction n with
          | zero => exact ⟨fun _ => by simp [qShiftSum, cycNumW], fun _ => by simp [qShiftSum, cycNumW]⟩
          | succ n ihn =>
            refine ⟨fun hp => ?_, fun hm => ?_⟩
            · have hprev := ihn.1 hp
              have hst := (hp.2 ((d + n) % k) (Nat.mod_lt _ (by omega))).2
              rw [hX_next (d + n)] at hst
              have hVn : V (d + n) = V n := hV_shift n
              rw [show d + (n + 1) = (d + n) + 1 by omega]
              simp only [qShiftSum, cycNumW, pow_add, pow_succ']
              calc 2 ^ qShiftSum V n * 2 ^ V n * X (d + n + 1)
                  = 2 ^ qShiftSum V n * (2 ^ V (d + n) * X (d + n + 1)) := by rw [hVn]; ring
                _ = 2 ^ qShiftSum V n * (q * X (d + n) + c) := by dsimp only [X, V]; rw [hst]
                _ = q * (2 ^ qShiftSum V n * X (d + n)) + c * 2 ^ qShiftSum V n := by ring
                _ = q * (q ^ n * X d + c * cycNumW q V n) + c * 2 ^ qShiftSum V n := by rw [hprev]
                _ = q * q ^ n * X d + c * (q * cycNumW q V n + 2 ^ qShiftSum V n) := by ring
            · have hprev := ihn.2 hm
              have hlt := (hm.2 ((d + n) % k) (Nat.mod_lt _ (by omega))).2.1
              have hst := (hm.2 ((d + n) % k) (Nat.mod_lt _ (by omega))).2.2
              rw [hX_next (d + n)] at hst
              have hVn : V (d + n) = V n := hV_shift n
              have hadd : 2 ^ V (d + n) * X (d + n + 1) + c = q * X (d + n) := by dsimp only [X, V] at hst ⊢; omega
              rw [show d + (n + 1) = (d + n) + 1 by omega]
              simp only [qShiftSum, cycNumW, pow_add, pow_succ']
              calc 2 ^ qShiftSum V n * 2 ^ V n * X (d + n + 1) + c * (q * cycNumW q V n + 2 ^ qShiftSum V n)
                  = 2 ^ qShiftSum V n * (2 ^ V (d + n) * X (d + n + 1) + c) + q * (c * cycNumW q V n) := by rw [hVn]; ring
                _ = 2 ^ qShiftSum V n * (q * X (d + n)) + q * (c * cycNumW q V n) := by rw [hadd]
                _ = q * (2 ^ qShiftSum V n * X (d + n) + c * cycNumW q V n) := by ring
                _ = q * (q ^ n * X d) := by rw [hprev]
                _ = q * q ^ n * X d := by ring
        have hNpos : 0 < cycNumW q V k := by
          cases k with
          | zero => omega
          | succ m => rw [cycNumW]; have := Nat.pow_pos (a := 2) (n := qShiftSum V m) (by decide); omega
        rcases hchain with hp | hm
        · have h0 := (hfwd_X k).1 hp
          have hd_eq := (hfwd_d k).1 hp
          rw [hX_per d] at hd_eq
          have hXk : X k = X 0 := by dsimp only [X]; rw [Nat.mod_self, Nat.zero_mod]
          rw [hXk] at h0
          have hlt : q ^ k < 2 ^ qShiftSum V k := by
            have : 0 < c * cycNumW q V k := Nat.mul_pos hc hNpos
            exact Nat.lt_of_mul_lt_mul_right (by omega : q ^ k * X 0 < 2 ^ qShiftSum V k * X 0)
          have hsub : (2 ^ qShiftSum V k - q ^ k) * X d = (2 ^ qShiftSum V k - q ^ k) * X 0 := by
            rw [Nat.sub_mul, Nat.sub_mul]; omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) hsub
        · have h0 := (hfwd_X k).2 hm
          have hd_eq := (hfwd_d k).2 hm
          rw [hX_per d] at hd_eq
          have hXk : X k = X 0 := by dsimp only [X]; rw [Nat.mod_self, Nat.zero_mod]
          rw [hXk] at h0
          have hlt : 2 ^ qShiftSum V k < q ^ k := by
            have : 0 < c * cycNumW q V k := Nat.mul_pos hc hNpos
            exact Nat.lt_of_mul_lt_mul_right (by omega : 2 ^ qShiftSum V k * X 0 < q ^ k * X 0)
          have hsub : (q ^ k - 2 ^ qShiftSum V k) * X d = (q ^ k - 2 ^ qShiftSum V k) * X 0 := by
            rw [Nat.sub_mul, Nat.sub_mul]; omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) hsub
      dsimp only [X] at hXd_eq
      rw [Nat.mod_eq_of_lt hdk, Nat.zero_mod] at hXd_eq
      have := hprim d hdk 0 (by omega) hXd_eq; omega
    · intro haper i hi j hj hxij
      by_contra hne
      by_cases hlt : i < j
      · have hex := hextract i j hlt hj hxij
        obtain ⟨r, hr, hne_v⟩ := haper (Nat.gcd (j - i) k) hex.1 hex.2.1 hex.2.2.1
        exact hne_v (hex.2.2.2 r hr).2
      · have hex := hextract j i (by omega) hi hxij.symm
        obtain ⟨r, hr, hne_v⟩ := haper (Nat.gcd (i - j) k) hex.1 hex.2.1 hex.2.2.1
        exact hne_v (hex.2.2.2 r hr).2
  refine ⟨hextract, hiff, fun hk2 hprim => ?_⟩
  obtain ⟨i, hi, hne⟩ := hiff.mp hprim 1 le_rfl (by omega) (one_dvd k)
  exact ⟨(i + 1) % k, Nat.mod_lt _ (by omega), i, hi, hne⟩

end ReplicationAndPrimitivePeriod

/-! ## §2. Exact Shift-Exponential (`∑ 2^{v_j}`) & Shift-`L^2` (`∑ v_j^2`) Sandwiches with `IFF` Rigidity -/

section ShiftExponentialAndVarianceSandwiches

/-- **UNIVERSAL SHIFT-EXPONENTIAL & SHIFT-`L^2` TWO-SIDED SANDWICHES WITH `IFF` CONSTANT & STEINER RIGIDITY**:
For ANY `1 ≤ k` and ANY positive shift sequence `v` (`∀ i < k, 1 ≤ v i`), letting `S := qShiftSum v k`:
1. **Pure-`ℕ` AM–GM Shift-Exponential Lower Bound**: **`k ^ k * 2 ^ S ≤ (sumTwoPow v k) ^ k`**,
2. **Exact Sharp Shift-Exponential Ceiling & `IFF` Steiner Rigidity**:
   **`sumTwoPow v k ≤ 2 * (k - 1) + 2 ^ (S - k + 1)`**,
   with **EXACT EQUALITY `↔ ∃ j₀ < k, ∀ i < k, i ≠ j₀ → v i = 1`**!
3. **Exact Pure-`ℕ` Cauchy–Schwarz `L^2` Lower Bound & `IFF` Constant Rigidity**:
   **`S ^ 2 ≤ k * sumSq v k`**,
   with **EXACT EQUALITY `↔ ∀ i < k, ∀ j < k, v i = v j`**!
4. **Exact Sharp `L^2` Ceiling & `IFF` Steiner Rigidity**:
   **`sumSq v k ≤ (k - 1) + (S - k + 1) ^ 2`**,
   with **EXACT EQUALITY `↔ ∃ j₀ < k, ∀ i < k, i ≠ j₀ → v i = 1`**! -/
theorem universal_shift_exponential_and_variance_sandwiches {k : ℕ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hv : ∀ i < k, 1 ≤ v i) :
    let S := qShiftSum v k
    k ^ k * 2 ^ S ≤ (sumTwoPow v k) ^ k ∧
    sumTwoPow v k ≤ 2 * (k - 1) + 2 ^ (S - k + 1) ∧
    (sumTwoPow v k = 2 * (k - 1) + 2 ^ (S - k + 1) ↔ ∃ j₀ < k, ∀ i < k, i ≠ j₀ → v i = 1) ∧
    S ^ 2 ≤ k * sumSq v k ∧
    (S ^ 2 = k * sumSq v k ↔ ∀ i < k, ∀ j < k, v i = v j) ∧
    sumSq v k ≤ (k - 1) + (S - k + 1) ^ 2 ∧
    (sumSq v k = (k - 1) + (S - k + 1) ^ 2 ↔ ∃ j₀ < k, ∀ i < k, i ≠ j₀ → v i = 1) := by
  have hS_ge : ∀ n, (∀ i < n, 1 ≤ v i) → n ≤ qShiftSum v n := by
    intro n; induction n with
    | zero => intro _; exact le_rfl
    | succ n ihn => intro h; rw [qShiftSum]; have := ihn (fun i hi => h i (by omega)); have := h n (Nat.lt_succ_self n); omega
  -- 1. Pure-`ℕ` AM–GM for `sumTwoPow`:
  have hamgm : ∀ n, n ^ n * 2 ^ qShiftSum v n ≤ (sumTwoPow v n) ^ n := by
    intro n; induction n with
    | zero => simp [qShiftSum, sumTwoPow]
    | succ n ih =>
      cases n with
      | zero => simp [qShiftSum, sumTwoPow]
      | succ m' =>
        set m := m' + 1
        have hm_pos : 0 < m := Nat.succ_pos m'
        set S0 := sumTwoPow v m
        set b := 2 ^ v m
        have hy := young_ineq_w41 (((m : ℤ) + 1) * (S0 : ℤ)) ((m : ℤ) * ((S0 : ℤ) + (b : ℤ)))
          (by positivity) (by positivity) m
        have hstep_z : (m : ℤ) * ((m : ℤ) + 1) ^ (m + 1) * (S0 : ℤ) ^ m * (b : ℤ) ≤
            (m : ℤ) * (m : ℤ) ^ m * ((S0 : ℤ) + (b : ℤ)) ^ (m + 1) := by
          have h1 : ((m : ℤ) + 1) * (((m : ℤ) + 1) * (S0 : ℤ)) ^ m * ((m : ℤ) * ((S0 : ℤ) + (b : ℤ))) -
              (m : ℤ) * (((m : ℤ) + 1) * (S0 : ℤ)) ^ (m + 1) =
              (m : ℤ) * ((m : ℤ) + 1) ^ (m + 1) * (S0 : ℤ) ^ m * (b : ℤ) := by
            rw [mul_pow, mul_pow, pow_succ ((m : ℤ) + 1) m, pow_succ (S0 : ℤ) m]; ring
          have h2 : ((m : ℤ) * ((S0 : ℤ) + (b : ℤ))) ^ (m + 1) =
              (m : ℤ) * (m : ℤ) ^ m * ((S0 : ℤ) + (b : ℤ)) ^ (m + 1) := by
            rw [mul_pow, pow_succ (m : ℤ) m]; ring
          linarith
        have hstep_nat : m * ((m + 1) ^ (m + 1) * S0 ^ m * b) ≤ m * (m ^ m * (S0 + b) ^ (m + 1)) := by
          have : ((m * ((m + 1) ^ (m + 1) * S0 ^ m * b) : ℕ) : ℤ) ≤
              ((m * (m ^ m * (S0 + b) ^ (m + 1)) : ℕ) : ℤ) := by push_cast; linarith
          exact_mod_cast this
        have hstep : (m + 1) ^ (m + 1) * S0 ^ m * b ≤ m ^ m * (S0 + b) ^ (m + 1) :=
          Nat.le_of_mul_le_mul_left hstep_nat hm_pos
        have hmul : m ^ m * ((m + 1) ^ (m + 1) * (2 ^ qShiftSum v m * b)) ≤ m ^ m * (S0 + b) ^ (m + 1) := by
          calc m ^ m * ((m + 1) ^ (m + 1) * (2 ^ qShiftSum v m * b))
              = (m + 1) ^ (m + 1) * (m ^ m * 2 ^ qShiftSum v m) * b := by ring
            _ ≤ (m + 1) ^ (m + 1) * S0 ^ m * b :=
                Nat.mul_le_mul_right b (Nat.mul_le_mul_left ((m + 1) ^ (m + 1)) ih)
            _ ≤ m ^ m * (S0 + b) ^ (m + 1) := hstep
        have hfin := Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hm_pos)
        simpa [qShiftSum, sumTwoPow, pow_add, m, S0, b] using hfin
  -- Pairwise convex merge lemma for `2^a + 2^b ≤ 2 + 2^(a + b - 1)`:
  have hmerge_exp : ∀ a b, 1 ≤ a → 1 ≤ b →
      2 ^ a + 2 ^ b ≤ 2 + 2 ^ (a + b - 1) ∧
      (2 ^ a + 2 ^ b = 2 + 2 ^ (a + b - 1) ↔ a = 1 ∨ b = 1) := by
    intro a b ha hb
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
    have h1 : 1 ≤ 2 ^ a' := Nat.one_le_pow a' 2 (by decide)
    have h2 : 1 ≤ 2 ^ b' := Nat.one_le_pow b' 2 (by decide)
    have hprod : 2 * ((2 ^ a' - 1) * (2 ^ b' - 1)) + (2 ^ (a' + 1) + 2 ^ (b' + 1)) =
        2 + 2 ^ (a' + 1 + (b' + 1) - 1) := by
      have hexp : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
      rw [hexp, pow_succ, pow_succ, pow_succ, pow_add]
      have hz : ((2 * ((2 ^ a' - 1) * (2 ^ b' - 1)) + (2 ^ a' * 2 + 2 ^ b' * 2) : ℕ) : ℤ) =
          ((2 + 2 ^ a' * 2 ^ b' * 2 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub h1, Nat.cast_sub h2]; ring
      exact_mod_cast hz
    refine ⟨by omega, ⟨fun heq => ?_, fun hor => ?_⟩⟩
    · have h0 : (2 ^ a' - 1) * (2 ^ b' - 1) = 0 := by omega
      rcases Nat.mul_eq_zero.mp h0 with ha0 | hb0
      · left
        have h2a : 2 ^ a' = 1 := by omega
        by_contra hne
        have : 2 ^ 1 ≤ 2 ^ a' := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · right
        have h2b : 2 ^ b' = 1 := by omega
        by_contra hne
        have : 2 ^ 1 ≤ 2 ^ b' := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    · rcases hor with ha1 | hb1
      · have ha0 : a' = 0 := by omega
        subst ha0
        rw [show 0 + 1 + (b' + 1) - 1 = b' + 1 by omega]; ring
      · have hb0 : b' = 0 := by omega
        subst hb0
        rw [show a' + 1 + (0 + 1) - 1 = a' + 1 by omega]; ring
  -- 2. Sharp exponential ceiling & `IFF` Steiner rigidity:
  have hexp_ub : ∀ n, 1 ≤ n → (∀ i < n, 1 ≤ v i) →
      sumTwoPow v n ≤ 2 * (n - 1) + 2 ^ (qShiftSum v n - n + 1) ∧
      (sumTwoPow v n = 2 * (n - 1) + 2 ^ (qShiftSum v n - n + 1) ↔
        ∃ j₀ < n, ∀ i < n, i ≠ j₀ → v i = 1) := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      cases n with
      | zero =>
        intro _ hv1
        simp only [sumTwoPow, qShiftSum, Nat.sub_self, mul_zero, zero_add]
        have hv0 := hv1 0 (by decide)
        have : v 0 - 1 + 1 = v 0 := by omega
        rw [this]
        exact ⟨le_rfl, ⟨fun _ => ⟨0, by decide, fun i hi hne => by omega⟩, fun _ => rfl⟩⟩
      | succ m' =>
        set m := m' + 1
        intro _ hvm1
        obtain ⟨ih_le, ih_iff⟩ := ih (Nat.succ_pos m') (fun i hi => hvm1 i (by omega))
        have hSm : m ≤ qShiftSum v m := hS_ge m (fun i hi => hvm1 i (by omega))
        set A := qShiftSum v m - m + 1
        set B := v m
        have hA1 : 1 ≤ A := by dsimp only [A]; omega
        have hB1 : 1 ≤ B := hvm1 m (Nat.lt_succ_self m)
        obtain ⟨hm_le, hm_iff⟩ := hmerge_exp A B hA1 hB1
        have hAB_eq : A + B - 1 = qShiftSum v (m + 1) - (m + 1) + 1 := by
          have hSm1 : qShiftSum v (m + 1) = qShiftSum v m + v m := rfl
          dsimp only [A, B]; omega
        have hstp : sumTwoPow v (m + 1) = sumTwoPow v m + 2 ^ B := rfl
        have hstep_le : sumTwoPow v (m + 1) ≤ 2 * m + 2 ^ (qShiftSum v (m + 1) - (m + 1) + 1) := by
          rw [hstp, ← hAB_eq]
          have hm2 : 2 * (m - 1) + 2 = 2 * m := by dsimp only [m]; simp only [Nat.add_sub_cancel]; ring
          linarith [ih_le, hm_le]
        change sumTwoPow v (m + 1) ≤ 2 * m + 2 ^ (qShiftSum v (m + 1) - (m + 1) + 1) ∧
          (sumTwoPow v (m + 1) = 2 * m + 2 ^ (qShiftSum v (m + 1) - (m + 1) + 1) ↔
            ∃ j₀ < m + 1, ∀ i < m + 1, i ≠ j₀ → v i = 1)
        refine ⟨hstep_le, ⟨fun heq => ?_, fun ⟨j₀, hj₀, hall⟩ => ?_⟩⟩
        · have heq' : sumTwoPow v m + 2 ^ B = 2 * m + 2 ^ (A + B - 1) := by
            rw [← hstp, hAB_eq]; exact heq
          have h1 : sumTwoPow v m = 2 * (m - 1) + 2 ^ A := by omega
          have h2 : 2 ^ A + 2 ^ B = 2 + 2 ^ (A + B - 1) := by omega
          obtain ⟨j₀, hj₀, hall_prev⟩ := ih_iff.mp h1
          rcases hm_iff.mp h2 with hAeq1 | hBeq1
          · -- `A = 1`, i.e., `qShiftSum v m = m`, so ALL `v 0..v(m-1) = 1`! Pick `j₀ := m`!
            have hSm_eq : qShiftSum v m = m := by dsimp only [A] at hAeq1; omega
            have hall_m : ∀ i < m, v i = 1 := by
              have hgen : ∀ t ≤ m, qShiftSum v t = t → ∀ i < t, v i = 1 := by
                intro t; induction t with
                | zero => intro _ _ _ hi; omega
                | succ t iht =>
                  intro htm hSt i hi
                  rw [qShiftSum] at hSt
                  have hprev_ge := hS_ge t (fun r hr => hvm1 r (by omega))
                  have hvt := hvm1 t (by omega)
                  by_cases hit : i = t
                  · subst hit; omega
                  · exact iht (by omega) (by omega) i (by omega)
              exact hgen m le_rfl hSm_eq
            exact ⟨m, Nat.lt_succ_self m, fun i hi hne => hall_m i (by omega)⟩
          · -- `B = v m = 1`, keep `j₀ < m`!
            refine ⟨j₀, by omega, fun i hi hne => ?_⟩
            by_cases him : i = m
            · subst him; exact hBeq1
            · exact hall_prev i (by omega) hne
        · by_cases hjm : j₀ = m
          · subst hjm
            have hall_m : ∀ i < m, v i = 1 := fun i hi => hall i (by omega) (by omega)
            have hSm_eq : qShiftSum v m = m := by
              have hgen : ∀ t ≤ m, qShiftSum v t = t := by
                intro t; induction t with
                | zero => intro _; rfl
                | succ t iht => intro htm; rw [qShiftSum, iht (by omega), hall_m t (by omega)]
              exact hgen m le_rfl
            have hsum_m : sumTwoPow v m = 2 * m := by
              have hgen : ∀ t ≤ m, sumTwoPow v t = 2 * t := by
                intro t; induction t with
                | zero => intro _; rfl
                | succ t iht => intro htm; rw [sumTwoPow, iht (by omega), hall_m t (by omega)]; ring
              exact hgen m le_rfl
            have hSm1 : qShiftSum v (m + 1) = m + v m := by
              change qShiftSum v m + v m = m + v m; rw [hSm_eq]
            rw [hstp, hsum_m, hSm1]
            have : m + v m - (m + 1) + 1 = v m := by omega
            rw [this]
          · have hvm1_eq : v m = 1 := hall m (Nat.lt_succ_self m) (by omega)
            have hprev_eq : sumTwoPow v m = 2 * (m - 1) + 2 ^ A :=
              ih_iff.mpr ⟨j₀, by omega, fun i hi hne => hall i (by omega) hne⟩
            have hmerge_eq : 2 ^ A + 2 ^ B = 2 + 2 ^ (A + B - 1) := hm_iff.mpr (Or.inr hvm1_eq)
            rw [hstp, hprev_eq, ← hAB_eq]
            have hm2 : 2 * (m - 1) + 2 = 2 * m := by dsimp only [m]; simp only [Nat.add_sub_cancel]; ring
            linarith [hmerge_eq]
  -- 3. Pure-`ℕ` Cauchy–Schwarz `S ^ 2 ≤ k * sumSq v k` with `IFF` constant rigidity:
  have hcs : ∀ n,
      (qShiftSum v n) ^ 2 ≤ n * sumSq v n ∧
      (1 ≤ n → ((qShiftSum v n) ^ 2 = n * sumSq v n ↔ ∀ i < n, ∀ j < n, v i = v j)) := by
    intro n; induction n with
    | zero => exact ⟨by simp [qShiftSum, sumSq], fun h => by omega⟩
    | succ n ih =>
      cases n with
      | zero =>
        simp only [qShiftSum, sumSq, zero_add, one_mul]
        exact ⟨le_rfl, fun _ => ⟨fun _ i hi j hj => by
          have hi0 : i = 0 := by omega
          have hj0 : j = 0 := by omega
          rw [hi0, hj0], fun _ => trivial⟩⟩
      | succ m' =>
        set m := m' + 1
        obtain ⟨ih_le, ih_iff⟩ := ih
        set S0 := qShiftSum v m
        set Q0 := sumSq v m
        set a := v m
        have hid : (m : ℤ) * (((m : ℤ) + 1) * ((Q0 : ℤ) + (a : ℤ) ^ 2) - ((S0 : ℤ) + (a : ℤ)) ^ 2) =
            ((m : ℤ) + 1) * ((m : ℤ) * (Q0 : ℤ) - (S0 : ℤ) ^ 2) + ((m : ℤ) * (a : ℤ) - (S0 : ℤ)) ^ 2 := by
          ring
        have hih_z : (S0 : ℤ) ^ 2 ≤ (m : ℤ) * (Q0 : ℤ) := by exact_mod_cast ih_le
        have hnn : 0 ≤ (m : ℤ) * (((m : ℤ) + 1) * ((Q0 : ℤ) + (a : ℤ) ^ 2) - ((S0 : ℤ) + (a : ℤ)) ^ 2) := by
          rw [hid]; nlinarith [sq_nonneg ((m : ℤ) * (a : ℤ) - (S0 : ℤ))]
        have hmz : (0 : ℤ) < (m : ℤ) := by omega
        have hdiff_nn : 0 ≤ ((m : ℤ) + 1) * ((Q0 : ℤ) + (a : ℤ) ^ 2) - ((S0 : ℤ) + (a : ℤ)) ^ 2 := by nlinarith
        have hstep_le : (S0 + a) ^ 2 ≤ (m + 1) * (Q0 + a ^ 2) := by
          have : (((S0 + a) ^ 2 : ℕ) : ℤ) ≤ (((m + 1) * (Q0 + a ^ 2) : ℕ) : ℤ) := by push_cast; linarith
          exact_mod_cast this
        change (S0 + a) ^ 2 ≤ (m + 1) * (Q0 + a ^ 2) ∧
          (1 ≤ m + 1 → ((S0 + a) ^ 2 = (m + 1) * (Q0 + a ^ 2) ↔ ∀ i < m + 1, ∀ j < m + 1, v i = v j))
        refine ⟨hstep_le, fun _ => ⟨fun heq => ?_, fun hall => ?_⟩⟩
        · have heq_z : ((m : ℤ) + 1) * ((Q0 : ℤ) + (a : ℤ) ^ 2) - ((S0 : ℤ) + (a : ℤ)) ^ 2 = 0 := by
            have : (((S0 + a) ^ 2 : ℕ) : ℤ) = (((m + 1) * (Q0 + a ^ 2) : ℕ) : ℤ) := by exact_mod_cast heq
            push_cast at this; linarith
          rw [heq_z, mul_zero] at hid
          have hsq0 : ((m : ℤ) * (a : ℤ) - (S0 : ℤ)) ^ 2 = 0 := by nlinarith [sq_nonneg ((m : ℤ) * (a : ℤ) - (S0 : ℤ))]
          have hma_eq : (m : ℤ) * (a : ℤ) = (S0 : ℤ) := by nlinarith
          have hih_eq_z : (m : ℤ) * (Q0 : ℤ) = (S0 : ℤ) ^ 2 := by nlinarith
          have hih_eq : S0 ^ 2 = m * Q0 := by exact_mod_cast hih_eq_z.symm
          have hprev_const := (ih_iff (Nat.succ_pos m')).mp hih_eq
          have hS0_eq : S0 = m * v 0 := by
            have hgen : ∀ t ≤ m, qShiftSum v t = t * v 0 := by
              intro t; induction t with
              | zero => intro _; simp [qShiftSum]
              | succ t iht =>
                intro htm; rw [qShiftSum, iht (by omega), hprev_const t (by omega) 0 (Nat.succ_pos m'), Nat.succ_mul]
            exact hgen m le_rfl
          have hva0 : v m = v 0 := by
            have h1 : m * a = m * v 0 := by
              have : ((m * a : ℕ) : ℤ) = ((m * v 0 : ℕ) : ℤ) := by push_cast [← hS0_eq]; exact hma_eq
              exact_mod_cast this
            exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m') h1
          intro i hi j hj
          have hi0 : v i = v 0 := by
            by_cases him : i = m
            · subst him; exact hva0
            · exact hprev_const i (by omega) 0 (Nat.succ_pos m')
          have hj0 : v j = v 0 := by
            by_cases hjm : j = m
            · subst hjm; exact hva0
            · exact hprev_const j (by omega) 0 (Nat.succ_pos m')
          exact hi0.trans hj0.symm
        · have hS0_eq : S0 = m * v 0 := by
            have hgen : ∀ t ≤ m, qShiftSum v t = t * v 0 := by
              intro t; induction t with
              | zero => intro _; simp [qShiftSum]
              | succ t iht =>
                intro htm; rw [qShiftSum, iht (by omega), hall t (by omega) 0 (by omega), Nat.succ_mul]
            exact hgen m le_rfl
          have hQ0_eq : Q0 = m * (v 0) ^ 2 := by
            have hgen : ∀ t ≤ m, sumSq v t = t * (v 0) ^ 2 := by
              intro t; induction t with
              | zero => intro _; simp [sumSq]
              | succ t iht =>
                intro htm; rw [sumSq, iht (by omega), hall t (by omega) 0 (by omega), Nat.succ_mul]
            exact hgen m le_rfl
          have ha_eq : a = v 0 := hall m (Nat.lt_succ_self m) 0 (by omega)
          rw [hS0_eq, hQ0_eq, ha_eq]; ring
  -- 4. Sharp `L^2` ceiling & `IFF` Steiner rigidity:
  have hmerge_sq : ∀ a b, 1 ≤ a → 1 ≤ b →
      a ^ 2 + b ^ 2 ≤ 1 + (a + b - 1) ^ 2 ∧
      (a ^ 2 + b ^ 2 = 1 + (a + b - 1) ^ 2 ↔ a = 1 ∨ b = 1) := by
    intro a b ha hb
    have hprod : 2 * ((a - 1) * (b - 1)) + (a ^ 2 + b ^ 2) = 1 + (a + b - 1) ^ 2 := by
      have hz : ((2 * ((a - 1) * (b - 1)) + (a ^ 2 + b ^ 2) : ℕ) : ℤ) = ((1 + (a + b - 1) ^ 2 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub ha, Nat.cast_sub hb, Nat.cast_sub (by omega : 1 ≤ a + b)]; ring
      exact_mod_cast hz
    refine ⟨by omega, ⟨fun heq => ?_, fun hor => ?_⟩⟩
    · have h0 : (a - 1) * (b - 1) = 0 := by omega
      rcases Nat.mul_eq_zero.mp h0 with ha0 | hb0
      · left; omega
      · right; omega
    · rcases hor with ha1 | hb1
      · subst ha1; rw [show 1 + b - 1 = b by omega]; ring
      · subst hb1; rw [show a + 1 - 1 = a by omega]; ring
  have hsq_ub : ∀ n, 1 ≤ n → (∀ i < n, 1 ≤ v i) →
      sumSq v n ≤ (n - 1) + (qShiftSum v n - n + 1) ^ 2 ∧
      (sumSq v n = (n - 1) + (qShiftSum v n - n + 1) ^ 2 ↔
        ∃ j₀ < n, ∀ i < n, i ≠ j₀ → v i = 1) := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      cases n with
      | zero =>
        intro _ hv1
        simp only [sumSq, qShiftSum, Nat.sub_self, zero_add]
        have hv0 := hv1 0 (by decide)
        have : v 0 - 1 + 1 = v 0 := by omega
        rw [this]
        exact ⟨le_rfl, ⟨fun _ => ⟨0, by decide, fun i hi hne => by omega⟩, fun _ => rfl⟩⟩
      | succ m' =>
        set m := m' + 1
        intro _ hvm1
        obtain ⟨ih_le, ih_iff⟩ := ih (Nat.succ_pos m') (fun i hi => hvm1 i (by omega))
        have hSm : m ≤ qShiftSum v m := hS_ge m (fun i hi => hvm1 i (by omega))
        set A := qShiftSum v m - m + 1
        set B := v m
        have hA1 : 1 ≤ A := by dsimp only [A]; omega
        have hB1 : 1 ≤ B := hvm1 m (Nat.lt_succ_self m)
        obtain ⟨hm_le, hm_iff⟩ := hmerge_sq A B hA1 hB1
        have hAB_eq : A + B - 1 = qShiftSum v (m + 1) - (m + 1) + 1 := by
          have hSm1 : qShiftSum v (m + 1) = qShiftSum v m + v m := rfl
          dsimp only [A, B]; omega
        have hstp : sumSq v (m + 1) = sumSq v m + B ^ 2 := rfl
        have hstep_le : sumSq v (m + 1) ≤ m + (qShiftSum v (m + 1) - (m + 1) + 1) ^ 2 := by
          rw [hstp, ← hAB_eq]
          have hm1 : (m - 1) + 1 = m := by dsimp only [m]; simp only [Nat.add_sub_cancel]
          linarith [ih_le, hm_le]
        change sumSq v (m + 1) ≤ m + (qShiftSum v (m + 1) - (m + 1) + 1) ^ 2 ∧
          (sumSq v (m + 1) = m + (qShiftSum v (m + 1) - (m + 1) + 1) ^ 2 ↔
            ∃ j₀ < m + 1, ∀ i < m + 1, i ≠ j₀ → v i = 1)
        refine ⟨hstep_le, ⟨fun heq => ?_, fun ⟨j₀, hj₀, hall⟩ => ?_⟩⟩
        · have heq' : sumSq v m + B ^ 2 = m + (A + B - 1) ^ 2 := by
            rw [← hstp, hAB_eq]; exact heq
          have h1 : sumSq v m = (m - 1) + A ^ 2 := by omega
          have h2 : A ^ 2 + B ^ 2 = 1 + (A + B - 1) ^ 2 := by omega
          obtain ⟨j₀, hj₀, hall_prev⟩ := ih_iff.mp h1
          rcases hm_iff.mp h2 with hAeq1 | hBeq1
          · have hSm_eq : qShiftSum v m = m := by dsimp only [A] at hAeq1; omega
            have hall_m : ∀ i < m, v i = 1 := by
              have hgen : ∀ t ≤ m, qShiftSum v t = t → ∀ i < t, v i = 1 := by
                intro t; induction t with
                | zero => intro _ _ _ hi; omega
                | succ t iht =>
                  intro htm hSt i hi; rw [qShiftSum] at hSt
                  have hprev_ge := hS_ge t (fun r hr => hvm1 r (by omega))
                  have hvt := hvm1 t (by omega)
                  by_cases hit : i = t
                  · subst hit; omega
                  · exact iht (by omega) (by omega) i (by omega)
              exact hgen m le_rfl hSm_eq
            exact ⟨m, Nat.lt_succ_self m, fun i hi hne => hall_m i (by omega)⟩
          · refine ⟨j₀, by omega, fun i hi hne => ?_⟩
            by_cases him : i = m
            · subst him; exact hBeq1
            · exact hall_prev i (by omega) hne
        · by_cases hjm : j₀ = m
          · subst hjm
            have hall_m : ∀ i < m, v i = 1 := fun i hi => hall i (by omega) (by omega)
            have hSm_eq : qShiftSum v m = m := by
              have hgen : ∀ t ≤ m, qShiftSum v t = t := by
                intro t; induction t with
                | zero => intro _; rfl
                | succ t iht => intro htm; rw [qShiftSum, iht (by omega), hall_m t (by omega)]
              exact hgen m le_rfl
            have hsq_m : sumSq v m = m := by
              have hgen : ∀ t ≤ m, sumSq v t = t := by
                intro t; induction t with
                | zero => intro _; rfl
                | succ t iht => intro htm; rw [sumSq, iht (by omega), hall_m t (by omega)]; ring
              exact hgen m le_rfl
            have hSm1 : qShiftSum v (m + 1) = m + v m := by
              change qShiftSum v m + v m = m + v m; rw [hSm_eq]
            rw [hstp, hsq_m, hSm1]
            have : m + v m - (m + 1) + 1 = v m := by omega
            rw [this]
          · have hvm1_eq : v m = 1 := hall m (Nat.lt_succ_self m) (by omega)
            have hprev_eq : sumSq v m = (m - 1) + A ^ 2 :=
              ih_iff.mpr ⟨j₀, by omega, fun i hi hne => hall i (by omega) hne⟩
            have hmerge_eq : A ^ 2 + B ^ 2 = 1 + (A + B - 1) ^ 2 := hm_iff.mpr (Or.inr hvm1_eq)
            rw [hstp, hprev_eq, ← hAB_eq]
            have hm1 : (m - 1) + 1 = m := by dsimp only [m]; simp only [Nat.add_sub_cancel]
            linarith [hmerge_eq]
  obtain ⟨he_le, he_iff⟩ := hexp_ub k hk hv
  obtain ⟨hcs_le, hcs_iff⟩ := hcs k
  obtain ⟨hsq_le, hsq_iff⟩ := hsq_ub k hk hv
  exact ⟨hamgm k, he_le, he_iff, hcs_le, hcs_iff hk, hsq_le, hsq_iff⟩

/-- **PRIMITIVE CYCLE STRICT `L^2` VARIANCE & TWO-SIDED SHIFT-WEIGHT COUPLING (`∀ q, c, k ≥ 2`)**:
On EVERY primitive `k`-step (`2 ≤ k`) `q x + c` cycle (`x k = x 0`, `∀ j < k, m ≤ x j ≤ M`):
1. **Strict Shift-Variance**: **`(qShiftSum v k) ^ 2 < k * sumSq v k`** (`v` cannot be constant!),
2. **Exact Shift-Weight / Node-Sum Sandwich**:
   **`m * sumTwoPow v k ≤ q * sumVal x k + k * c ∧ q * sumVal x k + k * c ≤ M * sumTwoPow v k`**! -/
theorem primitive_cycle_strict_shift_variance_and_node_sum_coupling {q c k m M : ℕ} {x v : ℕ → ℕ}
    (hc : 1 ≤ c) (hk2 : 2 ≤ k) (hchain : AffPlusChain q c x v k) (hcyc : x k = x 0)
    (hprim : ∀ i < k, ∀ j < k, x i = x j → i = j)
    (hm : ∀ j < k, m ≤ x j) (hM : ∀ j < k, x j ≤ M) :
    (qShiftSum v k) ^ 2 < k * sumSq v k ∧
    m * sumTwoPow v k ≤ q * sumVal x k + k * c ∧
    q * sumVal x k + k * c ≤ M * sumTwoPow v k := by
  have hnc := (universal_cycle_primitive_period_iff_aperiodic_shifts hc (by omega) hcyc (Or.inl hchain)).2.2 hk2 hprim
  have hsand := universal_shift_exponential_and_variance_sandwiches (by omega : 1 ≤ k) (fun i hi => (hchain.2 i hi).1)
  have hstrict_var : (qShiftSum v k) ^ 2 < k * sumSq v k := by
    have hle := hsand.2.2.2.1
    by_contra hnot
    have heq : (qShiftSum v k) ^ 2 = k * sumSq v k := by omega
    have hall := hsand.2.2.2.2.1.mp heq
    obtain ⟨i, hi, j, hj, hne⟩ := hnc
    exact hne (hall i hi j hj)
  have hsum2 : sumVal (fun j => 2 ^ v j) k = sumTwoPow v k := by
    have hgen : ∀ n, sumVal (fun j => 2 ^ v j) n = sumTwoPow v n := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn => rw [sumVal, sumTwoPow, ihn]
    exact hgen k
  have hstep_sum : sumVal (fun j => 2 ^ v j * x (j + 1)) k = q * sumVal x k + k * c := by
    rw [sumVal_congr k (fun j hj => (hchain.2 j hj).2), sumVal_add, sumVal_mul_left, sumVal_const]
  have hm_next : ∀ j < k, m ≤ x (j + 1) := by
    intro j hj
    by_cases hlast : j + 1 < k
    · exact hm (j + 1) hlast
    · have : j + 1 = k := by omega
      rw [this, hcyc]; exact hm 0 (by omega)
  have hM_next : ∀ j < k, x (j + 1) ≤ M := by
    intro j hj
    by_cases hlast : j + 1 < k
    · exact hM (j + 1) hlast
    · have : j + 1 = k := by omega
      rw [this, hcyc]; exact hM 0 (by omega)
  have hlo : m * sumTwoPow v k ≤ q * sumVal x k + k * c := by
    rw [← hstep_sum, ← hsum2, ← sumVal_mul_left]
    exact sumVal_le_sumVal k (fun j hj => by
      rw [mul_comm m]; exact Nat.mul_le_mul_left (2 ^ v j) (hm_next j hj))
  have hhi : q * sumVal x k + k * c ≤ M * sumTwoPow v k := by
    rw [← hstep_sum, ← hsum2, ← sumVal_mul_left]
    exact sumVal_le_sumVal k (fun j hj => by
      rw [mul_comm M]; exact Nat.mul_le_mul_left (2 ^ v j) (hM_next j hj))
  exact ⟨hstrict_var, hlo, hhi⟩

end ShiftExponentialAndVarianceSandwiches

/-! ## §3. Universal Simultaneous `(2, q)`-Adic & `(2, 3)`-Adic Pairwise Node Self-Repulsion -/

section SimultaneousPairwiseSelfRepulsion

/-- Compact local lower & peel upper bounds on `cycNumW q v k` to derive the sharp cycle-spread bound. -/
private theorem cycNumW_extremal_bounds {q : ℕ} (hq3 : 3 ≤ q) {v : ℕ → ℕ} :
    ∀ k, 1 ≤ k → (∀ i < k, 1 ≤ v i) →
      q ^ k - 2 ^ k ≤ (q - 2) * cycNumW q v k ∧
      (q - 2) * 2 ^ (k - 1) * cycNumW q v k ≤
        (q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ qShiftSum v k * (q ^ (k - 1) - 2 ^ (k - 1)) := by
  have hVge : ∀ (u : ℕ → ℕ) n, (∀ i < n, 1 ≤ u i) → n ≤ qShiftSum u n := by
    intro u n; induction n with
    | zero => intro _; exact le_rfl
    | succ n ihn => intro h; rw [qShiftSum]; have := ihn (fun i hi => h i (by omega)); have := h n (Nat.lt_succ_self n); omega
  have hlb : ∀ (u : ℕ → ℕ) n, 1 ≤ n → (∀ i < n, 1 ≤ u i) → q ^ n - 2 ^ n ≤ (q - 2) * cycNumW q u n := by
    intro u n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      cases n with
      | zero => intro _ _; simp [cycNumW, qShiftSum]
      | succ m' =>
        set m := m' + 1
        intro _ hu
        have ih1 := ih (Nat.succ_pos m') (fun i hi => hu i (by omega))
        have h2pow : 2 ^ m ≤ 2 ^ qShiftSum u m := Nat.pow_le_pow_right (by decide) (hVge u m (fun i hi => hu i (by omega)))
        have h2q : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
        have h2q1 : 2 ^ (m + 1) ≤ q ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
        have halg : q * (q ^ m - 2 ^ m) + (q - 2) * 2 ^ m = q ^ (m + 1) - 2 ^ (m + 1) := by
          have hpowq : q ^ (m + 1) = q * q ^ m := pow_succ' q m
          have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
          have h1 : q * (q ^ m - 2 ^ m) + q * 2 ^ m = q ^ (m + 1) := by
            rw [Nat.mul_sub_left_distrib, hpowq]; have := Nat.mul_le_mul_left q h2q; omega
          have h2 : (q - 2) * 2 ^ m + 2 ^ (m + 1) = q * 2 ^ m := by
            rw [Nat.sub_mul, hpow2]; have : 2 * 2 ^ m ≤ q * 2 ^ m := Nat.mul_le_mul_right _ (by omega); omega
          omega
        change q ^ (m + 1) - 2 ^ (m + 1) ≤ (q - 2) * cycNumW q u (m + 1)
        rw [cycNumW, ← halg]
        have hstep : (q - 2) * (q * cycNumW q u m + 2 ^ qShiftSum u m) =
            q * ((q - 2) * cycNumW q u m) + (q - 2) * 2 ^ qShiftSum u m := by ring
        rw [hstep]
        exact Nat.add_le_add (Nat.mul_le_mul_left q ih1) (Nat.mul_le_mul_left (q - 2) h2pow)
  have hfull : ∀ (u : ℕ → ℕ) n, (∀ i < n, 1 ≤ u i) →
      (q - 2) * 2 ^ n * cycNumW q u n ≤ 2 ^ qShiftSum u n * (q ^ n - 2 ^ n) := by
    intro u n; induction n with
    | zero => intro _; simp [cycNumW, qShiftSum]
    | succ n ih =>
      intro hu
      have ih1 := ih (fun i hi => hu i (by omega))
      have h2un : 2 ≤ 2 ^ u n := by have : 2 ^ 1 ≤ 2 ^ u n := Nat.pow_le_pow_right (by decide) (hu n (Nat.lt_succ_self n)); simpa using this
      have h2q : 2 ^ n ≤ q ^ n := Nat.pow_le_pow_left (by omega) n
      have h2q1 : 2 ^ (n + 1) ≤ q ^ (n + 1) := Nat.pow_le_pow_left (by omega) (n + 1)
      have halg : 2 * q * (q ^ n - 2 ^ n) + (q - 2) * 2 ^ (n + 1) = 2 * (q ^ (n + 1) - 2 ^ (n + 1)) := by
        have h1 : q * (q ^ n - 2 ^ n) + q * 2 ^ n = q ^ (n + 1) := by
          rw [Nat.mul_sub_left_distrib, pow_succ']; have := Nat.mul_le_mul_left q h2q; omega
        have h2 : (q - 2) * 2 ^ (n + 1) + 2 * 2 ^ (n + 1) = q * 2 ^ (n + 1) := by
          rw [Nat.sub_mul]; have : 2 * 2 ^ (n + 1) ≤ q * 2 ^ (n + 1) := Nat.mul_le_mul_right _ (by omega); omega
        have h3 : q * 2 ^ (n + 1) = 2 * (q * 2 ^ n) := by rw [pow_succ']; ring
        have h4 : 2 * q * (q ^ n - 2 ^ n) = 2 * (q * (q ^ n - 2 ^ n)) := by ring
        omega
      calc (q - 2) * 2 ^ (n + 1) * cycNumW q u (n + 1)
          = 2 * q * ((q - 2) * 2 ^ n * cycNumW q u n) + (q - 2) * 2 ^ (n + 1) * 2 ^ qShiftSum u n := by
            rw [cycNumW, pow_succ']; ring
        _ ≤ 2 * q * (2 ^ qShiftSum u n * (q ^ n - 2 ^ n)) + (q - 2) * 2 ^ (n + 1) * 2 ^ qShiftSum u n :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ ih1) _
        _ = 2 ^ qShiftSum u n * (2 * q * (q ^ n - 2 ^ n) + (q - 2) * 2 ^ (n + 1)) := by ring
        _ = 2 ^ qShiftSum u n * 2 * (q ^ (n + 1) - 2 ^ (n + 1)) := by rw [halg]; ring
        _ ≤ 2 ^ qShiftSum u (n + 1) * (q ^ (n + 1) - 2 ^ (n + 1)) := by
            rw [qShiftSum, pow_add 2 (qShiftSum u n) (u n)]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2un)
  intro k hk hv
  refine ⟨hlb v k hk hv, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpeel : cycNumW q v (m + 1) = q ^ m + 2 ^ v 0 * cycNumW q (fun i => v (i + 1)) m := by
    have h1 := cycNumW_split q v 1 m
    rw [show 1 + m = m + 1 by omega, cycNumW_congr m (fun i _ => by rw [add_comm 1 i])] at h1
    simpa [cycNumW, qShiftSum] using h1
  have hS : qShiftSum v (m + 1) = v 0 + qShiftSum (fun i => v (i + 1)) m := by
    have h1 := qShiftSum_splitW v 1 m
    rw [show 1 + m = m + 1 by omega, qShiftSum_congrW m (fun i _ => by rw [add_comm 1 i])] at h1
    simpa [qShiftSum] using h1
  have hsub := hfull (fun i => v (i + 1)) m (fun i hi => hv (i + 1) (by omega))
  calc (q - 2) * 2 ^ m * cycNumW q v (m + 1)
      = (q - 2) * 2 ^ m * q ^ m + 2 ^ v 0 * ((q - 2) * 2 ^ m * cycNumW q (fun i => v (i + 1)) m) := by
        rw [hpeel]; ring
    _ ≤ (q - 2) * 2 ^ m * q ^ m + 2 ^ v 0 * (2 ^ qShiftSum (fun i => v (i + 1)) m * (q ^ m - 2 ^ m)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub) _
    _ = (q - 2) * 2 ^ m * q ^ m + 2 ^ qShiftSum v (m + 1) * (q ^ m - 2 ^ m) := by
        rw [hS, pow_add]; ring

/-- Compact helper: rotated fundamental cycle equation `D * x j = c * cycNumW q (fun i => v ((j + i) % k)) k`. -/
private theorem rot_cycle_eq_w41 {q c k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hcyc : x k = x 0) (j : ℕ) (hj : j < k) :
    let vr : ℕ → ℕ := fun i => v ((j + i) % k)
    qShiftSum vr k = qShiftSum v k ∧
    (AffPlusChain q c x v k → 2 ^ qShiftSum v k * x j = q ^ k * x j + c * cycNumW q vr k) ∧
    (AffMinusChain q c x v k → 2 ^ qShiftSum v k * x j + c * cycNumW q vr k = q ^ k * x j) := by
  set vr : ℕ → ℕ := fun i => v ((j + i) % k)
  set X : ℕ → ℕ := fun n => x (n % k)
  have hX_next : ∀ n, x (n % k + 1) = X (n + 1) := by
    intro n; dsimp only [X]
    have hlt : n % k < k := Nat.mod_lt _ (by omega)
    have hmod : (n + 1) % k = (n % k + 1) % k := by
      rw [Nat.add_mod n 1 k, ← Nat.mod_mod n k, ← Nat.add_mod, Nat.mod_mod]
    by_cases hlast : n % k + 1 < k
    · rw [hmod, Nat.mod_eq_of_lt hlast]
    · have heq : n % k + 1 = k := by omega
      rw [hmod, heq, Nat.mod_self, hcyc]
  have hSrot : qShiftSum vr k = qShiftSum v k := by
    have h1 : qShiftSum vr k = qShiftSum vr (k - j) + qShiftSum (fun i => vr (k - j + i)) j := by
      rw [← qShiftSum_splitW vr (k - j) j, show k - j + j = k by omega]
    have h2 : qShiftSum v k = qShiftSum v j + qShiftSum (fun i => v (j + i)) (k - j) := by
      rw [← qShiftSum_splitW v j (k - j), show j + (k - j) = k by omega]
    have hp1 : qShiftSum vr (k - j) = qShiftSum (fun i => v (j + i)) (k - j) :=
      qShiftSum_congrW (k - j) (fun i hi => by dsimp only [vr]; rw [Nat.mod_eq_of_lt (by omega)])
    have hp2 : qShiftSum (fun i => vr (k - j + i)) j = qShiftSum v j :=
      qShiftSum_congrW j (fun i hi => by
        dsimp only [vr]; rw [show j + (k - j + i) = k + i by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
    omega
  have hfwd : ∀ n,
      (AffPlusChain q c x v k → 2 ^ qShiftSum vr n * X (j + n) = q ^ n * X j + c * cycNumW q vr n) ∧
      (AffMinusChain q c x v k → 2 ^ qShiftSum vr n * X (j + n) + c * cycNumW q vr n = q ^ n * X j) := by
    intro n; induction n with
    | zero => exact ⟨fun _ => by simp [qShiftSum, cycNumW], fun _ => by simp [qShiftSum, cycNumW]⟩
    | succ n ih =>
      refine ⟨fun hp => ?_, fun hm => ?_⟩
      · have hprev := ih.1 hp
        have hst := (hp.2 ((j + n) % k) (Nat.mod_lt _ (by omega))).2
        rw [hX_next (j + n)] at hst
        rw [show j + (n + 1) = (j + n) + 1 by omega]
        simp only [qShiftSum, cycNumW, pow_add, pow_succ']
        calc 2 ^ qShiftSum vr n * 2 ^ vr n * X (j + n + 1)
            = 2 ^ qShiftSum vr n * (2 ^ v ((j + n) % k) * X (j + n + 1)) := by dsimp only [vr]; ring
          _ = 2 ^ qShiftSum vr n * (q * X (j + n) + c) := by dsimp only [X]; rw [hst]
          _ = q * (2 ^ qShiftSum vr n * X (j + n)) + c * 2 ^ qShiftSum vr n := by ring
          _ = q * (q ^ n * X j + c * cycNumW q vr n) + c * 2 ^ qShiftSum vr n := by rw [hprev]
          _ = q * q ^ n * X j + c * (q * cycNumW q vr n + 2 ^ qShiftSum vr n) := by ring
      · have hprev := ih.2 hm
        have hlt := (hm.2 ((j + n) % k) (Nat.mod_lt _ (by omega))).2.1
        have hst := (hm.2 ((j + n) % k) (Nat.mod_lt _ (by omega))).2.2
        rw [hX_next (j + n)] at hst
        have hadd : 2 ^ v ((j + n) % k) * X (j + n + 1) + c = q * X (j + n) := by dsimp only [X] at hst ⊢; omega
        rw [show j + (n + 1) = (j + n) + 1 by omega]
        simp only [qShiftSum, cycNumW, pow_add, pow_succ']
        calc 2 ^ qShiftSum vr n * 2 ^ vr n * X (j + n + 1) + c * (q * cycNumW q vr n + 2 ^ qShiftSum vr n)
            = 2 ^ qShiftSum vr n * (2 ^ v ((j + n) % k) * X (j + n + 1) + c) + q * (c * cycNumW q vr n) := by
              dsimp only [vr]; ring
          _ = 2 ^ qShiftSum vr n * (q * X (j + n)) + q * (c * cycNumW q vr n) := by rw [hadd]
          _ = q * (2 ^ qShiftSum vr n * X (j + n) + c * cycNumW q vr n) := by ring
          _ = q * (q ^ n * X j) := by rw [hprev]
          _ = q * q ^ n * X j := by ring
  refine ⟨hSrot, fun hp => ?_, fun hm => ?_⟩
  · have h := (hfwd k).1 hp
    dsimp only [X] at h
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj, hSrot] at h; exact h
  · have h := (hfwd k).2 hm
    dsimp only [X] at h
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj, hSrot] at h; exact h

/-- **UNIVERSAL SIMULTANEOUS `(2, q)`-ADIC PAIRWISE NODE SELF-REPULSION (`∀ q ≥ 3` Odd, `∀ c ≥ 1`, `∀ k ≥ 1`, BOTH `q x ± c`)**:
For ANY two distinct nodes `x i ≠ x j` (`i, j < k`) of ANY `k`-step positive `q x + c` (`D := 2^S - q^k`)
or `q x - c` (`D := q^k - 2^S`) cycle, and ANY `a, b : ℕ` with `2 ^ a ∣ ((x i : ℤ) - (x j : ℤ)).natAbs`
and `q ^ b ∣ ((x i : ℤ) - (x j : ℤ)).natAbs`:
1. **`(q - 2) * 2 ^ (k - 1) * D * ((x i : ℤ) - (x j : ℤ)).natAbs ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1))`**,
2. **`(q - 2) * 2 ^ (k - 1 + a) * q ^ b * D ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1))`**! -/
theorem universal_simultaneous_two_q_adic_pairwise_self_repulsion {q c k : ℕ} {x v : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hqodd : q % 2 = 1) (hk : 1 ≤ k) (hcyc : x k = x 0)
    (hchain : AffPlusChain q c x v k ∨ AffMinusChain q c x v k)
    {i j a b : ℕ} (hi : i < k) (hj : j < k) (hne : x i ≠ x j)
    (hd2 : 2 ^ a ∣ ((x i : ℤ) - (x j : ℤ)).natAbs)
    (hdq : q ^ b ∣ ((x i : ℤ) - (x j : ℤ)).natAbs) :
    let S := qShiftSum v k
    let D := ((2 ^ S : ℤ) - (q ^ k : ℤ)).natAbs
    (q - 2) * 2 ^ (k - 1) * D * ((x i : ℤ) - (x j : ℤ)).natAbs ≤
      c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) ∧
    (q - 2) * 2 ^ (k - 1 + a) * q ^ b * D ≤
      c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) := by
  set S := qShiftSum v k
  set D := ((2 ^ S : ℤ) - (q ^ k : ℤ)).natAbs
  have hv1 : ∀ r < k, 1 ≤ v r := by
    intro r hr; rcases hchain with hp | hm
    · exact (hp.2 r hr).1
    · exact (hm.2 r hr).1
  have hSk : k ≤ S := by
    have hgen : ∀ n ≤ k, n ≤ qShiftSum v n := by
      intro n; induction n with
      | zero => intro _; exact le_rfl
      | succ n ihn => intro hnk; rw [qShiftSum]; have := ihn (by omega); have := hv1 n (by omega); omega
    exact hgen k le_rfl
  have hbound : ∀ r < k,
      c * (q ^ k - 2 ^ k) ≤ (q - 2) * D * x r ∧
      (q - 2) * 2 ^ (k - 1) * D * x r ≤
        c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) := by
    intro r hr
    obtain ⟨hSrot, hplus, hminus⟩ := rot_cycle_eq_w41 hk hcyc r hr
    have hvr1 : ∀ t < k, 1 ≤ v ((r + t) % k) := fun t _ => hv1 ((r + t) % k) (Nat.mod_lt _ (by omega))
    obtain ⟨hlb, hub⟩ := cycNumW_extremal_bounds hq3 k hk hvr1
    rw [hSrot] at hub
    have hDx : D * x r = c * cycNumW q (fun t => v ((r + t) % k)) k := by
      rcases hchain with hp | hm
      · have heq := hplus hp
        change 2 ^ S * x r = q ^ k * x r + c * cycNumW q (fun t => v ((r + t) % k)) k at heq
        have hge : q ^ k ≤ 2 ^ S := by
          have hxr : 0 < x r := (hp.1 r (by omega)).1
          exact Nat.le_of_mul_le_mul_right (by omega : q ^ k * x r ≤ 2 ^ S * x r) hxr
        have hD : D = 2 ^ S - q ^ k := by
          dsimp only [D]
          have : (2 ^ S : ℤ) - (q ^ k : ℤ) = ((2 ^ S - q ^ k : ℕ) : ℤ) := by rw [Nat.cast_sub hge]; push_cast; rfl
          rw [this, Int.natAbs_natCast]
        rw [hD, Nat.sub_mul]; omega
      · have heq := hminus hm
        change 2 ^ S * x r + c * cycNumW q (fun t => v ((r + t) % k)) k = q ^ k * x r at heq
        have hge : 2 ^ S ≤ q ^ k := by
          have hxr : 0 < x r := (hm.1 r (by omega)).1
          exact Nat.le_of_mul_le_mul_right (by omega : 2 ^ S * x r ≤ q ^ k * x r) hxr
        have hD : D = q ^ k - 2 ^ S := by
          dsimp only [D]
          have : (2 ^ S : ℤ) - (q ^ k : ℤ) = -(((q ^ k - 2 ^ S : ℕ) : ℤ)) := by rw [Nat.cast_sub hge]; push_cast; ring
          rw [this, Int.natAbs_neg, Int.natAbs_natCast]
        rw [hD, Nat.sub_mul]; omega
    refine ⟨?_, ?_⟩
    · calc c * (q ^ k - 2 ^ k) ≤ c * ((q - 2) * cycNumW q (fun t => v ((r + t) % k)) k) := Nat.mul_le_mul_left c hlb
        _ = (q - 2) * (c * cycNumW q (fun t => v ((r + t) % k)) k) := by ring
        _ = (q - 2) * D * x r := by rw [← hDx]; ring
    · calc (q - 2) * 2 ^ (k - 1) * D * x r = (q - 2) * 2 ^ (k - 1) * (D * x r) := by ring
        _ = c * ((q - 2) * 2 ^ (k - 1) * cycNumW q (fun t => v ((r + t) % k)) k) := by rw [hDx]; ring
        _ ≤ c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) :=
            Nat.mul_le_mul_left c hub
  have hfac : 2 ^ (k - 1) * (q ^ k - 2 ^ k) + (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) =
      (q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]
    have h2q : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
    have h2q1 : 2 ^ (m + 1) ≤ q ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
    have h2S : 2 ^ (m + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hSk
    have hz : ((2 ^ m * (q ^ (m + 1) - 2 ^ (m + 1)) + (2 ^ S - 2 ^ (m + 1)) * (q ^ m - 2 ^ m) : ℕ) : ℤ) =
        (((q - 2) * 2 ^ m * q ^ m + 2 ^ S * (q ^ m - 2 ^ m) : ℕ) : ℤ) := by
      have hq2 : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      push_cast [Nat.cast_sub h2q1, Nat.cast_sub h2S, Nat.cast_sub h2q, hq2]
      rw [pow_succ (q : ℤ) m, pow_succ (2 : ℤ) m]; ring
    exact_mod_cast hz
  have hspread : ∀ r1 < k, ∀ r2 < k, x r2 ≤ x r1 →
      (q - 2) * 2 ^ (k - 1) * D * (x r1 - x r2) ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) := by
    intro r1 hr1 r2 hr2 hle
    have hlo : c * (2 ^ (k - 1) * (q ^ k - 2 ^ k)) ≤ (q - 2) * 2 ^ (k - 1) * D * x r2 := by
      calc c * (2 ^ (k - 1) * (q ^ k - 2 ^ k)) = 2 ^ (k - 1) * (c * (q ^ k - 2 ^ k)) := by ring
        _ ≤ 2 ^ (k - 1) * ((q - 2) * D * x r2) := Nat.mul_le_mul_left _ (hbound r2 hr2).1
        _ = (q - 2) * 2 ^ (k - 1) * D * x r2 := by ring
    have hhi := (hbound r1 hr1).2
    have hsub : (q - 2) * 2 ^ (k - 1) * D * (x r1 - x r2) + (q - 2) * 2 ^ (k - 1) * D * x r2 =
        (q - 2) * 2 ^ (k - 1) * D * x r1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    have hmul_fac : c * (2 ^ (k - 1) * (q ^ k - 2 ^ k)) + c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) =
        c * ((q - 2) * 2 ^ (k - 1) * q ^ (k - 1) + 2 ^ S * (q ^ (k - 1) - 2 ^ (k - 1))) := by
      rw [← hfac]; ring
    omega
  have habs_le : (q - 2) * 2 ^ (k - 1) * D * ((x i : ℤ) - (x j : ℤ)).natAbs ≤
      c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) := by
    by_cases hle : x j ≤ x i
    · have habs : ((x i : ℤ) - (x j : ℤ)).natAbs = x i - x j := by
        have : (x i : ℤ) - (x j : ℤ) = ((x i - x j : ℕ) : ℤ) := by rw [Nat.cast_sub hle]
        rw [this, Int.natAbs_natCast]
      rw [habs]; exact hspread i hi j hj hle
    · have habs : ((x i : ℤ) - (x j : ℤ)).natAbs = x j - x i := by
        have : (x i : ℤ) - (x j : ℤ) = -(((x j - x i : ℕ) : ℤ)) := by rw [Nat.cast_sub (by omega)]; ring
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      rw [habs]; exact hspread j hj i hi (by omega)
  have hcop2q : Nat.Coprime 2 q := by
    rw [Nat.Coprime]
    have hd2 : Nat.gcd 2 q ∣ 2 := Nat.gcd_dvd_left 2 q
    have hdq : Nat.gcd 2 q ∣ q := Nat.gcd_dvd_right 2 q
    have hle2 : Nat.gcd 2 q ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.gcd 2 q := Nat.gcd_pos_of_pos_left q (by decide)
    by_contra hne1
    have h2 : Nat.gcd 2 q = 2 := by omega
    rw [h2] at hdq; omega
  have hcop_pow : Nat.Coprime (2 ^ a) (q ^ b) :=
    (Nat.Coprime.pow_left a hcop2q).pow_right b
  have hdvd_prod : 2 ^ a * q ^ b ∣ ((x i : ℤ) - (x j : ℤ)).natAbs := hcop_pow.mul_dvd_of_dvd_of_dvd hd2 hdq
  have hpos_abs : 0 < ((x i : ℤ) - (x j : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
  have hprod_le : 2 ^ a * q ^ b ≤ ((x i : ℤ) - (x j : ℤ)).natAbs := Nat.le_of_dvd hpos_abs hdvd_prod
  refine ⟨habs_le, ?_⟩
  calc (q - 2) * 2 ^ (k - 1 + a) * q ^ b * D
      = (q - 2) * 2 ^ (k - 1) * D * (2 ^ a * q ^ b) := by rw [pow_add]; ring
    _ ≤ (q - 2) * 2 ^ (k - 1) * D * ((x i : ℤ) - (x j : ℤ)).natAbs := Nat.mul_le_mul_left _ hprod_le
    _ ≤ c * (2 ^ S - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) := habs_le

/-- **ZERO-CONSTANT SIMULTANEOUS `(2, 3)`-ADIC & `(2, q)`-ADIC PAIRWISE SELF-REPULSION (`3x + 1` & `q x - 1`)**:
1. On EVERY nontrivial `k`-step `3x + 1` cycle (`1 ≤ k`, `∀ r ≤ k, 2 ≤ x r`), for EVERY pair of distinct
   nodes `x i ≠ x j` (`i, j < k`) and ALL `a, b` with `2 ^ a ∣ |x i - x j|` and `3 ^ b ∣ |x i - x j|`:
   **`3 * (2 ^ S - 3 ^ k) * |x i - x j| < 2 * 5 ^ k`** AND **`3 ^ (b + 1) * 2 ^ a < 2 * 5 ^ k`**!
2. On EVERY `k`-step `q x - 1` cycle (`3 ≤ q` odd, `1 ≤ k`), for EVERY pair of distinct nodes `x i ≠ x j`
   and ALL `a, b` with `2 ^ a ∣ |x i - x j|` and `q ^ b ∣ |x i - x j|`:
   **`(q - 2) * 2 ^ (k - 1 + a) * q ^ b * (q ^ k - 2 ^ S) < q ^ (2 * k - 1)`**! -/
theorem collatz_and_qx_minus_one_zero_constant_simultaneous_pairwise_repulsion :
    (∀ {k : ℕ} {x v : ℕ → ℕ}, 1 ≤ k → PosQSyrChain 3 x v k → x k = x 0 → (∀ r ≤ k, 2 ≤ x r) →
      ∀ {i j a b : ℕ}, i < k → j < k → x i ≠ x j →
        2 ^ a ∣ ((x i : ℤ) - (x j : ℤ)).natAbs → 3 ^ b ∣ ((x i : ℤ) - (x j : ℤ)).natAbs →
        3 * (2 ^ qShiftSum v k - 3 ^ k) * ((x i : ℤ) - (x j : ℤ)).natAbs < 2 * 5 ^ k ∧
        3 ^ (b + 1) * 2 ^ a < 2 * 5 ^ k) ∧
    (∀ {q k : ℕ} {x v : ℕ → ℕ}, 3 ≤ q → q % 2 = 1 → 1 ≤ k → PosQSyrMinusChain q x v k → x k = x 0 →
      ∀ {i j a b : ℕ}, i < k → j < k → x i ≠ x j →
        2 ^ a ∣ ((x i : ℤ) - (x j : ℤ)).natAbs → q ^ b ∣ ((x i : ℤ) - (x j : ℤ)).natAbs →
        (q - 2) * 2 ^ (k - 1 + a) * q ^ b * (q ^ k - 2 ^ qShiftSum v k) < q ^ (2 * k - 1)) := by
  refine ⟨?_, ?_⟩
  · intro k x v hk hchain hcyc hge2 i j a b hi hj hne hd2 hd3
    have haff : AffPlusChain 3 1 x v k := hchain
    obtain ⟨habs_le, hsim_le⟩ := universal_simultaneous_two_q_adic_pairwise_self_repulsion
      (by decide) (by decide) hk hcyc (Or.inl haff) hi hj hne hd2 hd3
    -- First show `3 ^ k < 2 ^ S` and `2 ^ S * 3 ^ k ≤ 10 ^ k` (in fact strictly `<` since `∀ r, 3 ≤ x r`!):
    have hge3 : ∀ r < k, 3 ≤ x r := fun r hr => by have := hge2 r (by omega); have := (hchain.1 r (by omega)).2; omega
    have hS_lt_10 : 2 ^ qShiftSum v k * 3 ^ k ≤ 10 ^ k := by
      have hprod : ∀ n ≤ k, (∀ r < n, 3 ≤ x r) → 2 ^ qShiftSum v n * (3 ^ n * x n) ≤ 10 ^ n * x 0 := by
        intro n; induction n with
        | zero => intro _ _; simp [qShiftSum]
        | succ n ihn =>
          intro hnk h3
          have hprev := ihn (by omega) (fun r hr => h3 r (by omega))
          have hst := (hchain.2 n (by omega)).2
          have hx3 := h3 n (Nat.lt_succ_self n)
          have h10 : 3 * (3 * x n + 1) ≤ 10 * x n := by omega
          rw [qShiftSum, pow_add, pow_succ, pow_succ]
          calc 2 ^ qShiftSum v n * 2 ^ v n * (3 ^ n * 3 * x (n + 1))
              = 2 ^ qShiftSum v n * (3 ^ n * (3 * (2 ^ v n * x (n + 1)))) := by ring
            _ = 2 ^ qShiftSum v n * (3 ^ n * (3 * (3 * x n + 1))) := by rw [hst]
            _ ≤ 2 ^ qShiftSum v n * (3 ^ n * (10 * x n)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h10)
            _ = 10 * (2 ^ qShiftSum v n * (3 ^ n * x n)) := by ring
            _ ≤ 10 * (10 ^ n * x 0) := Nat.mul_le_mul_left 10 hprev
            _ = 10 ^ n * 10 * x 0 := by ring
      have hfin := hprod k le_rfl hge3
      rw [hcyc] at hfin
      exact Nat.le_of_mul_le_mul_right (by linarith : (2 ^ qShiftSum v k * 3 ^ k) * x 0 ≤ 10 ^ k * x 0) (hchain.1 0 (by omega)).1
    have h3lt2S : 3 ^ k < 2 ^ qShiftSum v k := by
      obtain ⟨_, hpl, _⟩ := rot_cycle_eq_w41 (q := 3) (c := 1) hk hcyc 0 (by omega)
      have heq := hpl haff
      have hNpos : 0 < cycNumW 3 (fun r => v ((0 + r) % k)) k := by
        cases k with
        | zero => omega
        | succ m =>
          rw [cycNumW]
          have := Nat.pow_pos (a := 2) (n := qShiftSum (fun r => v ((0 + r) % (m + 1))) m) (by decide)
          omega
      exact Nat.lt_of_mul_lt_mul_right (by omega : 3 ^ k * x 0 < 2 ^ qShiftSum v k * x 0)
    have hD_eq : ((2 ^ qShiftSum v k : ℤ) - ((3 : ℕ) : ℤ) ^ k).natAbs = 2 ^ qShiftSum v k - 3 ^ k := by
      have : (2 ^ qShiftSum v k : ℤ) - ((3 : ℕ) : ℤ) ^ k = ((2 ^ qShiftSum v k - 3 ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_sub (le_of_lt h3lt2S)]; push_cast; rfl
      rw [this, Int.natAbs_natCast]
    rw [hD_eq] at habs_le hsim_le
    have h3pow : 3 * 3 ^ (k - 1) = 3 ^ k := by conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h2pow : 2 * 2 ^ (k - 1) = 2 ^ k := by conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hrhs_lt : 3 * (1 * (2 ^ qShiftSum v k - 2 ^ k) * (3 ^ (k - 1) - 2 ^ (k - 1))) < 2 ^ (k - 1) * (2 * 5 ^ k) := by
      have h2m_pos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
      have h3m_gt : 3 ^ (k - 1) - 2 ^ (k - 1) < 3 ^ (k - 1) := by
        have : 2 ^ (k - 1) ≤ 3 ^ (k - 1) := Nat.pow_le_pow_left (by decide) (k - 1)
        omega
      have h2S_gt : 2 ^ qShiftSum v k - 2 ^ k < 2 ^ qShiftSum v k := by
        have : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
      have h1 : (2 ^ qShiftSum v k - 2 ^ k) * (3 ^ (k - 1) - 2 ^ (k - 1)) < 2 ^ qShiftSum v k * 3 ^ (k - 1) :=
        Nat.mul_lt_mul_of_lt_of_le h2S_gt (le_of_lt h3m_gt) (Nat.pow_pos (by decide))
      calc 3 * (1 * (2 ^ qShiftSum v k - 2 ^ k) * (3 ^ (k - 1) - 2 ^ (k - 1)))
          = 3 * ((2 ^ qShiftSum v k - 2 ^ k) * (3 ^ (k - 1) - 2 ^ (k - 1))) := by ring
        _ < 3 * (2 ^ qShiftSum v k * 3 ^ (k - 1)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = 2 ^ qShiftSum v k * (3 * 3 ^ (k - 1)) := by ring
        _ = 2 ^ qShiftSum v k * 3 ^ k := by rw [h3pow]
        _ ≤ 10 ^ k := hS_lt_10
        _ = (2 * 5) ^ k := by rfl
        _ = 2 ^ k * 5 ^ k := Nat.mul_pow 2 5 k
        _ = 2 ^ (k - 1) * (2 * 5 ^ k) := by rw [← h2pow]; ring
    have hmul_abs : 2 ^ (k - 1) * (3 * (2 ^ qShiftSum v k - 3 ^ k) * ((x i : ℤ) - (x j : ℤ)).natAbs) <
        2 ^ (k - 1) * (2 * 5 ^ k) := by
      calc 2 ^ (k - 1) * (3 * (2 ^ qShiftSum v k - 3 ^ k) * ((x i : ℤ) - (x j : ℤ)).natAbs)
          = 3 * ((3 - 2) * 2 ^ (k - 1) * (2 ^ qShiftSum v k - 3 ^ k) * ((x i : ℤ) - (x j : ℤ)).natAbs) := by ring
        _ ≤ 3 * (1 * (2 ^ qShiftSum v k - 2 ^ k) * (3 ^ (k - 1) - 2 ^ (k - 1))) := Nat.mul_le_mul_left 3 habs_le
        _ < 2 ^ (k - 1) * (2 * 5 ^ k) := hrhs_lt
    have hmul_sim : 2 ^ (k - 1) * (3 ^ (b + 1) * 2 ^ a) < 2 ^ (k - 1) * (2 * 5 ^ k) := by
      have hD1 : 1 ≤ 2 ^ qShiftSum v k - 3 ^ k := by omega
      calc 2 ^ (k - 1) * (3 ^ (b + 1) * 2 ^ a)
          = 3 * ((3 - 2) * 2 ^ (k - 1 + a) * 3 ^ b * 1) := by rw [pow_add, pow_succ']; ring
        _ ≤ 3 * ((3 - 2) * 2 ^ (k - 1 + a) * 3 ^ b * (2 ^ qShiftSum v k - 3 ^ k)) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hD1)
        _ ≤ 3 * (1 * (2 ^ qShiftSum v k - 2 ^ k) * (3 ^ (k - 1) - 2 ^ (k - 1))) := Nat.mul_le_mul_left 3 hsim_le
        _ < 2 ^ (k - 1) * (2 * 5 ^ k) := hrhs_lt
    exact ⟨Nat.lt_of_mul_lt_mul_left hmul_abs, Nat.lt_of_mul_lt_mul_left hmul_sim⟩
  · intro q k x v hq3 hqodd hk hchain hcyc i j a b hi hj hne hd2 hdq
    have haff : AffMinusChain q 1 x v k := ⟨hchain.1, fun r hr => by
      have hst := (hchain.2 r hr).2
      have hpos : 0 < 2 ^ v r * x (r + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (hchain.1 (r + 1) (by omega)).1
      exact ⟨(hchain.2 r hr).1, by omega, hst⟩⟩
    obtain ⟨_, hsim_le⟩ := universal_simultaneous_two_q_adic_pairwise_self_repulsion
      hq3 hqodd hk hcyc (Or.inr haff) hi hj hne hd2 hdq
    have h2Sltq : 2 ^ qShiftSum v k < q ^ k := by
      obtain ⟨_, _, hmn⟩ := rot_cycle_eq_w41 (q := q) (c := 1) hk hcyc 0 (by omega)
      have heq := hmn haff
      have hNpos : 0 < cycNumW q (fun r => v ((0 + r) % k)) k := by
        cases k with
        | zero => omega
        | succ m =>
          rw [cycNumW]
          have := Nat.pow_pos (a := 2) (n := qShiftSum (fun r => v ((0 + r) % (m + 1))) m) (by decide)
          omega
      exact Nat.lt_of_mul_lt_mul_right (by omega : 2 ^ qShiftSum v k * x 0 < q ^ k * x 0)
    have hD_eq : ((2 ^ qShiftSum v k : ℤ) - (q : ℤ) ^ k).natAbs = q ^ k - 2 ^ qShiftSum v k := by
      have : (2 ^ qShiftSum v k : ℤ) - (q : ℤ) ^ k = -(((q ^ k - 2 ^ qShiftSum v k : ℕ) : ℤ)) := by
        rw [Nat.cast_sub (le_of_lt h2Sltq)]; push_cast; ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hD_eq] at hsim_le
    have h1 : 2 ^ qShiftSum v k - 2 ^ k < q ^ k := lt_of_le_of_lt (Nat.sub_le _ _) h2Sltq
    have h2 : q ^ (k - 1) - 2 ^ (k - 1) ≤ q ^ (k - 1) := Nat.sub_le _ _
    have h3 : 0 < q ^ (k - 1) := Nat.pow_pos (by omega)
    calc (q - 2) * 2 ^ (k - 1 + a) * q ^ b * (q ^ k - 2 ^ qShiftSum v k)
        ≤ 1 * (2 ^ qShiftSum v k - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) := hsim_le
      _ = (2 ^ qShiftSum v k - 2 ^ k) * (q ^ (k - 1) - 2 ^ (k - 1)) := by ring
      _ < q ^ k * q ^ (k - 1) := Nat.mul_lt_mul_of_lt_of_le h1 h2 h3
      _ = q ^ (2 * k - 1) := by rw [← pow_add]; congr 1; omega

end SimultaneousPairwiseSelfRepulsion

/-! ## §4. Mandatory Triple Falsification & Exact Sharpness Attainments -/

section TripleFalsificationAndSharpness

/-- **Falsification 1 (`3x - 1 {5, 7}` Double Steiner Equality & Replication vs `{17..91}` Strict Separation)**:
1. `{5, 7}` (`v = (1, 2)`): DOUBLE EXACT EQUALITY in `sumTwoPow` (`6 = 6`) & `sumSq` (`5 = 5`),
   exact `2`-fold replication `cycNumW 3 [1,2,1,2] 4 = 5 * (9 + 8) = 85`, and strict `S^2 < k * sumSq` (`9 < 10`)!
2. `{17..91}` (`v = (1, 1, 1, 2, 1, 1, 4)`): STRICT inequalities in BOTH `sumTwoPow` (`30 < 44`) and
   `sumSq` (`25 < 31`) AND strict Cauchy–Schwarz `11^2 = 121 < 7 * 25 = 175`! -/
theorem falsification_three_x_minus_one_variance_exponential_and_replication :
    syracuseMinusIter 2 5 = 5 ∧
    2 ^ 1 + 2 ^ 2 = 2 * (2 - 1) + 2 ^ (3 - 2 + 1) ∧
    1 ^ 2 + 2 ^ 2 = (2 - 1) + (3 - 2 + 1) ^ 2 ∧
    3 ^ 2 < 2 * (1 ^ 2 + 2 ^ 2) ∧
    cycNumW 3 (fun i => if i % 2 = 0 then 1 else 2) 4 =
      cycNumW 3 (fun i => if i % 2 = 0 then 1 else 2) 2 * geomFactor (3 ^ 2) (2 ^ 3) 2 ∧
    syracuseMinusIter 7 17 = 17 ∧
    (2 ^ 1 + 2 ^ 1 + 2 ^ 1 + 2 ^ 2 + 2 ^ 1 + 2 ^ 1 + 2 ^ 4) < 2 * (7 - 1) + 2 ^ (11 - 7 + 1) ∧
    (1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 4 ^ 2) < (7 - 1) + (11 - 7 + 1) ^ 2 ∧
    11 ^ 2 < 7 * (1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 4 ^ 2) := by
  decide

/-- **Falsification 2 (ALL 3 Genuine Positive `5x + 1` Cycles: Double Steiner Equality vs `{17, 43, 27}` Strictness)**:
1. `{1, 3}` (`v = (1, 4)`) & `{13, 33, 83}` (`v = (1, 1, 5)`): DOUBLE EXACT EQUALITY in `sumTwoPow` (`18 = 18`, `36 = 36`)
   and `sumSq` (`17 = 17`, `27 = 27`) + exact `2`-fold replication!
2. `{17, 43, 27}` (`v = (1, 3, 3)`, NON-Steiner!): STRICT in BOTH `sumTwoPow` (`18 < 36`) and `sumSq` (`19 < 27`)! -/
theorem falsification_five_x_plus_one_all_three_rigidity_and_replication :
    syracuseFiveIter 2 1 = 1 ∧
    2 ^ 1 + 2 ^ 4 = 2 * (2 - 1) + 2 ^ (5 - 2 + 1) ∧
    1 ^ 2 + 4 ^ 2 = (2 - 1) + (5 - 2 + 1) ^ 2 ∧
    cycNumW 5 (fun i => if i % 2 = 0 then 1 else 4) 4 =
      cycNumW 5 (fun i => if i % 2 = 0 then 1 else 4) 2 * geomFactor (5 ^ 2) (2 ^ 5) 2 ∧
    syracuseFiveIter 3 13 = 13 ∧
    2 ^ 1 + 2 ^ 1 + 2 ^ 5 = 2 * (3 - 1) + 2 ^ (7 - 3 + 1) ∧
    1 ^ 2 + 1 ^ 2 + 5 ^ 2 = (3 - 1) + (7 - 3 + 1) ^ 2 ∧
    syracuseFiveIter 3 17 = 17 ∧
    2 ^ 1 + 2 ^ 3 + 2 ^ 3 < 2 * (3 - 1) + 2 ^ (7 - 3 + 1) ∧
    1 ^ 2 + 3 ^ 2 + 3 ^ 2 < (3 - 1) + (7 - 3 + 1) ^ 2 ∧
    7 ^ 2 < 3 * (1 ^ 2 + 3 ^ 2 + 3 ^ 2) := by
  decide

/-- **Falsification 3 (`ℤ_{(2)}` Rational `2`-Cycle `{1/145, 37/145}` = `3x + 145 {1, 37}` Breaking `3x + 1` Pairwise Repulsion!)**:
Certifies the genuine positive affine `2`-cycle `3x + 145 {1, 37}` (`v = (2, 8)`, `k = 2, S = 10`, `3 ∤ 145`):
- `2 ^ 2 * 37 = 3 * 1 + 145` and `2 ^ 8 * 1 = 3 * 37 + 145`,
- `37 - 1 = 36 = 2 ^ 2 * 3 ^ 2` attains **`3 ^ k = 3 ^ 2 ∣ (x_1 - x_0)`** (`v_3 = 2 = k`, proving `q ^ k ∤ (x_i - x_j)`
  is FALSE on `ℤ_{(2)}` rational cycles even when `3 ∤ c`!),
- AND **BREAKS** our nontrivial `3x + 1` simultaneous `(2, 3)`-adic pairwise repulsion:
  **`3 ^ (2 + 1) * 2 ^ 2 = 108 > 50 = 2 * 5 ^ 2`** (proving `c = 1` + `x ≥ 2` are indispensable!)! -/
theorem falsification_rational_145_cycle_breaking_three_x_plus_one_pairwise_repulsion :
    2 ^ 2 * 37 = 3 * 1 + 145 ∧
    2 ^ 8 * 1 = 3 * 37 + 145 ∧
    Nat.Coprime 3 145 ∧
    2 ^ 2 ∣ (37 - 1) ∧
    3 ^ 2 ∣ (37 - 1) ∧
    2 * 5 ^ 2 < 3 ^ (2 + 1) * 2 ^ 2 := by
  decide

end TripleFalsificationAndSharpness

end UniversalPrimitivePeriodReplicationAndPairwiseRepulsion

end
