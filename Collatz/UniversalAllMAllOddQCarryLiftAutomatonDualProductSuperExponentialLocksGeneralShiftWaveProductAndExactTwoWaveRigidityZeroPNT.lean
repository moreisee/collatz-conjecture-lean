module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Collatz.UniversalGeneralShiftArgmaxArgminCycleSandwichHercherEliahouProximityAndZeroSieveSmallPeriodKillsZeroPNT
public import Collatz.UniversalGeneralShiftWeightConservationLocalValleyCollapseAndDescentSpectrumProximityZeroPNT
public import Collatz.UniversalAllRAllMHarmonicBlockSpectrumAllMValleyCarryLiftAndGeneralQOneValleyRigidityZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal All-`m`, All-Odd-`q` Carry-Lift Automaton, Dual `T_j`-Lifted Product Super-Exponential Locks (`[MI2B]` Generalization + `t`-Automaton Lock), General-Shift Extra-Descent `E ≥ 0` Bridge & Heterogeneous `A_min` Lock, Exact `m = 2` Closed Form, and Balanced `m = 1, 2, 3, 4` Super-Exponential Kills (`∀ m ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, BOTH `q x + c` & `q x - c`, ZERO Baker/PNT/`Real.log`/Sieves)

This pure-theory Pillar 2 module formalizes and generalizes Report `MI` `[MI2B]` across ALL odd `q ≥ 3`,
ALL odd `c ≥ 1`, ALL `m ≥ 1`, BOTH `q x + c` & `q x - c`, AND arbitrary general-shift cycles with
extra descent steps `E ≥ 0`:

1. **§1. Exact All-`m`, All-Odd-`q`, All-Odd-`c` Carry-Lift Automaton & Dual `T_j`-Lifted Product Locks (`BOTH q x + c & q x - c`)**:
   - On ANY `m`-wave `q x + c` circuit (`WaveCircuitPlus q c m x a d`, `t j := ((q - 2) * x j + c) / 2 ^ a j`,
     `k := ∑ a_j`, `S := ∑ (a_j - 1 + d_j)`):
     * **Exact Automaton**: `2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) = q ^ a j * t j + (2 ^ (d j - 1) - 1) * c`.
     * **`T_j`-Lifted Lock #1 (`[MI2B]` Generalization)**: for ANY `1 ≤ T j ≤ t j` (`c < T j * 2 ^ a j`),
       `∏ (T j * 2 ^ a j - c) * 2 ^ S ≤ 2 ^ k * ∏ (T j * q ^ a j - c)` (**LITERAL EQUALITY** at `T = t`!),
       specializing at `T = 1` to `[MI2B]`'s `∏ (2 ^ a j - c) * 2 ^ S ≤ 2 ^ k * ∏ (q ^ a j - c)`!
     * **`T_j`-Lifted Lock #2 (New `t`-Automaton Dual Lock, valid for ALL odd `c ≥ 1`!)**:
       `∏ T j * 2 ^ S ≤ ∏ (T j * q ^ a j + (2 ^ (d j - 1) - 1) * c)` (**LITERAL EQUALITY** at `T = t`!),
       specializing at `T = 1` to `2 ^ S ≤ ∏ (q ^ a j + (2 ^ (d j - 1) - 1) * c)` (factor `1 + c / q^{a_j}` when `d_j = 2`, exponentially sharper than `1 + c / 2^{a_j}`!).
   - On ANY `m`-wave `q x - c` circuit (`WaveCircuitMinus q c m x a d`, `t j := ((q - 2) * x j - c) / 2 ^ a j`):
     * **Exact Dual Automaton**: `2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c = q ^ a j * t j`.
     * **Dual `T_j`-Lifted Lock #1**: `2 ^ k * ∏ (T j * q ^ a j + c) ≤ ∏ (T j * 2 ^ a j + c) * 2 ^ S` (**`=` at `T = t`!**).
     * **Dual Two-Sided `T_j` / `U_j` Lock #2 Sandwich**:
       `∏ (T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) ≤ ∏ T j * 2 ^ S` AND
       `∏ U j * 2 ^ S ≤ ∏ (U j * q ^ a j - (2 ^ (d j - 1) - 1) * c)` (**`=` at `T = U = t`!**).

2. **§2. Direct `CyclePlusChain` Wave Bridge, General-Shift Extra-Descent `E ≥ 0` Product Lock, & Heterogeneous All-`m` `A_min` Lock**:
   - Bridges ANY `CyclePlusChain q c x_cyc v k` directly to the exact wave equation & `2 ^ a ∣ ((q - 2) * x_cyc r + c)`
     (using Stage 642's constant-ascent carry-lift).
   - **General-Shift `E ≥ 0` Extra-Descent Product Lock** (arbitrary `m` valley waves + arbitrary `E` extra
     descent steps with `∀ i, V ≤ x_i`):
     `V ^ E * ∏ (2 ^ a j - c) * 2 ^ S ≤ 2 ^ (k - E) * (q * V + c) ^ E * ∏ (q ^ a j - c)`.
   - **Heterogeneous All-`m`, All-`A_min` Product Lock (`∀ m ≥ 1`, `∀ A_min ≥ 1`, ARBITRARY `(a_0..a_{m-1})` with `A_min ≤ a j`)**:
     `(2 ^ A_min - 1) ^ m * 2 ^ S ≤ 2 ^ (m * A_min) * ∏ (q ^ a j - 1) < 2 ^ (m * A_min) * q ^ k`,
     immediately killing the depth-`1` strip `2 * 3 ^ k < 2 ^ S` for ALL heterogeneous `3x + 1` `m`-circuits with
     `(A_min = 2, m ≤ 2)`, `(A_min = 3, m ≤ 5)`, `(A_min = 4, m ≤ 10)`, `(A_min = 5, m ≤ 21)`!

3. **§3. Exact `m = 2` Carry-Lift Closed Form & Divisibility Obstruction (`∀ odd q ≥ 3, ∀ odd c ≥ 1, BOTH q x ± c`)**:
   - Proves exact closed forms for BOTH `t₀` and `t₁` on BOTH `q x + c` and `q x - c`:
     `(|2 ^ S - q ^ k|) * t₀ = c * (2 ^ (a₁ + d₀ - 1) * (2 ^ (d₁ - 1) - 1) + q ^ a₁ * (2 ^ (d₀ - 1) - 1))`,
     exact `[MI2B]` algebraic form `... + q ^ a₁ = 2 ^ (S - a₀) + 2 ^ (d₀ - 1) * (q ^ a₁ - 2 ^ a₁)`,
     and exact divisibility `(|2 ^ S - q ^ k|) ∣ c * (...)`!

4. **§4. Balanced `3x + 1` Super-Exponential Eliminations (`∀ m ≥ 1` `A = 1` Kill + 100% Complete Kills for `m = 1, 2, 3` [`1 ≤ A ≤ 100`] & `m = 4` [`A = 1`, `3 ≤ A ≤ 100`])**:
   - **Universal All-`m` (`∀ m ≥ 1` TO INFINITY!) `A = 1` Kill**: NO nontrivial balanced `a_j ≡ 1` `3x + 1`
     `m`-circuit (`∀ j, 1 < x j ∧ 2 ≤ d j`) exists for ANY `m ≥ 1` (via `T = 2` Lock #1: `12^m ≤ 10^m` contradiction!).
   - **100% Unconditional Zero-Sieve Kills**:
     * `m = 1`: ALL `1 ≤ A ≤ 100` (`k = 1..100`),
     * `m = 2`: ALL `1 ≤ A ≤ 100` (`k = 2..200`),
     * `m = 3`: ALL `1 ≤ A ≤ 100` (`k = 3..300`, INCLUDING `A = 1` & `A = 2` via `T = 2`!),
     * `m = 4`: `A = 1` & ALL `3 ≤ A ≤ 100` (`k = 12..400`)!

5. **§5. Mandatory 4-Way Sharp Falsification & Literal Equality Certification (`0` Non-Standard Assumptions, `decide`)**:
   Verifies literal equalities & 4-way sharpness across `3x + 1 {1}` (`4 == 4`), ALL THREE genuine positive
   `5x + 1` cycles (`{1, 3}` `96 == 96, 32 == 32`; `{13, 33, 83}` `T = 5`: `4992 == 4992, 640 == 640`;
   `{17, 43, 27}` exact `m = 2` `39 == 39, 123 == 123`, `T = (13, 41)`: `528768 == 528768, 68224 == 68224`,
   AND `E = 1` extra-descent product `6528 ≤ 8256`), `3x - 1 {5, 7}` (`40 == 40, 8 == 8`) & `{17..91}`
   (`139 == 139, 695 == 695`, `1427456 == 1427456, 10240 == 10240`), affine `3x + 5 {19, 31, 49}, {23, 37, 29}`,
   and `ℤ_{(2)} {5/7, 11/7}` (`48 > 32`)!
-/

@[expose] public section

namespace UniversalAllMCarryLiftAutomatonAndDualProductLocks

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalCycleNumeratorRigidityAndDecoding
open UniversalGeneralShiftArgmaxArgminCycleSandwich
open UniversalGeneralShiftWeightConservationAndLocalValleyCollapse
open UniversalAllRAllMHarmonicBlockSpectrumAndAllMValleyCarryLift

/-! ## §0. Public Pure-`ℕ` Product Prefix & `m`-Wave `q x ± c` Circuit Predicates -/

/-- Pure-`ℕ` finite product `∏_{j < n} f j` (zero Mathlib `BigOperators` overhead!). -/
def prodPrefix (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodPrefix f n * f n

/-- Total odd-step count `k = ∑_{j < m} a j` of an `m`-wave circuit. -/
def waveTotalK (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  qShiftSum a m

/-- Total `2`-adic shift `S = ∑_{j < m} (a j - 1 + d j)` of an `m`-wave circuit. -/
def waveTotalS (a d : ℕ → ℕ) (m : ℕ) : ℕ :=
  qShiftSum (fun j => a j - 1 + d j) m

/-- Pure-`ℕ` `m`-wave `q x + c` circuit (`m ≥ 1` waves `(a_j, d_j)` with odd valley values `x_j`
satisfying exact wave transitions and `2 ^ a_j ∣ ((q - 2) * x_j + c)`). -/
def WaveCircuitPlus (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1) ∧
  (∀ j < m, 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
    q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j + c))

/-- Pure-`ℕ` `m`-wave `q x - c` circuit (`m ≥ 1` waves `(a_j, d_j)` with odd valley values `x_j`
satisfying `(q - 2) * x_j > c`, exact dual wave transitions, and `2 ^ a_j ∣ ((q - 2) * x_j - c)`). -/
def WaveCircuitMinus (q c m : ℕ) (x a d : ℕ → ℕ) : Prop :=
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ x j ∧ x j % 2 = 1 ∧ c < (q - 2) * x j) ∧
  (∀ j < m, 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + (q ^ a j - 2 ^ a j) * c =
    q ^ a j * ((q - 2) * x j)) ∧
  (∀ j < m, 2 ^ a j ∣ ((q - 2) * x j - c))

/-! ## §0b. Private Pure-`ℕ` Product, Telescoping, & Automaton Helpers -/

private theorem prodPrefix_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → prodPrefix f n = prodPrefix g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [prodPrefix]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem prodPrefix_mul (f g : ℕ → ℕ) :
    ∀ n, prodPrefix (fun j => f j * g j) n = prodPrefix f n * prodPrefix g n := by
  intro n
  induction n with
  | zero => simp [prodPrefix]
  | succ n ih => simp only [prodPrefix, ih]; ring

private theorem prodPrefix_const (c : ℕ) :
    ∀ n, prodPrefix (fun _ => c) n = c ^ n := by
  intro n
  induction n with
  | zero => simp [prodPrefix]
  | succ n ih => simp only [prodPrefix, ih, pow_succ]

private theorem prodPrefix_pow (b : ℕ) (e : ℕ → ℕ) :
    ∀ n, prodPrefix (fun j => b ^ e j) n = b ^ qShiftSum e n := by
  intro n
  induction n with
  | zero => simp [prodPrefix, qShiftSum]
  | succ n ih => simp only [prodPrefix, qShiftSum, ih, pow_add]

private theorem prodPrefix_pos {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, 0 < f j) → 0 < prodPrefix f n := by
  intro n
  induction n with
  | zero => intro _; simp [prodPrefix]
  | succ n ih =>
    intro hpos
    simp only [prodPrefix]
    exact Nat.mul_pos (ih (fun j hj => hpos j (by omega))) (hpos n (Nat.lt_succ_self n))

private theorem prodPrefix_le {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → prodPrefix f n ≤ prodPrefix g n := by
  intro n
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro hle
    simp only [prodPrefix]
    exact Nat.mul_le_mul (ih (fun j hj => hle j (by omega))) (hle n (Nat.lt_succ_self n))

private theorem prodPrefix_lt_of_exists {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → (∀ j < n, 0 < g j) → (∃ j < n, f j < g j) →
      prodPrefix f n < prodPrefix g n := by
  intro n
  induction n with
  | zero => intro _ _ ⟨j, hj, _⟩; omega
  | succ n ih =>
    intro hle hpos ⟨j, hj, hlt⟩
    simp only [prodPrefix]
    by_cases hjn : j = n
    · rw [hjn] at hlt
      have h1 := prodPrefix_le n (fun i hi => hle i (by omega))
      have h2 := prodPrefix_pos n (fun i hi => hpos i (by omega))
      calc prodPrefix f n * f n
          ≤ prodPrefix g n * f n := Nat.mul_le_mul_right _ h1
        _ < prodPrefix g n * g n := Nat.mul_lt_mul_of_pos_left hlt h2
    · have h1 := ih (fun i hi => hle i (by omega)) (fun i hi => hpos i (by omega)) ⟨j, by omega, hlt⟩
      have h2 := hle n (Nat.lt_succ_self n)
      have h3 := hpos n (Nat.lt_succ_self n)
      calc prodPrefix f n * f n
          ≤ prodPrefix f n * g n := Nat.mul_le_mul_left _ h2
        _ < prodPrefix g n * g n := Nat.mul_lt_mul_of_pos_right h1 h3

private theorem prodPrefix_shift_cyclic (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    prodPrefix (fun j => f ((j + 1) % m)) m = prodPrefix f m := by
  have haux : ∀ n, n < m → prodPrefix (fun j => f ((j + 1) % m)) n * f 0 =
      prodPrefix f n * f n := by
    intro n
    induction n with
    | zero => intro _; simp [prodPrefix]
    | succ n ih =>
      intro hnm
      have hprev := ih (by omega)
      simp only [prodPrefix]
      rw [Nat.mod_eq_of_lt hnm]
      calc prodPrefix (fun j => f ((j + 1) % m)) n * f (n + 1) * f 0
          = (prodPrefix (fun j => f ((j + 1) % m)) n * f 0) * f (n + 1) := by ring
        _ = (prodPrefix f n * f n) * f (n + 1) := by rw [hprev]
  have hlast := haux (m - 1) (by omega)
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => arg 2; rw [hm_eq]
  conv_rhs => arg 2; rw [hm_eq]
  simp only [prodPrefix]
  rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  exact hlast

private theorem qShiftSum_shift_cyclic_55 (f : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    qShiftSum (fun j => f ((j + 1) % m)) m = qShiftSum f m := by
  have haux : ∀ n, n < m → qShiftSum (fun j => f ((j + 1) % m)) n + f 0 =
      qShiftSum f n + f n := by
    intro n
    induction n with
    | zero => intro _; simp [qShiftSum]
    | succ n ih =>
      intro hnm
      have hprev := ih (by omega)
      simp only [qShiftSum]
      rw [Nat.mod_eq_of_lt hnm]
      omega
  have hlast := haux (m - 1) (by omega)
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => arg 2; rw [hm_eq]
  conv_rhs => arg 2; rw [hm_eq]
  simp only [qShiftSum]
  rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  exact hlast

private theorem qShiftSum_add_fun_55 (f g : ℕ → ℕ) :
    ∀ n, qShiftSum (fun j => f j + g j) n = qShiftSum f n + qShiftSum g n := by
  intro n
  induction n with
  | zero => simp [qShiftSum]
  | succ n ih => simp only [qShiftSum, ih]; omega

private theorem qShiftSum_congr_55 {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → qShiftSum f n = qShiftSum g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    simp only [qShiftSum]
    rw [ih (fun j hj => hfg j (by omega)), hfg n (Nat.lt_succ_self n)]

private theorem qShiftSum_const_55 (c : ℕ) :
    ∀ n, qShiftSum (fun _ => c) n = n * c := by
  intro n
  induction n with
  | zero => simp [qShiftSum]
  | succ n ih => simp only [qShiftSum, ih, Nat.succ_mul]

/-- Exact cyclic exponent conservation: `∑ (a ((j + 1) % m) + d j - 1) = ∑ (a j - 1 + d j) = S`! -/
private theorem wave_automaton_shift_sum {m : ℕ} {a d : ℕ → ℕ}
    (hm : 1 ≤ m) (ha : ∀ j < m, 1 ≤ a j) (hd : ∀ j < m, 1 ≤ d j) :
    qShiftSum (fun j => a ((j + 1) % m) + d j - 1) m = waveTotalS a d m := by
  unfold waveTotalS
  have h1 : qShiftSum (fun j => a ((j + 1) % m) + d j - 1) m =
      qShiftSum (fun j => a ((j + 1) % m) + (d j - 1)) m :=
    qShiftSum_congr_55 m (fun j hj => by have := hd j hj; omega)
  have h2 : qShiftSum (fun j => a j - 1 + d j) m =
      qShiftSum (fun j => a j + (d j - 1)) m :=
    qShiftSum_congr_55 m (fun j hj => by have := ha j hj; have := hd j hj; omega)
  rw [h1, h2, qShiftSum_add_fun_55, qShiftSum_add_fun_55, qShiftSum_shift_cyclic_55 a hm]

/-- Exact algebraic step for `q x + c` `T_j`-Lifted Lock #1 (`∀ j`, `1 ≤ T ≤ t`, `c < T * 2^a`):
`(T * 2^a - c) * (q^a * (q - 2) * x + (q^a - 2^a) * c) ≤ 2^a * (T * q^a - c) * ((q - 2) * x)`
(with EQUALITY when `(q - 2) * x + c = 2^a * T`)! -/
private theorem lock1_plus_step {q c a T x : ℕ}
    (hq3 : 3 ≤ q) (ha1 : 1 ≤ a) (hc_lt : c < T * 2 ^ a)
    (hT_le : T * 2 ^ a ≤ (q - 2) * x + c) :
    (T * 2 ^ a - c) * (q ^ a * ((q - 2) * x) + (q ^ a - 2 ^ a) * c) ≤
      2 ^ a * (T * q ^ a - c) * ((q - 2) * x) ∧
    (T * 2 ^ a = (q - 2) * x + c →
      (T * 2 ^ a - c) * (q ^ a * ((q - 2) * x) + (q ^ a - 2 ^ a) * c) =
        2 ^ a * (T * q ^ a - c) * ((q - 2) * x)) := by
  have h2ltq : 2 ^ a < q ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
  have hT_pos : 1 ≤ T := by
    by_contra h0
    have : T = 0 := by omega
    subst this; simp at hc_lt
  have hq_gt_c : c < T * q ^ a := by
    have : T * 2 ^ a < T * q ^ a := Nat.mul_lt_mul_of_pos_left h2ltq (by omega)
    omega
  set Y := (q - 2) * x
  have hY_ge : T * 2 ^ a - c ≤ Y := by omega
  have hlin : (T * 2 ^ a - c) * q ^ a + (q ^ a - 2 ^ a) * c = 2 ^ a * (T * q ^ a - c) := by
    have h1 : (T * 2 ^ a - c) * q ^ a + c * q ^ a = T * 2 ^ a * q ^ a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hc_lt)]
    have h2 : (q ^ a - 2 ^ a) * c + 2 ^ a * c = q ^ a * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h2ltq)]
    have h3 : 2 ^ a * (T * q ^ a - c) + 2 ^ a * c = 2 ^ a * (T * q ^ a) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hq_gt_c)]
    have h4 : T * 2 ^ a * q ^ a = 2 ^ a * (T * q ^ a) := by ring
    have h5 : c * q ^ a = q ^ a * c := by ring
    omega
  constructor
  · calc (T * 2 ^ a - c) * (q ^ a * Y + (q ^ a - 2 ^ a) * c)
        = (T * 2 ^ a - c) * q ^ a * Y + (q ^ a - 2 ^ a) * c * (T * 2 ^ a - c) := by ring
      _ ≤ (T * 2 ^ a - c) * q ^ a * Y + (q ^ a - 2 ^ a) * c * Y :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hY_ge) _
      _ = ((T * 2 ^ a - c) * q ^ a + (q ^ a - 2 ^ a) * c) * Y := by ring
      _ = 2 ^ a * (T * q ^ a - c) * Y := by rw [hlin]
  · intro heq
    have hY_eq : T * 2 ^ a - c = Y := by omega
    calc (T * 2 ^ a - c) * (q ^ a * Y + (q ^ a - 2 ^ a) * c)
        = (T * 2 ^ a - c) * q ^ a * Y + (q ^ a - 2 ^ a) * c * (T * 2 ^ a - c) := by ring
      _ = (T * 2 ^ a - c) * q ^ a * Y + (q ^ a - 2 ^ a) * c * Y := by rw [hY_eq]
      _ = ((T * 2 ^ a - c) * q ^ a + (q ^ a - 2 ^ a) * c) * Y := by ring
      _ = 2 ^ a * (T * q ^ a - c) * Y := by rw [hlin]

/-- Exact algebraic step for dual `q x - c` `T_j`-Lifted Lock #1 (`∀ j`, `1 ≤ T ≤ t`):
`2^a * (T * q^a + c) * ((q - 2) * x) ≤ (T * 2^a + c) * (q^a * (q - 2) * x - (q^a - 2^a) * c)`
(written in pure addition without `Nat.sub` underflow, with EQUALITY at `T * 2^a + c = (q - 2) * x`)! -/
private theorem lock1_minus_step {q c a T x M : ℕ}
    (hq3 : 3 ≤ q) (ha1 : 1 ≤ a) (hT_le : T * 2 ^ a + c ≤ (q - 2) * x)
    (heq_wave : M + (q ^ a - 2 ^ a) * c = q ^ a * ((q - 2) * x)) :
    2 ^ a * (T * q ^ a + c) * ((q - 2) * x) ≤ (T * 2 ^ a + c) * M ∧
    (T * 2 ^ a + c = (q - 2) * x → 2 ^ a * (T * q ^ a + c) * ((q - 2) * x) = (T * 2 ^ a + c) * M) := by
  have h2ltq : 2 ^ a < q ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
  set Y := (q - 2) * x
  have hlin : 2 ^ a * (T * q ^ a + c) + (q ^ a - 2 ^ a) * c = (T * 2 ^ a + c) * q ^ a := by
    have h1 : (q ^ a - 2 ^ a) * c + 2 ^ a * c = q ^ a * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h2ltq)]
    have h2 : 2 ^ a * (T * q ^ a + c) = T * 2 ^ a * q ^ a + 2 ^ a * c := by ring
    have h3 : (T * 2 ^ a + c) * q ^ a = T * 2 ^ a * q ^ a + q ^ a * c := by ring
    omega
  have hmul : (T * 2 ^ a + c) * M + (T * 2 ^ a + c) * ((q ^ a - 2 ^ a) * c) =
      (T * 2 ^ a + c) * q ^ a * Y := by
    calc (T * 2 ^ a + c) * M + (T * 2 ^ a + c) * ((q ^ a - 2 ^ a) * c)
        = (T * 2 ^ a + c) * (M + (q ^ a - 2 ^ a) * c) := by ring
      _ = (T * 2 ^ a + c) * (q ^ a * Y) := by rw [heq_wave]
      _ = (T * 2 ^ a + c) * q ^ a * Y := by ring
  have hY_exp : 2 ^ a * (T * q ^ a + c) * Y + Y * ((q ^ a - 2 ^ a) * c) =
      (T * 2 ^ a + c) * q ^ a * Y := by
    calc 2 ^ a * (T * q ^ a + c) * Y + Y * ((q ^ a - 2 ^ a) * c)
        = (2 ^ a * (T * q ^ a + c) + (q ^ a - 2 ^ a) * c) * Y := by ring
      _ = (T * 2 ^ a + c) * q ^ a * Y := by rw [hlin]
  constructor
  · have hle_term : (T * 2 ^ a + c) * ((q ^ a - 2 ^ a) * c) ≤ Y * ((q ^ a - 2 ^ a) * c) :=
      Nat.mul_le_mul_right _ hT_le
    omega
  · intro heq
    have heq_t : (T * 2 ^ a + c) * ((q ^ a - 2 ^ a) * c) = Y * ((q ^ a - 2 ^ a) * c) := by
      rw [heq]
    omega

/-! ## §1. Exact All-`m` Carry-Lift Automaton & Dual `T_j`-Lifted Product Super-Exponential Locks -/

/-- **Theorem 1 (Universal All-`m`, All-Odd-`q`, All-Odd-`c` Carry-Lift Automaton & Dual `T_j`-Lifted
Product Super-Exponential Locks across BOTH `q x + c` & `q x - c`)**:
For ALL odd `q ≥ 3`, ALL odd `c ≥ 1`, and ALL `m ≥ 1`:
1. **`q x + c` (`WaveCircuitPlus q c m x a d`, `t j := ((q - 2) * x j + c) / 2 ^ a j`, `k := waveTotalK a m`, `S := waveTotalS a d m`)**:
   - Exact Carry-Lift Automaton: `∀ j < m, 1 ≤ t j ∧ (q - 2) * x j + c = 2 ^ a j * t j ∧ 2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) = q ^ a j * t j + (2 ^ (d j - 1) - 1) * c`,
   - `(∃ j < m, 2 ≤ d j) → q ^ k < 2 ^ S`,
   - **`T_j`-Lifted Lock #1 (`[MI2B]` Generalization)**: for ANY `T : ℕ → ℕ` with `∀ j < m, 1 ≤ T j ∧ T j ≤ t j ∧ c < T j * 2 ^ a j`:
     `prodPrefix (fun j => T j * 2 ^ a j - c) m * 2 ^ S ≤ 2 ^ k * prodPrefix (fun j => T j * q ^ a j - c) m`
     (with **LITERAL EQUALITY** when `∀ j < m, T j = t j`!),
     and at `T = 1` (`∀ j < m, c < 2 ^ a j`): `prodPrefix (fun j => 2 ^ a j - c) m * 2 ^ S ≤ 2 ^ k * prodPrefix (fun j => q ^ a j - c) m`,
   - **`T_j`-Lifted Lock #2 (`t`-Automaton Dual Lock, ALL odd `c ≥ 1`!)**: for ANY `T : ℕ → ℕ` with `∀ j < m, 1 ≤ T j ∧ T j ≤ t j`:
     `prodPrefix T m * 2 ^ S ≤ prodPrefix (fun j => T j * q ^ a j + (2 ^ (d j - 1) - 1) * c) m`
     (with **LITERAL EQUALITY** when `∀ j < m, T j = t j`!),
     and at `T = 1`: `2 ^ S ≤ prodPrefix (fun j => q ^ a j + (2 ^ (d j - 1) - 1) * c) m`!
2. **`q x - c` (`WaveCircuitMinus q c m x a d`, `t j := ((q - 2) * x j - c) / 2 ^ a j`)**:
   - Exact Dual Automaton: `∀ j < m, 1 ≤ t j ∧ (q - 2) * x j = 2 ^ a j * t j + c ∧ 2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c = q ^ a j * t j`,
   - `2 ^ S ≤ q ^ k` (and `(∃ j < m, 2 ≤ d j) → 2 ^ S < q ^ k`),
   - **Dual `T_j`-Lifted Lock #1**: for ANY `T : ℕ → ℕ` with `∀ j < m, 1 ≤ T j ∧ T j ≤ t j`:
     `2 ^ k * prodPrefix (fun j => T j * q ^ a j + c) m ≤ prodPrefix (fun j => T j * 2 ^ a j + c) m * 2 ^ S`
     (with **LITERAL EQUALITY** when `∀ j < m, T j = t j`!),
   - **Dual Two-Sided `T_j` / `U_j` Lock #2 Sandwich**:
     * `∀ T, (∀ j < m, 1 ≤ T j ∧ T j ≤ t j) → prodPrefix (fun j => T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m ≤ prodPrefix T m * 2 ^ S` (`=` at `T = t`!),
     * `∀ U, (∀ j < m, t j ≤ U j) → prodPrefix U m * 2 ^ S ≤ prodPrefix (fun j => U j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m` (`=` at `U = t`!)! -/
theorem universal_all_m_all_odd_q_carry_lift_automaton_and_dual_t_lifted_product_locks
    {q c m : ℕ} {x a d : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    let k := waveTotalK a m
    let S := waveTotalS a d m
    (WaveCircuitPlus q c m x a d →
      let t := fun j => ((q - 2) * x j + c) / 2 ^ a j
      (∀ j < m, 1 ≤ t j ∧ (q - 2) * x j + c = 2 ^ a j * t j ∧
        2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) = q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) ∧
      ((∃ j < m, 2 ≤ d j) → q ^ k < 2 ^ S) ∧
      (∀ T : ℕ → ℕ, (∀ j < m, 1 ≤ T j ∧ T j ≤ t j ∧ c < T j * 2 ^ a j) →
        prodPrefix (fun j => T j * 2 ^ a j - c) m * 2 ^ S ≤
          2 ^ k * prodPrefix (fun j => T j * q ^ a j - c) m ∧
        ((∀ j < m, T j = t j) →
          prodPrefix (fun j => T j * 2 ^ a j - c) m * 2 ^ S =
            2 ^ k * prodPrefix (fun j => T j * q ^ a j - c) m)) ∧
      ((∀ j < m, c < 2 ^ a j) →
        prodPrefix (fun j => 2 ^ a j - c) m * 2 ^ S ≤ 2 ^ k * prodPrefix (fun j => q ^ a j - c) m) ∧
      (∀ T : ℕ → ℕ, (∀ j < m, 1 ≤ T j ∧ T j ≤ t j) →
        prodPrefix T m * 2 ^ S ≤ prodPrefix (fun j => T j * q ^ a j + (2 ^ (d j - 1) - 1) * c) m ∧
        ((∀ j < m, T j = t j) →
          prodPrefix T m * 2 ^ S = prodPrefix (fun j => T j * q ^ a j + (2 ^ (d j - 1) - 1) * c) m)) ∧
      (2 ^ S ≤ prodPrefix (fun j => q ^ a j + (2 ^ (d j - 1) - 1) * c) m)) ∧
    (WaveCircuitMinus q c m x a d →
      let t := fun j => ((q - 2) * x j - c) / 2 ^ a j
      (∀ j < m, 1 ≤ t j ∧ (q - 2) * x j = 2 ^ a j * t j + c ∧
        2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c = q ^ a j * t j) ∧
      (2 ^ S ≤ q ^ k ∧ ((∃ j < m, 2 ≤ d j) → 2 ^ S < q ^ k)) ∧
      (∀ T : ℕ → ℕ, (∀ j < m, 1 ≤ T j ∧ T j ≤ t j) →
        2 ^ k * prodPrefix (fun j => T j * q ^ a j + c) m ≤
          prodPrefix (fun j => T j * 2 ^ a j + c) m * 2 ^ S ∧
        ((∀ j < m, T j = t j) →
          2 ^ k * prodPrefix (fun j => T j * q ^ a j + c) m =
            prodPrefix (fun j => T j * 2 ^ a j + c) m * 2 ^ S)) ∧
      (∀ T : ℕ → ℕ, (∀ j < m, 1 ≤ T j ∧ T j ≤ t j) →
        prodPrefix (fun j => T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m ≤ prodPrefix T m * 2 ^ S ∧
        ((∀ j < m, T j = t j) →
          prodPrefix (fun j => T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m = prodPrefix T m * 2 ^ S)) ∧
      (∀ U : ℕ → ℕ, (∀ j < m, t j ≤ U j) →
        prodPrefix U m * 2 ^ S ≤ prodPrefix (fun j => U j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m ∧
        ((∀ j < m, U j = t j) →
          prodPrefix U m * 2 ^ S = prodPrefix (fun j => U j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m))) := by
  dsimp only
  set k := waveTotalK a m
  set S := waveTotalS a d m
  constructor
  · -- Part 1: WaveCircuitPlus
    intro hw
    obtain ⟨hbd, hwave, hdvd⟩ := hw
    set t := fun j => ((q - 2) * x j + c) / 2 ^ a j
    have ht_spec : ∀ j < m, 1 ≤ t j ∧ (q - 2) * x j + c = 2 ^ a j * t j := by
      intro j hj
      have hd := hdvd j hj
      have heq : (q - 2) * x j + c = 2 ^ a j * t j := (Nat.mul_div_cancel' hd).symm
      have hpos : 0 < (q - 2) * x j + c := by omega
      have ht_pos : 1 ≤ t j := by
        by_contra h0
        have : t j = 0 := by omega
        rw [this, mul_zero] at heq; omega
      exact ⟨ht_pos, heq⟩
    have haut : ∀ j < m,
        2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) = q ^ a j * t j + (2 ^ (d j - 1) - 1) * c := by
      intro j hj
      have haj : 1 ≤ a j := (hbd j hj).1
      have hdj : 1 ≤ d j := (hbd j hj).2.1
      have hj1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have ht0 := (ht_spec j hj).2
      have ht1 := (ht_spec ((j + 1) % m) hj1).2
      have hwj := hwave j hj
      have h2ltq : 2 ^ a j < q ^ a j := Nat.pow_lt_pow_left (by omega) (by omega)
      have h2d_pos : 1 ≤ 2 ^ (d j - 1) := Nat.pow_pos (by decide)
      -- Multiply by 2 ^ a j and cancel 2 ^ a j > 0!
      have hrhs_eq : q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c =
          2 ^ a j * (q ^ a j * t j) := by
        have h1 : (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c = q ^ a j * c := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h2ltq)]
        calc q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c
            = q ^ a j * ((q - 2) * x j) + ((q ^ a j - 2 ^ a j) * c + 2 ^ a j * c) := by ring
          _ = q ^ a j * ((q - 2) * x j) + q ^ a j * c := by rw [h1]
          _ = q ^ a j * ((q - 2) * x j + c) := by ring
          _ = q ^ a j * (2 ^ a j * t j) := by rw [ht0]
          _ = 2 ^ a j * (q ^ a j * t j) := by ring
      have hlhs_eq : 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + 2 ^ (a j - 1 + d j) * c =
          2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) := by
        calc 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) + 2 ^ (a j - 1 + d j) * c
            = 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m) + c) := by ring
          _ = 2 ^ (a j - 1 + d j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) := by rw [ht1]
          _ = 2 ^ ((a j - 1 + d j) + a ((j + 1) % m)) * t ((j + 1) % m) := by rw [pow_add]; ring
          _ = 2 ^ (a j + (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) := by
              rw [show a j - 1 + d j + a ((j + 1) % m) = a j + (a ((j + 1) % m) + d j - 1) by omega]
          _ = 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) := by rw [pow_add]; ring
      have hpow_d : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
        rw [← pow_add, show a j - 1 + d j = a j + (d j - 1) by omega]
      have hcancel : 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) =
          2 ^ a j * (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) := by
        have hsub : 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) + 2 ^ a j * c = 2 ^ (a j - 1 + d j) * c := by
          rw [hpow_d]
          calc 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) + 2 ^ a j * c
              = 2 ^ a j * (((2 ^ (d j - 1) - 1) + 1) * c) := by ring
            _ = 2 ^ a j * (2 ^ (d j - 1) * c) := by rw [Nat.sub_add_cancel h2d_pos]
            _ = 2 ^ a j * 2 ^ (d j - 1) * c := by ring
        have hmul_rhs : 2 ^ a j * (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) =
            2 ^ a j * (q ^ a j * t j) + 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) := by ring
        omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hcancel
    have ht_pos_all : 0 < prodPrefix t m := prodPrefix_pos m (fun j hj => by have := (ht_spec j hj).1; omega)
    have hshift_S : qShiftSum (fun j => a ((j + 1) % m) + d j - 1) m = S :=
      wave_automaton_shift_sum hm (fun j hj => (hbd j hj).1) (fun j hj => (hbd j hj).2.1)
    have hS_gt_qk : (∃ j < m, 2 ≤ d j) → q ^ k < 2 ^ S := by
      intro ⟨j0, hj0, hd0⟩
      have hstep_le : ∀ j < m, q ^ a j * t j ≤ 2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) := by
        intro j hj; have := haut j hj; omega
      have hstep_pos : ∀ j < m, 0 < 2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) := by
        intro j hj
        exact Nat.mul_pos (Nat.pow_pos (by decide)) (by have := (ht_spec ((j + 1) % m) (Nat.mod_lt _ (by omega))).1; omega)
      have hstep_lt : q ^ a j0 * t j0 < 2 ^ (a ((j0 + 1) % m) + d j0 - 1) * t ((j0 + 1) % m) := by
        have h2ge2 : 2 ≤ 2 ^ (d j0 - 1) :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have hpos_c : 0 < (2 ^ (d j0 - 1) - 1) * c := Nat.mul_pos (by omega) (by omega)
        have := haut j0 hj0; omega
      have hprod := prodPrefix_lt_of_exists m hstep_le hstep_pos ⟨j0, hj0, hstep_lt⟩
      rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_pow, prodPrefix_pow,
        prodPrefix_shift_cyclic t hm, hshift_S] at hprod
      exact Nat.lt_of_mul_lt_mul_right hprod
    have hlock1_T : ∀ T : ℕ → ℕ, (∀ j < m, 1 ≤ T j ∧ T j ≤ t j ∧ c < T j * 2 ^ a j) →
        prodPrefix (fun j => T j * 2 ^ a j - c) m * 2 ^ S ≤
          2 ^ k * prodPrefix (fun j => T j * q ^ a j - c) m ∧
        ((∀ j < m, T j = t j) →
          prodPrefix (fun j => T j * 2 ^ a j - c) m * 2 ^ S =
            2 ^ k * prodPrefix (fun j => T j * q ^ a j - c) m) := by
      intro T hT
      have hY_pos : 0 < prodPrefix (fun j => (q - 2) * x j) m :=
        prodPrefix_pos m (fun j hj => Nat.mul_pos (by omega) (by have := (hbd j hj).2.2.1; omega))
      have hstep_both : ∀ j < m,
          ((T j * 2 ^ a j - c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m)) ≤
            (2 ^ a j * (T j * q ^ a j - c)) * ((q - 2) * x j) ∧
          (T j = t j →
            ((T j * 2 ^ a j - c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m)) =
              (2 ^ a j * (T j * q ^ a j - c)) * ((q - 2) * x j)) := by
        intro j hj
        have hTle : T j * 2 ^ a j ≤ (q - 2) * x j + c := by
          rw [(ht_spec j hj).2, mul_comm (2 ^ a j)]
          exact Nat.mul_le_mul_right _ (hT j hj).2.1
        have hst := lock1_plus_step hq3 (hbd j hj).1 (hT j hj).2.2 hTle
        have hwj := hwave j hj
        constructor
        · calc ((T j * 2 ^ a j - c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m))
              = (T j * 2 ^ a j - c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m))) := by ring
            _ = (T j * 2 ^ a j - c) * (q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) := by rw [hwj]
            _ ≤ 2 ^ a j * (T j * q ^ a j - c) * ((q - 2) * x j) := hst.1
        · intro hTeq
          have hTeq2 : T j * 2 ^ a j = (q - 2) * x j + c := by
            rw [hTeq, mul_comm, (ht_spec j hj).2]
          calc ((T j * 2 ^ a j - c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m))
              = (T j * 2 ^ a j - c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m))) := by ring
            _ = (T j * 2 ^ a j - c) * (q ^ a j * ((q - 2) * x j) + (q ^ a j - 2 ^ a j) * c) := by rw [hwj]
            _ = 2 ^ a j * (T j * q ^ a j - c) * ((q - 2) * x j) := hst.2 hTeq2
      constructor
      · have hprod := prodPrefix_le m (fun j hj => (hstep_both j hj).1)
        rw [prodPrefix_mul, prodPrefix_mul,
          prodPrefix_mul (fun j => 2 ^ a j * (T j * q ^ a j - c)),
          prodPrefix_mul (fun j => 2 ^ a j), prodPrefix_pow, prodPrefix_pow,
          prodPrefix_shift_cyclic (fun j => (q - 2) * x j) hm] at hprod
        exact Nat.le_of_mul_le_mul_right hprod hY_pos
      · intro hTeq_all
        have hprod := prodPrefix_congr m (fun j hj => (hstep_both j hj).2 (hTeq_all j hj))
        rw [prodPrefix_mul, prodPrefix_mul,
          prodPrefix_mul (fun j => 2 ^ a j * (T j * q ^ a j - c)),
          prodPrefix_mul (fun j => 2 ^ a j), prodPrefix_pow, prodPrefix_pow,
          prodPrefix_shift_cyclic (fun j => (q - 2) * x j) hm] at hprod
        exact Nat.eq_of_mul_eq_mul_right hY_pos hprod
    have hlock2_T : ∀ T : ℕ → ℕ, (∀ j < m, 1 ≤ T j ∧ T j ≤ t j) →
        prodPrefix T m * 2 ^ S ≤ prodPrefix (fun j => T j * q ^ a j + (2 ^ (d j - 1) - 1) * c) m ∧
        ((∀ j < m, T j = t j) →
          prodPrefix T m * 2 ^ S = prodPrefix (fun j => T j * q ^ a j + (2 ^ (d j - 1) - 1) * c) m) := by
      intro T hT
      have hstep_both : ∀ j < m,
          (T j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) ≤
            (T j * q ^ a j + (2 ^ (d j - 1) - 1) * c) * t j ∧
          (T j = t j →
            (T j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) =
              (T j * q ^ a j + (2 ^ (d j - 1) - 1) * c) * t j) := by
        intro j hj
        have haj := haut j hj
        constructor
        · calc (T j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m)
              = T j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) := by ring
            _ = T j * (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) := by rw [haj]
            _ = T j * q ^ a j * t j + (2 ^ (d j - 1) - 1) * c * T j := by ring
            _ ≤ T j * q ^ a j * t j + (2 ^ (d j - 1) - 1) * c * t j :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ (hT j hj).2) _
            _ = (T j * q ^ a j + (2 ^ (d j - 1) - 1) * c) * t j := by ring
        · intro hTeq
          calc (T j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m)
              = T j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) := by ring
            _ = T j * (q ^ a j * t j + (2 ^ (d j - 1) - 1) * c) := by rw [haj]
            _ = T j * q ^ a j * t j + (2 ^ (d j - 1) - 1) * c * T j := by ring
            _ = T j * q ^ a j * t j + (2 ^ (d j - 1) - 1) * c * t j := by rw [hTeq]
            _ = (T j * q ^ a j + (2 ^ (d j - 1) - 1) * c) * t j := by ring
      constructor
      · have hprod := prodPrefix_le m (fun j hj => (hstep_both j hj).1)
        rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_mul, prodPrefix_pow,
          prodPrefix_shift_cyclic t hm, hshift_S] at hprod
        exact Nat.le_of_mul_le_mul_right hprod ht_pos_all
      · intro hTeq_all
        have hprod := prodPrefix_congr m (fun j hj => (hstep_both j hj).2 (hTeq_all j hj))
        rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_mul, prodPrefix_pow,
          prodPrefix_shift_cyclic t hm, hshift_S] at hprod
        exact Nat.eq_of_mul_eq_mul_right ht_pos_all hprod
    refine ⟨fun j hj => ⟨(ht_spec j hj).1, (ht_spec j hj).2, haut j hj⟩, hS_gt_qk, hlock1_T, ?_, hlock2_T, ?_⟩
    · intro hc_lt
      have h1 := (hlock1_T (fun _ => 1) (fun j hj => ⟨le_rfl, (ht_spec j hj).1, by simpa using hc_lt j hj⟩)).1
      simpa only [one_mul] using h1
    · have h2 := (hlock2_T (fun _ => 1) (fun j hj => ⟨le_rfl, (ht_spec j hj).1⟩)).1
      rw [prodPrefix_const, one_pow, one_mul] at h2
      simpa only [one_mul] using h2
  · -- Part 2: WaveCircuitMinus
    intro hw
    obtain ⟨hbd, hwave, hdvd⟩ := hw
    set t := fun j => ((q - 2) * x j - c) / 2 ^ a j
    have ht_spec : ∀ j < m, 1 ≤ t j ∧ (q - 2) * x j = 2 ^ a j * t j + c := by
      intro j hj
      have hgt := (hbd j hj).2.2.2.2
      have hd := hdvd j hj
      have heq : (q - 2) * x j - c = 2 ^ a j * t j := (Nat.mul_div_cancel' hd).symm
      have ht_pos : 1 ≤ t j := by
        by_contra h0
        have : t j = 0 := by omega
        rw [this, mul_zero] at heq; omega
      exact ⟨ht_pos, by omega⟩
    have haut : ∀ j < m,
        2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c = q ^ a j * t j := by
      intro j hj
      have haj : 1 ≤ a j := (hbd j hj).1
      have hdj : 1 ≤ d j := (hbd j hj).2.1
      have hj1 : (j + 1) % m < m := Nat.mod_lt _ (by omega)
      have ht0 := (ht_spec j hj).2
      have ht1 := (ht_spec ((j + 1) % m) hj1).2
      have hwj := hwave j hj
      have h2ltq : 2 ^ a j < q ^ a j := Nat.pow_lt_pow_left (by omega) (by omega)
      have h2d_pos : 1 ≤ 2 ^ (d j - 1) := Nat.pow_pos (by decide)
      have hpow_d : 2 ^ (a j - 1 + d j) = 2 ^ a j * 2 ^ (d j - 1) := by
        rw [← pow_add, show a j - 1 + d j = a j + (d j - 1) by omega]
      have hrhs_eq : q ^ a j * ((q - 2) * x j) = 2 ^ a j * (q ^ a j * t j) + q ^ a j * c := by
        rw [ht0]; ring
      have hlhs_eq : 2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m)) =
          2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) + 2 ^ (a j - 1 + d j) * c := by
        rw [ht1]
        have h1 : 2 ^ (a j - 1 + d j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) =
            2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) := by
          calc 2 ^ (a j - 1 + d j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m))
              = 2 ^ ((a j - 1 + d j) + a ((j + 1) % m)) * t ((j + 1) % m) := by rw [pow_add]; ring
            _ = 2 ^ (a j + (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) := by
                rw [show a j - 1 + d j + a ((j + 1) % m) = a j + (a ((j + 1) % m) + d j - 1) by omega]
            _ = 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) := by rw [pow_add]; ring
        calc 2 ^ (a j - 1 + d j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m) + c)
            = 2 ^ (a j - 1 + d j) * (2 ^ a ((j + 1) % m) * t ((j + 1) % m)) + 2 ^ (a j - 1 + d j) * c := by ring
          _ = 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) + 2 ^ (a j - 1 + d j) * c := by rw [h1]
      have hsub1 : (q ^ a j - 2 ^ a j) * c + 2 ^ a j * c = q ^ a j * c := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h2ltq)]
      have hsub2 : 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) + 2 ^ a j * c = 2 ^ (a j - 1 + d j) * c := by
        rw [hpow_d]
        calc 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) + 2 ^ a j * c
            = 2 ^ a j * (((2 ^ (d j - 1) - 1) + 1) * c) := by ring
          _ = 2 ^ a j * (2 ^ (d j - 1) * c) := by rw [Nat.sub_add_cancel h2d_pos]
          _ = 2 ^ a j * 2 ^ (d j - 1) * c := by ring
      have hcancel : 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c) =
          2 ^ a j * (q ^ a j * t j) := by
        have hmul_lhs : 2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) + (2 ^ (d j - 1) - 1) * c) =
            2 ^ a j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) + 2 ^ a j * ((2 ^ (d j - 1) - 1) * c) := by ring
        omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hcancel
    have ht_pos_all : 0 < prodPrefix t m := prodPrefix_pos m (fun j hj => by have := (ht_spec j hj).1; omega)
    have hshift_S : qShiftSum (fun j => a ((j + 1) % m) + d j - 1) m = S :=
      wave_automaton_shift_sum hm (fun j hj => (hbd j hj).1) (fun j hj => (hbd j hj).2.1)
    have hS_le_qk : 2 ^ S ≤ q ^ k ∧ ((∃ j < m, 2 ≤ d j) → 2 ^ S < q ^ k) := by
      have hstep_le : ∀ j < m, 2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m) ≤ q ^ a j * t j := by
        intro j hj; have := haut j hj; omega
      constructor
      · have hprod := prodPrefix_le m hstep_le
        rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_pow, prodPrefix_pow,
          prodPrefix_shift_cyclic t hm, hshift_S] at hprod
        exact Nat.le_of_mul_le_mul_right hprod ht_pos_all
      · intro ⟨j0, hj0, hd0⟩
        have hstep_pos : ∀ j < m, 0 < q ^ a j * t j := by
          intro j hj; exact Nat.mul_pos (Nat.pow_pos (by omega)) (by have := (ht_spec j hj).1; omega)
        have hstep_lt : 2 ^ (a ((j0 + 1) % m) + d j0 - 1) * t ((j0 + 1) % m) < q ^ a j0 * t j0 := by
          have h2ge2 : 2 ≤ 2 ^ (d j0 - 1) :=
            le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          have hpos_c : 0 < (2 ^ (d j0 - 1) - 1) * c := Nat.mul_pos (by omega) (by omega)
          have := haut j0 hj0; omega
        have hprod := prodPrefix_lt_of_exists m hstep_le hstep_pos ⟨j0, hj0, hstep_lt⟩
        rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_pow, prodPrefix_pow,
          prodPrefix_shift_cyclic t hm, hshift_S] at hprod
        exact Nat.lt_of_mul_lt_mul_right hprod
    have hlock1_T : ∀ T : ℕ → ℕ, (∀ j < m, 1 ≤ T j ∧ T j ≤ t j) →
        2 ^ k * prodPrefix (fun j => T j * q ^ a j + c) m ≤
          prodPrefix (fun j => T j * 2 ^ a j + c) m * 2 ^ S ∧
        ((∀ j < m, T j = t j) →
          2 ^ k * prodPrefix (fun j => T j * q ^ a j + c) m =
            prodPrefix (fun j => T j * 2 ^ a j + c) m * 2 ^ S) := by
      intro T hT
      have hY_pos : 0 < prodPrefix (fun j => (q - 2) * x j) m :=
        prodPrefix_pos m (fun j hj => Nat.mul_pos (by omega) (by have := (hbd j hj).2.2.1; omega))
      have hstep_both : ∀ j < m,
          (2 ^ a j * (T j * q ^ a j + c)) * ((q - 2) * x j) ≤
            ((T j * 2 ^ a j + c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m)) ∧
          (T j = t j →
            (2 ^ a j * (T j * q ^ a j + c)) * ((q - 2) * x j) =
              ((T j * 2 ^ a j + c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m))) := by
        intro j hj
        have hTle : T j * 2 ^ a j + c ≤ (q - 2) * x j := by
          rw [(ht_spec j hj).2, mul_comm (2 ^ a j)]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hT j hj).2) c
        have hst := lock1_minus_step hq3 (hbd j hj).1 hTle (hwave j hj)
        constructor
        · calc (2 ^ a j * (T j * q ^ a j + c)) * ((q - 2) * x j)
              ≤ (T j * 2 ^ a j + c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m))) := hst.1
            _ = ((T j * 2 ^ a j + c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m)) := by ring
        · intro hTeq
          have hTeq2 : T j * 2 ^ a j + c = (q - 2) * x j := by
            rw [hTeq, mul_comm, (ht_spec j hj).2]
          calc (2 ^ a j * (T j * q ^ a j + c)) * ((q - 2) * x j)
              = (T j * 2 ^ a j + c) * (2 ^ (a j - 1 + d j) * ((q - 2) * x ((j + 1) % m))) := hst.2 hTeq2
            _ = ((T j * 2 ^ a j + c) * 2 ^ (a j - 1 + d j)) * ((q - 2) * x ((j + 1) % m)) := by ring
      constructor
      · have hprod := prodPrefix_le m (fun j hj => (hstep_both j hj).1)
        rw [prodPrefix_mul, prodPrefix_mul,
          prodPrefix_mul (fun j => (T j * 2 ^ a j + c) * 2 ^ (a j - 1 + d j)),
          prodPrefix_mul (fun j => T j * 2 ^ a j + c), prodPrefix_pow, prodPrefix_pow,
          prodPrefix_shift_cyclic (fun j => (q - 2) * x j) hm] at hprod
        exact Nat.le_of_mul_le_mul_right hprod hY_pos
      · intro hTeq_all
        have hprod := prodPrefix_congr m (fun j hj => (hstep_both j hj).2 (hTeq_all j hj))
        rw [prodPrefix_mul, prodPrefix_mul,
          prodPrefix_mul (fun j => (T j * 2 ^ a j + c) * 2 ^ (a j - 1 + d j)),
          prodPrefix_mul (fun j => T j * 2 ^ a j + c), prodPrefix_pow, prodPrefix_pow,
          prodPrefix_shift_cyclic (fun j => (q - 2) * x j) hm] at hprod
        exact Nat.eq_of_mul_eq_mul_right hY_pos hprod
    have hlock2_lo : ∀ T : ℕ → ℕ, (∀ j < m, 1 ≤ T j ∧ T j ≤ t j) →
        prodPrefix (fun j => T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m ≤ prodPrefix T m * 2 ^ S ∧
        ((∀ j < m, T j = t j) →
          prodPrefix (fun j => T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m = prodPrefix T m * 2 ^ S) := by
      intro T hT
      have hstep_both : ∀ j < m,
          (T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) * t j ≤
            (T j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) ∧
          (T j = t j →
            (T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) * t j =
              (T j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m)) := by
        intro j hj
        have haj := haut j hj
        have hmulT : T j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) +
            T j * ((2 ^ (d j - 1) - 1) * c) = T j * (q ^ a j * t j) := by
          rw [← Nat.mul_add, haj]
        constructor
        · by_cases hsub : T j * q ^ a j ≤ (2 ^ (d j - 1) - 1) * c
          · rw [Nat.sub_eq_zero_of_le hsub, zero_mul]; exact Nat.zero_le _
          · have h1 : (T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) * t j +
                ((2 ^ (d j - 1) - 1) * c) * t j = T j * (q ^ a j * t j) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]; ring
            have h2 : T j * ((2 ^ (d j - 1) - 1) * c) ≤ ((2 ^ (d j - 1) - 1) * c) * t j := by
              rw [mul_comm (T j)]; exact Nat.mul_le_mul_left _ (hT j hj).2
            have h3 : (T j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) =
                T j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) := by ring
            omega
        · intro hTeq
          have hge : (2 ^ (d j - 1) - 1) * c ≤ T j * q ^ a j := by
            rw [hTeq, mul_comm (t j)]; omega
          have h1 : (T j * q ^ a j - (2 ^ (d j - 1) - 1) * c) * t j +
              ((2 ^ (d j - 1) - 1) * c) * t j = T j * (q ^ a j * t j) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hge]; ring
          have h2 : T j * ((2 ^ (d j - 1) - 1) * c) = ((2 ^ (d j - 1) - 1) * c) * t j := by
            rw [hTeq]; ring
          have h3 : (T j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) =
              T j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) := by ring
          omega
      constructor
      · have hprod := prodPrefix_le m (fun j hj => (hstep_both j hj).1)
        rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_mul, prodPrefix_pow,
          prodPrefix_shift_cyclic t hm, hshift_S] at hprod
        exact Nat.le_of_mul_le_mul_right hprod ht_pos_all
      · intro hTeq_all
        have hprod := prodPrefix_congr m (fun j hj => (hstep_both j hj).2 (hTeq_all j hj))
        rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_mul, prodPrefix_pow,
          prodPrefix_shift_cyclic t hm, hshift_S] at hprod
        exact Nat.eq_of_mul_eq_mul_right ht_pos_all hprod
    have hlock2_hi : ∀ U : ℕ → ℕ, (∀ j < m, t j ≤ U j) →
        prodPrefix U m * 2 ^ S ≤ prodPrefix (fun j => U j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m ∧
        ((∀ j < m, U j = t j) →
          prodPrefix U m * 2 ^ S = prodPrefix (fun j => U j * q ^ a j - (2 ^ (d j - 1) - 1) * c) m) := by
      intro U hU
      have hstep_both : ∀ j < m,
          (U j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) ≤
            (U j * q ^ a j - (2 ^ (d j - 1) - 1) * c) * t j ∧
          (U j = t j →
            (U j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) =
              (U j * q ^ a j - (2 ^ (d j - 1) - 1) * c) * t j) := by
        intro j hj
        have haj := haut j hj
        have hge : (2 ^ (d j - 1) - 1) * c ≤ U j * q ^ a j := by
          have h1 : q ^ a j * t j ≤ q ^ a j * U j := Nat.mul_le_mul_left _ (hU j hj)
          have h2 : q ^ a j * U j = U j * q ^ a j := by ring
          omega
        have hmulU : U j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) +
            U j * ((2 ^ (d j - 1) - 1) * c) = U j * (q ^ a j * t j) := by
          rw [← Nat.mul_add, haj]
        have h1 : (U j * q ^ a j - (2 ^ (d j - 1) - 1) * c) * t j +
            ((2 ^ (d j - 1) - 1) * c) * t j = U j * (q ^ a j * t j) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hge]; ring
        have h3 : (U j * 2 ^ (a ((j + 1) % m) + d j - 1)) * t ((j + 1) % m) =
            U j * (2 ^ (a ((j + 1) % m) + d j - 1) * t ((j + 1) % m)) := by ring
        constructor
        · have h2 : ((2 ^ (d j - 1) - 1) * c) * t j ≤ U j * ((2 ^ (d j - 1) - 1) * c) := by
            rw [mul_comm (U j)]; exact Nat.mul_le_mul_left _ (hU j hj)
          omega
        · intro hUeq
          have h2 : ((2 ^ (d j - 1) - 1) * c) * t j = U j * ((2 ^ (d j - 1) - 1) * c) := by
            rw [hUeq]; ring
          omega
      constructor
      · have hprod := prodPrefix_le m (fun j hj => (hstep_both j hj).1)
        rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_mul, prodPrefix_pow,
          prodPrefix_shift_cyclic t hm, hshift_S] at hprod
        exact Nat.le_of_mul_le_mul_right hprod ht_pos_all
      · intro hUeq_all
        have hprod := prodPrefix_congr m (fun j hj => (hstep_both j hj).2 (hUeq_all j hj))
        rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_mul, prodPrefix_pow,
          prodPrefix_shift_cyclic t hm, hshift_S] at hprod
        exact Nat.eq_of_mul_eq_mul_right ht_pos_all hprod
    exact ⟨fun j hj => ⟨(ht_spec j hj).1, (ht_spec j hj).2, haut j hj⟩, hS_le_qk, hlock1_T, hlock2_lo, hlock2_hi⟩

/-! ## §2. Direct `CyclePlusChain` Wave Bridge, General-Shift Extra-Descent `E ≥ 0` Product Lock, & Heterogeneous `A_min` Lock -/

/-- **Theorem 2 (Direct `CyclePlusChain` Wave Bridge, General-Shift Extra-Descent `E ≥ 0` Product
Lock, & Heterogeneous All-`m`, All-`A_min` Super-Exponential Proximity)**:
1. **Direct `CyclePlusChain` → Wave Equation & Carry-Lift Bridge (`∀ q ≥ 3` odd, `∀ c ≥ 1` odd)**:
   Any `a - 1` consecutive `v = 1` steps starting at `r < k` followed by `1` step `v ((r + a - 1) % k) = d`
   satisfies `2 ^ (a - 1 + d) * ((q - 2) * x ((r + a) % k)) = q ^ a * ((q - 2) * x r) + (q ^ a - 2 ^ a) * c`
   AND `2 ^ a ∣ ((q - 2) * x r + c)`!
2. **General-Shift `E ≥ 0` Extra-Descent Product Lock (NO `m`-Circuit Restriction!)**:
   For ANY general-shift cycle split into `m` valley waves `(a_j, d_j)` with transitions to next states
   and `E` extra descent steps (with `∀ i, V ≤ x_extra i`, `1 ≤ V`, `k = ∑ a_j + E`, `S = ∑(a_j - 1 + d_j) + ∑ v_extra`):
   `V ^ E * prodPrefix (fun j => 2 ^ a j - c) m * 2 ^ S ≤ 2 ^ (k - E) * (q * V + c) ^ E * prodPrefix (fun j => q ^ a j - c) m`!
3. **Heterogeneous All-`m`, All-`A_min` Product Lock (`∀ m ≥ 1, ∀ A_min ≥ 1`, ARBITRARY `(a_0..a_{m-1})` with `∀ j < m, A_min ≤ a j`, `c = 1`)**:
   - `(2 ^ A_min - 1) ^ m * 2 ^ S ≤ 2 ^ (m * A_min) * prodPrefix (fun j => q ^ a j - 1) m`,
   - `(2 ^ A_min - 1) ^ m * 2 ^ S < 2 ^ (m * A_min) * q ^ k`,
   - Zero-sieve `3x + 1` depth-`1` strip kills (`2 * 3 ^ k < 2 ^ S` IMPOSSIBLE for ALL heterogeneous
     `(a_0..a_{m-1})` with `(A_min = 2, m ≤ 2)`, `(A_min = 3, m ≤ 5)`, `(A_min = 4, m ≤ 10)`, `(A_min = 5, m ≤ 21)`!)! -/
theorem universal_general_shift_wave_bridge_extra_descent_product_lock_and_heterogeneous_amin_proximity
    {q c : ℕ} (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hcodd : c % 2 = 1) (hc : 1 ≤ c) :
    -- 1. Direct CyclePlusChain -> Wave Equation & Carry-Lift Bridge
    (∀ {k r a d : ℕ} {x v : ℕ → ℕ}, 1 ≤ k → r < k → 1 ≤ a →
      CyclePlusChain q c x v k → x k = x 0 →
      (∀ t < a - 1, v ((r + t) % k) = 1) → v ((r + (a - 1)) % k) = d →
      2 ^ (a - 1 + d) * ((q - 2) * x ((r + a) % k)) =
        q ^ a * ((q - 2) * x r) + (q ^ a - 2 ^ a) * c ∧
      2 ^ a ∣ ((q - 2) * x r + c)) ∧
    -- 2. General-Shift E >= 0 Extra-Descent Product Super-Exponential Lock (arbitrary B_j >= 1!)
    (∀ {m E V : ℕ} {xw xw_next xe xe_next a d ve : ℕ → ℕ},
      1 ≤ m → 1 ≤ V →
      (∀ j < m, 1 ≤ a j ∧ c < 2 ^ a j ∧ 1 ≤ xw j ∧
        2 ^ (a j - 1 + d j) * ((q - 2) * xw_next j) = q ^ a j * ((q - 2) * xw j) + (q ^ a j - 2 ^ a j) * c ∧
        2 ^ a j ∣ ((q - 2) * xw j + c)) →
      (∀ i < E, V ≤ xe i ∧ 2 ^ ve i * xe_next i = q * xe i + c) →
      prodPrefix xw_next m * prodPrefix xe_next E = prodPrefix xw m * prodPrefix xe E →
      let k := waveTotalK a m + E
      let S := waveTotalS a d m + qShiftSum ve E
      V ^ E * prodPrefix (fun j => 2 ^ a j - c) m * 2 ^ S ≤
        2 ^ (k - E) * (q * V + c) ^ E * prodPrefix (fun j => q ^ a j - c) m) ∧
    -- 3. Heterogeneous All-m, All-A_min Product Lock (c = 1, arbitrary (a_0..a_{m-1})!)
    (c = 1 → ∀ {m Amin : ℕ} {x a d : ℕ → ℕ}, 1 ≤ m → 1 ≤ Amin →
      WaveCircuitPlus q 1 m x a d → (∀ j < m, Amin ≤ a j) →
      let k := waveTotalK a m
      let S := waveTotalS a d m
      (2 ^ Amin - 1) ^ m * 2 ^ S ≤ 2 ^ (m * Amin) * prodPrefix (fun j => q ^ a j - 1) m ∧
      (2 ^ Amin - 1) ^ m * 2 ^ S < 2 ^ (m * Amin) * q ^ k ∧
      (q = 3 → 2 * 3 ^ k < 2 ^ S →
        (Amin = 2 → 3 ≤ m) ∧ (Amin = 3 → 6 ≤ m) ∧ (Amin = 4 → 11 ≤ m) ∧ (Amin = 5 → 22 ≤ m))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Direct CyclePlusChain wave bridge
    intro k r a d x v hk hr ha1 hch hcyc hrun hd
    have hlift := (universal_all_m_valley_carry_lift_global_minimum_valley_rigidity_and_min_ascent_lock
      hqodd hcodd hk hch hcyc).1 r (a - 1) 1 hr (by decide) (by omega) hrun
    have hpow1 : 2 ^ 1 = 2 := by decide
    have hmul1 : 1 * (a - 1) = a - 1 := one_mul _
    have heq_a : 2 ^ (a - 1) * ((q - 2) * x ((r + (a - 1)) % k) + c) =
        q ^ (a - 1) * ((q - 2) * x r + c) := by
      have h := hlift.1; rwa [hpow1, hmul1] at h
    have hdvd_a : 2 ^ a ∣ ((q - 2) * x r + c) := by
      have h := hlift.2.1; rwa [hpow1, hmul1, show a - 1 + 1 = a by omega] at h
    set j := (r + (a - 1)) % k
    have hj : j < k := Nat.mod_lt _ (by omega)
    have hstep := (hch.2 j hj).2
    rw [hd] at hstep
    have hnext_idx : (r + a) % k = (j + 1) % k := by
      dsimp only [j]
      rw [show r + a = (r + (a - 1)) + 1 by omega,
        Nat.add_mod ((r + (a - 1)) % k) 1 k, Nat.mod_mod, ← Nat.add_mod]
    have hxnext : x ((j + 1) % k) = x (j + 1) := by
      by_cases hjl : j + 1 = k
      · rw [hjl, Nat.mod_self, hcyc]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [hnext_idx, hxnext]
    have h2ltq : 2 ^ a < q ^ a := Nat.pow_lt_pow_left (by omega) (by omega)
    have hqa : q ^ a = q * q ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    have hsub_add : (q ^ a - 2 ^ a) * c + 2 ^ a * c = q ^ a * c := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h2ltq)]
    have hq_sub : q - 2 + 2 = q := by omega
    have hpure : 2 ^ (a - 1 + d) * ((q - 2) * x (j + 1)) + 2 ^ a * c + q * (2 ^ (a - 1) * c) =
        q ^ a * ((q - 2) * x r) + q ^ a * c + q * (2 ^ (a - 1) * c) := by
      calc 2 ^ (a - 1 + d) * ((q - 2) * x (j + 1)) + 2 ^ a * c + q * (2 ^ (a - 1) * c)
          = 2 ^ (a - 1) * ((q - 2) * (2 ^ d * x (j + 1))) + 2 ^ a * c + q * (2 ^ (a - 1) * c) := by
              rw [pow_add]; ring
        _ = 2 ^ (a - 1) * ((q - 2) * (q * x j + c)) + 2 ^ (a - 1) * (2 * c) + q * (2 ^ (a - 1) * c) := by
              rw [hstep, h2a]; ring
        _ = q * (2 ^ (a - 1) * ((q - 2) * x j + c)) + 2 ^ (a - 1) * ((q - 2 + 2) * c) := by ring
        _ = q * (q ^ (a - 1) * ((q - 2) * x r + c)) + 2 ^ (a - 1) * (q * c) := by rw [heq_a, hq_sub]
        _ = q ^ a * ((q - 2) * x r) + q ^ a * c + q * (2 ^ (a - 1) * c) := by rw [hqa]; ring
    exact ⟨by omega, hdvd_a⟩
  · -- Part 2: General-shift E >= 0 extra-descent product lock
    intro m E V xw xw_next xe xe_next a d ve hm hV hw he hbal
    dsimp only
    rw [Nat.add_sub_cancel]
    have hwave_step : ∀ j < m,
        ((2 ^ a j - c) * 2 ^ (a j - 1 + d j)) * xw_next j ≤
          (2 ^ a j * (q ^ a j - c)) * xw j := by
      intro j hj
      obtain ⟨haj, hcj, hxj, hwj, hdvdj⟩ := hw j hj
      set tj := ((q - 2) * xw j + c) / 2 ^ a j
      have hteq : (q - 2) * xw j + c = 2 ^ a j * tj := (Nat.mul_div_cancel' hdvdj).symm
      have ht_pos : 1 ≤ tj := by
        have hpos_sum : 0 < (q - 2) * xw j + c := by omega
        by_contra h0
        have htz : tj = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
        rw [htz, mul_zero] at hteq
        omega
      have h1le : 1 * 2 ^ a j ≤ (q - 2) * xw j + c := by
        rw [one_mul, hteq]; exact Nat.le_mul_of_pos_right _ ht_pos
      have hst := (lock1_plus_step (T := 1) hq3 haj (by simpa using hcj) h1le).1
      simp only [one_mul] at hst
      have hq2_le : (q - 2) * (((2 ^ a j - c) * 2 ^ (a j - 1 + d j)) * xw_next j) ≤
          (q - 2) * ((2 ^ a j * (q ^ a j - c)) * xw j) := by
        calc (q - 2) * (((2 ^ a j - c) * 2 ^ (a j - 1 + d j)) * xw_next j)
            = (2 ^ a j - c) * (2 ^ (a j - 1 + d j) * ((q - 2) * xw_next j)) := by ring
          _ = (2 ^ a j - c) * (q ^ a j * ((q - 2) * xw j) + (q ^ a j - 2 ^ a j) * c) := by rw [hwj]
          _ ≤ 2 ^ a j * (q ^ a j - c) * ((q - 2) * xw j) := hst
          _ = (q - 2) * ((2 ^ a j * (q ^ a j - c)) * xw j) := by ring
      exact Nat.le_of_mul_le_mul_left hq2_le (by omega)
    have hextra_step : ∀ i < E, (V * 2 ^ ve i) * xe_next i ≤ (q * V + c) * xe i := by
      intro i hi
      obtain ⟨hVi, hstep⟩ := he i hi
      calc (V * 2 ^ ve i) * xe_next i
          = V * (2 ^ ve i * xe_next i) := by ring
        _ = V * (q * xe i + c) := by rw [hstep]
        _ = q * V * xe i + c * V := by ring
        _ ≤ q * V * xe i + c * xe i := Nat.add_le_add_left (Nat.mul_le_mul_left c hVi) _
        _ = (q * V + c) * xe i := by ring
    have hpw := prodPrefix_le m hwave_step
    rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_mul, prodPrefix_mul,
      prodPrefix_pow, prodPrefix_pow] at hpw
    have hpe := prodPrefix_le E hextra_step
    rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_mul, prodPrefix_const, prodPrefix_const,
      prodPrefix_pow] at hpe
    have hmul := Nat.mul_le_mul hpw hpe
    have hpos_x : 0 < prodPrefix xw m * prodPrefix xe E :=
      Nat.mul_pos
        (prodPrefix_pos m (fun j hj => by have := (hw j hj).2.2.1; omega))
        (prodPrefix_pos E (fun i hi => by have := (he i hi).1; omega))
    have hclean :
        (V ^ E * prodPrefix (fun j => 2 ^ a j - c) m * 2 ^ (waveTotalS a d m + qShiftSum ve E)) *
          (prodPrefix xw m * prodPrefix xe E) ≤
        (2 ^ waveTotalK a m * (q * V + c) ^ E * prodPrefix (fun j => q ^ a j - c) m) *
          (prodPrefix xw m * prodPrefix xe E) := by
      calc (V ^ E * prodPrefix (fun j => 2 ^ a j - c) m * 2 ^ (waveTotalS a d m + qShiftSum ve E)) *
            (prodPrefix xw m * prodPrefix xe E)
          = (V ^ E * prodPrefix (fun j => 2 ^ a j - c) m * 2 ^ (waveTotalS a d m + qShiftSum ve E)) *
            (prodPrefix xw_next m * prodPrefix xe_next E) := by rw [hbal]
        _ = (prodPrefix (fun j => 2 ^ a j - c) m * 2 ^ waveTotalS a d m * prodPrefix xw_next m) *
            (V ^ E * 2 ^ qShiftSum ve E * prodPrefix xe_next E) := by rw [pow_add]; ring
        _ ≤ (2 ^ waveTotalK a m * prodPrefix (fun j => q ^ a j - c) m * prodPrefix xw m) *
            ((q * V + c) ^ E * prodPrefix xe E) := hmul
        _ = (2 ^ waveTotalK a m * (q * V + c) ^ E * prodPrefix (fun j => q ^ a j - c) m) *
            (prodPrefix xw m * prodPrefix xe E) := by ring
    exact Nat.le_of_mul_le_mul_right hclean hpos_x
  · -- Part 3: Heterogeneous all-m, all-A_min product lock (c = 1)
    intro hc1 m Amin x a d hm hAmin hw hgeA
    subst hc1
    dsimp only
    set k := waveTotalK a m
    set S := waveTotalS a d m
    have hmi2b := (universal_all_m_all_odd_q_carry_lift_automaton_and_dual_t_lifted_product_locks
      hq3 (by decide) hm).1 hw
    have hlock1 := hmi2b.2.2.2.1 (fun j hj => by
      have haj : 1 ≤ a j := (hw.1 j hj).1
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ a j := Nat.pow_le_pow_right (by decide) haj)
    -- Step 1: For every j < m, (2^Amin - 1) * 2^(a j) ≤ 2^Amin * (2^(a j) - 1)!
    have hmono_j : ∀ j < m, (2 ^ Amin - 1) * 2 ^ a j ≤ 2 ^ Amin * (2 ^ a j - 1) := by
      intro j hj
      have hpow : 2 ^ Amin ≤ 2 ^ a j := Nat.pow_le_pow_right (by decide) (hgeA j hj)
      have hposA : 1 ≤ 2 ^ Amin := Nat.pow_pos (by decide)
      have hposaj : 1 ≤ 2 ^ a j := Nat.pow_pos (by decide)
      have h1 : (2 ^ Amin - 1) * 2 ^ a j + 2 ^ a j = 2 ^ Amin * 2 ^ a j := by
        calc (2 ^ Amin - 1) * 2 ^ a j + 2 ^ a j
            = ((2 ^ Amin - 1) + 1) * 2 ^ a j := by ring
          _ = 2 ^ Amin * 2 ^ a j := by rw [show 2 ^ Amin - 1 + 1 = 2 ^ Amin by omega]
      have h2 : 2 ^ Amin * (2 ^ a j - 1) + 2 ^ Amin = 2 ^ Amin * 2 ^ a j := by
        calc 2 ^ Amin * (2 ^ a j - 1) + 2 ^ Amin
            = 2 ^ Amin * ((2 ^ a j - 1) + 1) := by ring
          _ = 2 ^ Amin * 2 ^ a j := by rw [show 2 ^ a j - 1 + 1 = 2 ^ a j by omega]
      omega
    have hprod_mono := prodPrefix_le m hmono_j
    rw [prodPrefix_mul, prodPrefix_mul, prodPrefix_const, prodPrefix_const, prodPrefix_pow] at hprod_mono
    have hhet_le : (2 ^ Amin - 1) ^ m * 2 ^ S ≤
        2 ^ (m * Amin) * prodPrefix (fun j => q ^ a j - 1) m := by
      have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hmul : 2 ^ k * ((2 ^ Amin - 1) ^ m * 2 ^ S) ≤
          2 ^ k * (2 ^ (m * Amin) * prodPrefix (fun j => q ^ a j - 1) m) := by
        calc 2 ^ k * ((2 ^ Amin - 1) ^ m * 2 ^ S)
            = ((2 ^ Amin - 1) ^ m * 2 ^ k) * 2 ^ S := by ring
          _ ≤ ((2 ^ Amin) ^ m * prodPrefix (fun j => 2 ^ a j - 1) m) * 2 ^ S :=
              Nat.mul_le_mul_right _ hprod_mono
          _ = (2 ^ Amin) ^ m * (prodPrefix (fun j => 2 ^ a j - 1) m * 2 ^ S) := by ring
          _ ≤ (2 ^ Amin) ^ m * (2 ^ k * prodPrefix (fun j => q ^ a j - 1) m) :=
              Nat.mul_le_mul_left _ hlock1
          _ = 2 ^ k * (2 ^ (m * Amin) * prodPrefix (fun j => q ^ a j - 1) m) := by
              rw [← pow_mul, mul_comm Amin m]; ring
      exact Nat.le_of_mul_le_mul_left hmul h2k_pos
    have hprod_lt : prodPrefix (fun j => q ^ a j - 1) m < q ^ k := by
      have hlt := prodPrefix_lt_of_exists (f := fun j => q ^ a j - 1) (g := fun j => q ^ a j) m
        (fun j _ => Nat.sub_le _ _)
        (fun j _ => Nat.pow_pos (by omega))
        ⟨0, hm, by have : 1 ≤ q ^ a 0 := Nat.pow_pos (by omega); omega⟩
      rwa [prodPrefix_pow] at hlt
    have hhet_lt : (2 ^ Amin - 1) ^ m * 2 ^ S < 2 ^ (m * Amin) * q ^ k :=
      lt_of_le_of_lt hhet_le (Nat.mul_lt_mul_of_pos_left hprod_lt (Nat.pow_pos (by decide)))
    refine ⟨hhet_le, hhet_lt, ?_⟩
    intro hq3eq hstrip
    subst hq3eq
    -- Under 2 * 3^k < 2^S, (2^Amin - 1)^m * (2 * 3^k) < 2^(m * Amin) * 3^k => 2 * (2^Amin - 1)^m < (2^Amin)^m!
    have hratio : 2 * (2 ^ Amin - 1) ^ m < (2 ^ Amin) ^ m := by
      have h2A_pos : 0 < (2 ^ Amin - 1) ^ m := by
        have : 2 ≤ 2 ^ Amin := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hAmin)
        exact Nat.pow_pos (by omega)
      have h1 : 2 * (2 ^ Amin - 1) ^ m * 3 ^ k < (2 ^ Amin) ^ m * 3 ^ k := by
        calc 2 * (2 ^ Amin - 1) ^ m * 3 ^ k
            = (2 ^ Amin - 1) ^ m * (2 * 3 ^ k) := by ring
          _ < (2 ^ Amin - 1) ^ m * 2 ^ S := Nat.mul_lt_mul_of_pos_left hstrip h2A_pos
          _ < 2 ^ (m * Amin) * 3 ^ k := hhet_lt
          _ = (2 ^ Amin) ^ m * 3 ^ k := by rw [← pow_mul, mul_comm Amin m]
      exact Nat.lt_of_mul_lt_mul_right h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hA; subst hA
      by_contra hlt
      have hcases : m = 1 ∨ m = 2 := by omega
      rcases hcases with rfl | rfl <;> revert hratio <;> decide
    · intro hA; subst hA
      by_contra hlt
      have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> revert hratio <;> decide
    · intro hA; subst hA
      by_contra hlt
      have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hratio <;> decide
    · intro hA; subst hA
      by_contra hlt
      -- For A = 5, 2 * 31^m >= 32^m for all 1 <= m <= 21! Check via decidable range!
      have hchk : ∀ n ≤ 21, 1 ≤ n → 32 ^ n ≤ 2 * 31 ^ n := by decide
      have hle := hchk m (by omega) hm
      have h31 : (2 ^ 5 - 1 : ℕ) = 31 := by decide
      have h32 : (2 ^ 5 : ℕ) = 32 := by decide
      rw [h31, h32] at hratio
      omega

/-! ## §3. Exact `m = 2` Carry-Lift Closed Form & Divisibility Obstruction (`BOTH q x ± c`) -/

/-- **Theorem 3 (Universal Exact `m = 2` Carry-Lift Closed Form & Divisibility Obstruction across
ALL Odd `q ≥ 3`, ALL Odd `c ≥ 1`, BOTH `q x + c` & `q x - c`)**:
For ANY `2`-wave circuit `(a₀, d₀), (a₁, d₁)` (`k = a₀ + a₁`, `S = a₀ + a₁ - 2 + d₀ + d₁`):
1. **`q x + c` (`WaveCircuitPlus q c 2 x a d`)**:
   - `(2 ^ S - q ^ k) * t₀ = c * (2 ^ (a₁ + d₀ - 1) * (2 ^ (d₁ - 1) - 1) + q ^ a₁ * (2 ^ (d₀ - 1) - 1))`,
   - `(2 ^ S - q ^ k) * t₁ = c * (2 ^ (a₀ + d₁ - 1) * (2 ^ (d₀ - 1) - 1) + q ^ a₀ * (2 ^ (d₁ - 1) - 1))`,
   - Exact `[MI2B]` algebraic equivalence:
     `2 ^ (a₁ + d₀ - 1) * (2 ^ (d₁ - 1) - 1) + q ^ a₁ * (2 ^ (d₀ - 1) - 1) + q ^ a₁ = 2 ^ (S - a₀) + 2 ^ (d₀ - 1) * (q ^ a₁ - 2 ^ a₁)`,
   - Exact divisibility `(2 ^ S - q ^ k) ∣ c * (2 ^ (a₁ + d₀ - 1) * (2 ^ (d₁ - 1) - 1) + q ^ a₁ * (2 ^ (d₀ - 1) - 1))`
     AND `(2 ^ S - q ^ k) ∣ c * (2 ^ (a₀ + d₁ - 1) * (2 ^ (d₀ - 1) - 1) + q ^ a₀ * (2 ^ (d₁ - 1) - 1))`!
2. **`q x - c` (`WaveCircuitMinus q c 2 x a d`)**:
   - `(q ^ k - 2 ^ S) * t₀ = c * (2 ^ (a₁ + d₀ - 1) * (2 ^ (d₁ - 1) - 1) + q ^ a₁ * (2 ^ (d₀ - 1) - 1))`,
   - `(q ^ k - 2 ^ S) * t₁ = c * (2 ^ (a₀ + d₁ - 1) * (2 ^ (d₀ - 1) - 1) + q ^ a₀ * (2 ^ (d₁ - 1) - 1))`,
   - Exact divisibility `(q ^ k - 2 ^ S) ∣ c * (...)` for BOTH `t₀` and `t₁`! -/
theorem universal_exact_two_wave_carry_lift_closed_form_and_divisibility_obstruction
    {q c : ℕ} {x a d : ℕ → ℕ}
    (hq3 : 3 ≤ q) (hc : 1 ≤ c) :
    let a₀ := a 0; let a₁ := a 1
    let d₀ := d 0; let d₁ := d 1
    let k := a₀ + a₁
    let S := (a₀ - 1 + d₀) + (a₁ - 1 + d₁)
    let N₀ := 2 ^ (a₁ + d₀ - 1) * (2 ^ (d₁ - 1) - 1) + q ^ a₁ * (2 ^ (d₀ - 1) - 1)
    let N₁ := 2 ^ (a₀ + d₁ - 1) * (2 ^ (d₀ - 1) - 1) + q ^ a₀ * (2 ^ (d₁ - 1) - 1)
    (WaveCircuitPlus q c 2 x a d →
      let t₀ := ((q - 2) * x 0 + c) / 2 ^ a₀
      let t₁ := ((q - 2) * x 1 + c) / 2 ^ a₁
      (2 ^ S - q ^ k) * t₀ = c * N₀ ∧
      (2 ^ S - q ^ k) * t₁ = c * N₁ ∧
      N₀ + q ^ a₁ = 2 ^ (S - a₀) + 2 ^ (d₀ - 1) * (q ^ a₁ - 2 ^ a₁) ∧
      (2 ^ S - q ^ k) ∣ c * N₀ ∧ (2 ^ S - q ^ k) ∣ c * N₁) ∧
    (WaveCircuitMinus q c 2 x a d →
      let t₀ := ((q - 2) * x 0 - c) / 2 ^ a₀
      let t₁ := ((q - 2) * x 1 - c) / 2 ^ a₁
      (q ^ k - 2 ^ S) * t₀ = c * N₀ ∧
      (q ^ k - 2 ^ S) * t₁ = c * N₁ ∧
      (q ^ k - 2 ^ S) ∣ c * N₀ ∧ (q ^ k - 2 ^ S) ∣ c * N₁) := by
  dsimp only
  set a₀ := a 0; set a₁ := a 1; set d₀ := d 0; set d₁ := d 1
  set k := a₀ + a₁; set S := (a₀ - 1 + d₀) + (a₁ - 1 + d₁)
  set N₀ := 2 ^ (a₁ + d₀ - 1) * (2 ^ (d₁ - 1) - 1) + q ^ a₁ * (2 ^ (d₀ - 1) - 1)
  set N₁ := 2 ^ (a₀ + d₁ - 1) * (2 ^ (d₀ - 1) - 1) + q ^ a₀ * (2 ^ (d₁ - 1) - 1)
  have hk_eq : waveTotalK a 2 = k := by simp [waveTotalK, qShiftSum, a₀, a₁, k]
  have hS_eq : waveTotalS a d 2 = S := by simp [waveTotalS, qShiftSum, a₀, a₁, d₀, d₁, S]
  constructor
  · intro hw
    have ha0 : 1 ≤ a₀ := (hw.1 0 (by decide)).1
    have hd0 : 1 ≤ d₀ := (hw.1 0 (by decide)).2.1
    have ha1 : 1 ≤ a₁ := (hw.1 1 (by decide)).1
    have hd1 : 1 ≤ d₁ := (hw.1 1 (by decide)).2.1
    have hthm := (universal_all_m_all_odd_q_carry_lift_automaton_and_dual_t_lifted_product_locks
      hq3 hc (by decide : 1 ≤ 2)).1 hw
    set t₀ := ((q - 2) * x 0 + c) / 2 ^ a₀
    set t₁ := ((q - 2) * x 1 + c) / 2 ^ a₁
    have heq0 : 2 ^ (a₁ + d₀ - 1) * t₁ = q ^ a₀ * t₀ + (2 ^ (d₀ - 1) - 1) * c := (hthm.1 0 (by decide)).2.2
    have heq1 : 2 ^ (a₀ + d₁ - 1) * t₀ = q ^ a₁ * t₁ + (2 ^ (d₁ - 1) - 1) * c := (hthm.1 1 (by decide)).2.2
    have hpowS : 2 ^ (a₁ + d₀ - 1) * 2 ^ (a₀ + d₁ - 1) = 2 ^ S := by
      rw [← pow_add, show a₁ + d₀ - 1 + (a₀ + d₁ - 1) = S by omega]
    have hpowk : q ^ a₁ * q ^ a₀ = q ^ k := by rw [← pow_add, show a₁ + a₀ = k by omega]
    have hadd0 : 2 ^ S * t₀ = q ^ k * t₀ + c * N₀ := by
      calc 2 ^ S * t₀
          = 2 ^ (a₁ + d₀ - 1) * (2 ^ (a₀ + d₁ - 1) * t₀) := by rw [← mul_assoc, hpowS]
        _ = 2 ^ (a₁ + d₀ - 1) * (q ^ a₁ * t₁ + (2 ^ (d₁ - 1) - 1) * c) := by rw [heq1]
        _ = q ^ a₁ * (2 ^ (a₁ + d₀ - 1) * t₁) + 2 ^ (a₁ + d₀ - 1) * ((2 ^ (d₁ - 1) - 1) * c) := by ring
        _ = q ^ a₁ * (q ^ a₀ * t₀ + (2 ^ (d₀ - 1) - 1) * c) +
              2 ^ (a₁ + d₀ - 1) * ((2 ^ (d₁ - 1) - 1) * c) := by rw [heq0]
        _ = (q ^ a₁ * q ^ a₀) * t₀ + c * N₀ := by dsimp only [N₀]; ring
        _ = q ^ k * t₀ + c * N₀ := by rw [hpowk]
    have hadd1 : 2 ^ S * t₁ = q ^ k * t₁ + c * N₁ := by
      calc 2 ^ S * t₁
          = 2 ^ (a₀ + d₁ - 1) * (2 ^ (a₁ + d₀ - 1) * t₁) := by rw [← mul_assoc, mul_comm (2 ^ (a₀ + d₁ - 1)), hpowS]
        _ = 2 ^ (a₀ + d₁ - 1) * (q ^ a₀ * t₀ + (2 ^ (d₀ - 1) - 1) * c) := by rw [heq0]
        _ = q ^ a₀ * (2 ^ (a₀ + d₁ - 1) * t₀) + 2 ^ (a₀ + d₁ - 1) * ((2 ^ (d₀ - 1) - 1) * c) := by ring
        _ = q ^ a₀ * (q ^ a₁ * t₁ + (2 ^ (d₁ - 1) - 1) * c) +
              2 ^ (a₀ + d₁ - 1) * ((2 ^ (d₀ - 1) - 1) * c) := by rw [heq1]
        _ = (q ^ a₁ * q ^ a₀) * t₁ + c * N₁ := by dsimp only [N₁]; ring
        _ = q ^ k * t₁ + c * N₁ := by rw [hpowk]
    have hle_qk : q ^ k ≤ 2 ^ S := by
      have ht0_pos : 0 < t₀ := by
        have h1 : 1 ≤ t₀ := (hthm.1 0 (by decide)).1
        omega
      exact Nat.le_of_mul_le_mul_right (by omega : q ^ k * t₀ ≤ 2 ^ S * t₀) ht0_pos
    have hclosed0 : (2 ^ S - q ^ k) * t₀ = c * N₀ := by
      have hsub : (2 ^ S - q ^ k) * t₀ + q ^ k * t₀ = 2 ^ S * t₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle_qk]
      omega
    have hclosed1 : (2 ^ S - q ^ k) * t₁ = c * N₁ := by
      have hsub : (2 ^ S - q ^ k) * t₁ + q ^ k * t₁ = 2 ^ S * t₁ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle_qk]
      omega
    have hmi2b_alg : N₀ + q ^ a₁ = 2 ^ (S - a₀) + 2 ^ (d₀ - 1) * (q ^ a₁ - 2 ^ a₁) := by
      have h2ltq : 2 ^ a₁ < q ^ a₁ := Nat.pow_lt_pow_left (by omega) (by omega)
      have h2d0 : 1 ≤ 2 ^ (d₀ - 1) := Nat.pow_pos (by decide)
      have h2d1 : 1 ≤ 2 ^ (d₁ - 1) := Nat.pow_pos (by decide)
      have h1 : 2 ^ (a₁ + d₀ - 1) * (2 ^ (d₁ - 1) - 1) + 2 ^ (a₁ + d₀ - 1) = 2 ^ (S - a₀) := by
        calc 2 ^ (a₁ + d₀ - 1) * (2 ^ (d₁ - 1) - 1) + 2 ^ (a₁ + d₀ - 1)
            = 2 ^ (a₁ + d₀ - 1) * ((2 ^ (d₁ - 1) - 1) + 1) := by ring
          _ = 2 ^ (a₁ + d₀ - 1) * 2 ^ (d₁ - 1) := by rw [Nat.sub_add_cancel h2d1]
          _ = 2 ^ (a₁ + d₀ - 1 + (d₁ - 1)) := by rw [← pow_add]
          _ = 2 ^ (S - a₀) := by rw [show a₁ + d₀ - 1 + (d₁ - 1) = S - a₀ by omega]
      have h2 : q ^ a₁ * (2 ^ (d₀ - 1) - 1) + q ^ a₁ = 2 ^ (d₀ - 1) * q ^ a₁ := by
        calc q ^ a₁ * (2 ^ (d₀ - 1) - 1) + q ^ a₁
            = q ^ a₁ * ((2 ^ (d₀ - 1) - 1) + 1) := by ring
          _ = q ^ a₁ * 2 ^ (d₀ - 1) := by rw [Nat.sub_add_cancel h2d0]
          _ = 2 ^ (d₀ - 1) * q ^ a₁ := by ring
      have h3 : 2 ^ (d₀ - 1) * (q ^ a₁ - 2 ^ a₁) + 2 ^ (a₁ + d₀ - 1) = 2 ^ (d₀ - 1) * q ^ a₁ := by
        have hpow : 2 ^ (d₀ - 1) * 2 ^ a₁ = 2 ^ (a₁ + d₀ - 1) := by
          rw [← pow_add, show d₀ - 1 + a₁ = a₁ + d₀ - 1 by omega]
        calc 2 ^ (d₀ - 1) * (q ^ a₁ - 2 ^ a₁) + 2 ^ (a₁ + d₀ - 1)
            = 2 ^ (d₀ - 1) * (q ^ a₁ - 2 ^ a₁) + 2 ^ (d₀ - 1) * 2 ^ a₁ := by rw [hpow]
          _ = 2 ^ (d₀ - 1) * ((q ^ a₁ - 2 ^ a₁) + 2 ^ a₁) := by ring
          _ = 2 ^ (d₀ - 1) * q ^ a₁ := by rw [Nat.sub_add_cancel (le_of_lt h2ltq)]
      dsimp only [N₀]; omega
    exact ⟨hclosed0, hclosed1, hmi2b_alg, ⟨t₀, hclosed0.symm⟩, ⟨t₁, hclosed1.symm⟩⟩
  · intro hw
    have ha0 : 1 ≤ a₀ := (hw.1 0 (by decide)).1
    have hd0 : 1 ≤ d₀ := (hw.1 0 (by decide)).2.1
    have ha1 : 1 ≤ a₁ := (hw.1 1 (by decide)).1
    have hd1 : 1 ≤ d₁ := (hw.1 1 (by decide)).2.1
    have hthm := (universal_all_m_all_odd_q_carry_lift_automaton_and_dual_t_lifted_product_locks
      hq3 hc (by decide : 1 ≤ 2)).2 hw
    set t₀ := ((q - 2) * x 0 - c) / 2 ^ a₀
    set t₁ := ((q - 2) * x 1 - c) / 2 ^ a₁
    have heq0 : 2 ^ (a₁ + d₀ - 1) * t₁ + (2 ^ (d₀ - 1) - 1) * c = q ^ a₀ * t₀ := (hthm.1 0 (by decide)).2.2
    have heq1 : 2 ^ (a₀ + d₁ - 1) * t₀ + (2 ^ (d₁ - 1) - 1) * c = q ^ a₁ * t₁ := (hthm.1 1 (by decide)).2.2
    have hpowS : 2 ^ (a₁ + d₀ - 1) * 2 ^ (a₀ + d₁ - 1) = 2 ^ S := by
      rw [← pow_add, show a₁ + d₀ - 1 + (a₀ + d₁ - 1) = S by omega]
    have hpowk : q ^ a₁ * q ^ a₀ = q ^ k := by rw [← pow_add, show a₁ + a₀ = k by omega]
    have hadd0 : 2 ^ S * t₀ + c * N₀ = q ^ k * t₀ := by
      calc 2 ^ S * t₀ + c * N₀
          = 2 ^ (a₁ + d₀ - 1) * (2 ^ (a₀ + d₁ - 1) * t₀ + (2 ^ (d₁ - 1) - 1) * c) +
              q ^ a₁ * ((2 ^ (d₀ - 1) - 1) * c) := by
            rw [← hpowS]; dsimp only [N₀]; ring
        _ = 2 ^ (a₁ + d₀ - 1) * (q ^ a₁ * t₁) + q ^ a₁ * ((2 ^ (d₀ - 1) - 1) * c) := by rw [heq1]
        _ = q ^ a₁ * (2 ^ (a₁ + d₀ - 1) * t₁ + (2 ^ (d₀ - 1) - 1) * c) := by ring
        _ = q ^ a₁ * (q ^ a₀ * t₀) := by rw [heq0]
        _ = q ^ k * t₀ := by rw [← mul_assoc, hpowk]
    have hadd1 : 2 ^ S * t₁ + c * N₁ = q ^ k * t₁ := by
      calc 2 ^ S * t₁ + c * N₁
          = 2 ^ (a₀ + d₁ - 1) * (2 ^ (a₁ + d₀ - 1) * t₁ + (2 ^ (d₀ - 1) - 1) * c) +
              q ^ a₀ * ((2 ^ (d₁ - 1) - 1) * c) := by
            rw [← hpowS]; dsimp only [N₁]; ring
        _ = 2 ^ (a₀ + d₁ - 1) * (q ^ a₀ * t₀) + q ^ a₀ * ((2 ^ (d₁ - 1) - 1) * c) := by rw [heq0]
        _ = q ^ a₀ * (2 ^ (a₀ + d₁ - 1) * t₀ + (2 ^ (d₁ - 1) - 1) * c) := by ring
        _ = q ^ a₀ * (q ^ a₁ * t₁) := by rw [heq1]
        _ = q ^ k * t₁ := by rw [← mul_assoc, mul_comm (q ^ a₀), hpowk]
    have hle_S : 2 ^ S ≤ q ^ k := by
      have h := hthm.2.1.1; rwa [hk_eq, hS_eq] at h
    have hclosed0 : (q ^ k - 2 ^ S) * t₀ = c * N₀ := by
      have hsub : (q ^ k - 2 ^ S) * t₀ + 2 ^ S * t₀ = q ^ k * t₀ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle_S]
      omega
    have hclosed1 : (q ^ k - 2 ^ S) * t₁ = c * N₁ := by
      have hsub : (q ^ k - 2 ^ S) * t₁ + 2 ^ S * t₁ = q ^ k * t₁ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle_S]
      omega
    exact ⟨hclosed0, hclosed1, ⟨t₀, hclosed0.symm⟩, ⟨t₁, hclosed1.symm⟩⟩

/-! ## §4. Balanced `3x + 1` Super-Exponential Eliminations (`∀ m ≥ 1` `A = 1` + `m = 1, 2, 3, 4` up to `A = 100`) -/

/-- Threshold-safe `pow128 b e = (b ^ 128) ^ (e / 128) * b ^ (e % 128) = b ^ e` (every exponent
`< 256` for `e ≤ 1000`!). -/
private def pow128 (b e : ℕ) : ℕ :=
  (b ^ 128) ^ (e / 128) * b ^ (e % 128)

private theorem pow128_eq (b e : ℕ) : pow128 b e = b ^ e := by
  unfold pow128
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

/-- Closed-form kernel checker verifying `2^(S - 1) ≤ 3^(m * A)` and
`2^(m * A) * (T * 3^A - 1)^m < (T * 2^A - 1)^m * 2^S` for a single `(m, T, A)`. -/
private def checkOneBalanced (m T A : ℕ) : Bool :=
  let k := m * A
  let S := (k * 1584962501) / 1000000000 + 1
  decide (pow128 2 (S - 1) ≤ pow128 3 k) &&
    decide (pow128 2 k * (T * pow128 3 A - 1) ^ m < (T * pow128 2 A - 1) ^ m * pow128 2 S)

private def checkBalancedRange (m T Alo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOneBalanced m T (Alo + len) && checkBalancedRange m T Alo len

private theorem checkOneBalanced_sound {m T A S' : ℕ}
    (hchk : checkOneBalanced m T A = true) (hS' : 3 ^ (m * A) < 2 ^ S') :
    2 ^ (m * A) * (T * 3 ^ A - 1) ^ m < (T * 2 ^ A - 1) ^ m * 2 ^ S' := by
  unfold checkOneBalanced at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, pow128_eq] at hchk
  set S := (m * A * 1584962501) / 1000000000 + 1
  have hlt_pow : 2 ^ (S - 1) < 2 ^ S' := lt_of_le_of_lt hchk.1 hS'
  have hS_le : S ≤ S' := by
    by_contra hgt
    have hle : S' ≤ S - 1 := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
    omega
  have h2_le : 2 ^ S ≤ 2 ^ S' := Nat.pow_le_pow_right (by decide) hS_le
  exact lt_of_lt_of_le hchk.2 (Nat.mul_le_mul_left _ h2_le)

private theorem checkBalancedRange_sound {m T Alo len : ℕ}
    (hchk : checkBalancedRange m T Alo len = true) :
    ∀ A, Alo ≤ A → A < Alo + len → checkOneBalanced m T A = true := by
  induction len with
  | zero => intro A h1 h2; omega
  | succ len ih =>
    simp only [checkBalancedRange, Bool.and_eq_true] at hchk
    intro A h1 h2
    by_cases hlast : A = Alo + len
    · rw [hlast]; exact hchk.1
    · exact ih hchk.2 A h1 (by omega)

private theorem balanced_kill_m1 : checkBalancedRange 1 1 2 99 = true := by decide
private theorem balanced_kill_m2 : checkBalancedRange 2 1 2 99 = true := by decide
private theorem balanced_kill_m3 : checkBalancedRange 3 1 3 98 = true := by decide
private theorem balanced_kill_m3_A2 : checkOneBalanced 3 2 2 = true := by decide
private theorem balanced_kill_m4 : checkBalancedRange 4 1 3 98 = true := by decide

private theorem balanced_wave_lock_contradiction {m T A : ℕ} {x d : ℕ → ℕ}
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hT1 : 1 ≤ T) (hchk : checkOneBalanced m T A = true)
    (hw : WaveCircuitPlus 3 1 m x (fun _ => A) d)
    (hd2 : ∀ j < m, 2 ≤ d j)
    (hT_le : ∀ j < m, T ≤ (x j + 1) / 2 ^ A) : False := by
  have hthm := (universal_all_m_all_odd_q_carry_lift_automaton_and_dual_t_lifted_product_locks
    (q := 3) (c := 1) (m := m) (x := x) (a := fun _ => A) (d := d) (by decide) (by decide) hm).1 hw
  have hk_eq : waveTotalK (fun _ => A) m = m * A := by simp [waveTotalK, qShiftSum_const_55]
  have hS_gt : 3 ^ (m * A) < 2 ^ waveTotalS (fun _ => A) d m := by
    rw [← hk_eq]; exact hthm.2.1 ⟨0, hm, hd2 0 hm⟩
  have h1lt : 1 < T * 2 ^ A := by
    have h2 : 2 ≤ 2 ^ A := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hA)
    have : 2 ≤ T * 2 ^ A := le_trans h2 (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hlock := (hthm.2.2.1 (fun _ => T) (fun j hj => by
    refine ⟨hT1, ?_, h1lt⟩
    simpa only [show (3 - 2 : ℕ) = 1 by decide, one_mul] using hT_le j hj)).1
  rw [hk_eq, prodPrefix_const, prodPrefix_const] at hlock
  have hcontra := checkOneBalanced_sound hchk hS_gt
  omega

/-- **Theorem 4 (Universal All-`m` `A = 1` Annihilation & Complete Zero-Sieve Balanced `m = 1, 2, 3, 4`
Super-Exponential Kills for `3x + 1`)**:
For EVERY nontrivial balanced `3x + 1` `m`-circuit (`WaveCircuitPlus 3 1 m x (fun _ => A) d`,
`∀ j < m, 1 < x j ∧ 2 ≤ d j`):
1. **Universal All-`m` (`∀ m ≥ 1` TO INFINITY!) `A = 1` Annihilation**: `A ≠ 1` (2-line proof via
   `T = 2` Lock #1: `12^m ≤ 10^m`, impossible for EVERY `m ≥ 1`!).
2. **`m = 1` Complete Kill (`1 ≤ A ≤ 100`, `k = 1..100`)**: `101 ≤ A`.
3. **`m = 2` Complete Kill (`1 ≤ A ≤ 100`, `k = 2..200`)**: `101 ≤ A`.
4. **`m = 3` Complete Kill (`1 ≤ A ≤ 100`, `k = 3..300`, INCLUDING `A = 1` & `A = 2` via `T = 2`!)**: `101 ≤ A`.
5. **`m = 4` Kill (`A = 1` & `3 ≤ A ≤ 100`, `k = 12..400`)**: `A = 2 ∨ 101 ≤ A`! -/
theorem collatz_balanced_all_m_a1_annihilation_and_m1_m2_m3_m4_super_exponential_kills
    {m A : ℕ} {x d : ℕ → ℕ} (hm : 1 ≤ m)
    (hw : WaveCircuitPlus 3 1 m x (fun _ => A) d)
    (hgt1 : ∀ j < m, 1 < x j) (hd2 : ∀ j < m, 2 ≤ d j) :
    (A ≠ 1) ∧
    (m = 1 → 101 ≤ A) ∧
    (m = 2 → 101 ≤ A) ∧
    (m = 3 → 101 ≤ A) ∧
    (m = 4 → A = 2 ∨ 101 ≤ A) := by
  have hA1 : 1 ≤ A := (hw.1 0 hm).1
  have hthm := (universal_all_m_all_odd_q_carry_lift_automaton_and_dual_t_lifted_product_locks
    (q := 3) (c := 1) (m := m) (x := x) (a := fun _ => A) (d := d) (by decide) (by decide) hm).1 hw
  have hne1 : A ≠ 1 := by
    intro hAeq
    subst hAeq
    have hT2 : ∀ j < m, 2 ≤ (x j + 1) / 2 ^ 1 := by
      intro j hj
      have hodd : x j % 2 = 1 := (hw.1 j hj).2.2.2
      have hgt := hgt1 j hj
      omega
    have hlock := (hthm.2.2.1 (fun _ => 2) (fun j hj => by
      refine ⟨by decide, ?_, by decide⟩
      simpa only [show (3 - 2 : ℕ) = 1 by decide, one_mul] using hT2 j hj)).1
    have hk_eq : waveTotalK (fun _ => 1) m = m := by simp [waveTotalK, qShiftSum_const_55]
    have hS_ge : 2 * m ≤ waveTotalS (fun _ => 1) d m := by
      unfold waveTotalS
      have hle : ∀ n ≤ m, 2 * n ≤ qShiftSum (fun j => 1 - 1 + d j) n := by
        intro n
        induction n with
        | zero => intro _; simp [qShiftSum]
        | succ n ih =>
          intro hnm
          simp only [qShiftSum]
          have h1 := ih (by omega)
          have h2 := hd2 n (by omega)
          omega
      exact hle m le_rfl
    have h2S_ge : 4 ^ m ≤ 2 ^ waveTotalS (fun _ => 1) d m := by
      calc 4 ^ m = (2 ^ 2) ^ m := by rw [show (4 : ℕ) = 2 ^ 2 by decide]
        _ = 2 ^ (2 * m) := by rw [← pow_mul]
        _ ≤ 2 ^ waveTotalS (fun _ => 1) d m := Nat.pow_le_pow_right (by decide) hS_ge
    rw [hk_eq, prodPrefix_const, prodPrefix_const] at hlock
    have h3 : (2 * 2 ^ 1 - 1 : ℕ) = 3 := by decide
    have h5 : (2 * 3 ^ 1 - 1 : ℕ) = 5 := by decide
    rw [h3, h5] at hlock
    have h12_le_10 : 12 ^ m ≤ 10 ^ m := by
      calc 12 ^ m = 3 ^ m * 4 ^ m := by rw [show (12 : ℕ) = 3 * 4 by decide, mul_pow]
        _ ≤ 3 ^ m * 2 ^ waveTotalS (fun _ => 1) d m := Nat.mul_le_mul_left _ h2S_ge
        _ ≤ 2 ^ m * 5 ^ m := hlock
        _ = 10 ^ m := by rw [← mul_pow, show (2 * 5 : ℕ) = 10 by decide]
    have h10_lt_12 : 10 ^ m < 12 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hT1_le : ∀ j < m, 1 ≤ (x j + 1) / 2 ^ A := by
    intro j hj
    have h := (hthm.1 j hj).1
    simpa only [show (3 - 2 : ℕ) = 1 by decide, one_mul] using h
  refine ⟨hne1, ?_, ?_, ?_, ?_⟩
  · intro hm1; subst hm1
    by_contra hlt
    exact balanced_wave_lock_contradiction (by decide) hA1 (by decide)
      (checkBalancedRange_sound balanced_kill_m1 A (by omega) (by omega)) hw hd2 hT1_le
  · intro hm2; subst hm2
    by_contra hlt
    exact balanced_wave_lock_contradiction (by decide) hA1 (by decide)
      (checkBalancedRange_sound balanced_kill_m2 A (by omega) (by omega)) hw hd2 hT1_le
  · intro hm3; subst hm3
    by_contra hlt
    by_cases hA2 : A = 2
    · subst hA2
      -- For A = 2, x j = 4 * t j - 1; if t j = 1 then x j = 3, whose 3x+1 step 2^d * x_{j+1} = 9*3+5 = 32 => x_{j+1} = 1, contradicting hgt1!
      have hT2 : ∀ j < 3, 2 ≤ (x j + 1) / 2 ^ 2 := by
        intro j hj
        have hteq : x j + 1 = 4 * ((x j + 1) / 4) := by
          have h := (hthm.1 j hj).2.1
          simpa only [show (3 - 2 : ℕ) = 1 by decide, one_mul, show (2 ^ 2 : ℕ) = 4 by decide] using h
        by_contra hlt2
        have ht1 : (x j + 1) / 4 = 1 := by have := hT1_le j hj; omega
        have hxj3 : x j = 3 := by omega
        have hwj := hw.2.1 j hj
        simp only [show (3 - 2 : ℕ) = 1 by decide, one_mul, hxj3] at hwj
        have h32 : 2 ^ (1 + d j) * x ((j + 1) % 3) = 32 := by
          have : 3 ^ 2 * 3 + (3 ^ 2 - 2 ^ 2) * 1 = 32 := by decide
          omega
        have hodd_next : x ((j + 1) % 3) % 2 = 1 := (hw.1 ((j + 1) % 3) (Nat.mod_lt _ (by decide))).2.2.2
        have hgt_next : 1 < x ((j + 1) % 3) := hgt1 ((j + 1) % 3) (Nat.mod_lt _ (by decide))
        have hd_ge2 : 2 ≤ d j := hd2 j hj
        have h8 : 8 ≤ 2 ^ (1 + d j) :=
          le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
        have h3_le : 3 ≤ x ((j + 1) % 3) := by omega
        have hle4 : x ((j + 1) % 3) ≤ 4 := by nlinarith
        have hx3 : x ((j + 1) % 3) = 3 := by omega
        rw [hx3] at h32; omega
      exact balanced_wave_lock_contradiction (by decide) (by decide) (by decide)
        balanced_kill_m3_A2 hw hd2 hT2
    · exact balanced_wave_lock_contradiction (by decide) hA1 (by decide)
        (checkBalancedRange_sound balanced_kill_m3 A (by omega) (by omega)) hw hd2 hT1_le
  · intro hm4; subst hm4
    by_cases hA2 : A = 2
    · left; exact hA2
    · right
      by_contra hlt
      exact balanced_wave_lock_contradiction (by decide) hA1 (by decide)
        (checkBalancedRange_sound balanced_kill_m4 A (by omega) (by omega)) hw hd2 hT1_le

/-! ## §5. Mandatory 4-Way Sharp Falsification & Literal Equality Certification (`0` Axioms, `decide`) -/

/-- **Theorem 5 (Mandatory 4-Way Sharp Falsification & Literal Equality Certification across
`3x + 1 {1}`, ALL THREE Genuine Positive `5x + 1` Cycles, `3x - 1 {5, 7}` & `{17..91}`, Affine
`3x + 5`, and `ℤ_{(2)} {5/7, 11/7}`)**:
Certifies with `0` non-standard assumptions (`decide`) that:
1. **`3x + 1 {1}` (`m = 1, A = 1, d = 2, t = 1`)**: LITERAL EQUALITY in BOTH Lock #1 (`4 == 4`) and Lock #2 (`4 == 4`)!
2. **ALL THREE Genuine Positive `5x + 1` Cycles**:
   - `{1, 3}` (`m = 1, a = 2, d = 4, t = 1`): LITERAL EQUALITY in Lock #1 (`96 == 96`) AND Lock #2 (`32 == 32`),
   - `{13, 33, 83}` (`m = 1, a = 3, d = 5, t = 5`): `T = 1` strict (`896 < 992`, `128 < 140`) AND `T = 5` LITERAL EQUALITY (`4992 == 4992`, `640 == 640`),
   - `{17, 43, 27}` (`m = 2, a = (2, 1), d = (3, 3), t = (13, 41)`): exact `m = 2` closed form (`3 * 13 == 39`, `3 * 41 == 123`), `T = (13, 41)` LITERAL EQUALITY in Lock #1 (`528768 == 528768`) & Lock #2 (`68224 == 68224`), AND `E = 1` general-shift extra-descent product lock (`6528 ≤ 8256`)!
3. **`3x - 1` Dual Exact Automaton & Two-Sided Product Sandwiches**:
   - `{5, 7}` (`m = 1, a = 2, d = 2, t = 1`): LITERAL EQUALITY in Dual Lock #1 (`40 == 40`) & Dual Lock #2 (`8 == 8`),
   - `{17..91}` (`m = 2, a = (4, 3), d = (2, 4), t = (1, 5)`): exact `m = 2` closed form (`139 * 1 == 139`, `139 * 5 == 695`), `T = 1` strict bounds (`293888 ≤ 313344`, `1600 ≤ 2048`), AND `T = U = (1, 5)` LITERAL EQUALITY (`1427456 == 1427456`, `10240 == 10240`)!
4. **Affine `3x + 5` (`{19, 31, 49}` & `{23, 37, 29}`) & `ℤ_{(2)} {5/7, 11/7}`**:
   - `3x + 5`: Lock #2 holds unconditionally even when `c = 5 > 2^a` (`32 ≤ 42`, `32 ≤ 112`),
   - `ℤ_{(2)} {5/7, 11/7}` (`v = [1, 3], a = 2, S = 4`): `(4 - 1) * 16 = 48 > 32 = 4 * (9 - 1)` (proving the integer `ℕ` floor `x ≥ 2^a - 1` is sharp!)! -/
theorem falsification_all_m_carry_lift_automaton_dual_product_locks_and_two_wave_four_way_witnesses :
    -- 1. 3x + 1 {1}: literal equality in Lock 1 & Lock 2
    (((2 : ℕ) ^ 1 - 1) * 2 ^ 2 = 2 ^ 1 * (3 ^ 1 - 1) ∧
      (2 : ℕ) ^ 2 = 3 ^ 1 + (2 ^ 1 - 1) * 1) ∧
    -- 2. ALL THREE genuine positive 5x + 1 cycles
    ((((2 : ℕ) ^ 2 - 1) * 2 ^ 5 = 2 ^ 2 * (5 ^ 2 - 1) ∧
        (2 : ℕ) ^ 5 = 5 ^ 2 + (2 ^ 3 - 1) * 1) ∧
     (((2 : ℕ) ^ 3 - 1) * 2 ^ 7 < 2 ^ 3 * (5 ^ 3 - 1) ∧
        (2 : ℕ) ^ 7 < 5 ^ 3 + (2 ^ 4 - 1) * 1 ∧
        (5 * 2 ^ 3 - 1 : ℕ) * 2 ^ 7 = 2 ^ 3 * (5 * 5 ^ 3 - 1) ∧
        (5 : ℕ) * 2 ^ 7 = 5 * 5 ^ 3 + (2 ^ 4 - 1) * 1) ∧
     (((2 : ℕ) ^ 7 - 5 ^ 3) * 13 = 2 ^ (1 + 3 - 1) * (2 ^ 2 - 1) + 5 ^ 1 * (2 ^ 2 - 1) ∧
        ((2 : ℕ) ^ 7 - 5 ^ 3) * 41 = 2 ^ (2 + 3 - 1) * (2 ^ 2 - 1) + 5 ^ 2 * (2 ^ 2 - 1) ∧
        (13 * 2 ^ 2 - 1 : ℕ) * (41 * 2 ^ 1 - 1) * 2 ^ 7 = 2 ^ 3 * (13 * 5 ^ 2 - 1) * (41 * 5 ^ 1 - 1) ∧
        (13 * 41 : ℕ) * 2 ^ 7 = (13 * 5 ^ 2 + (2 ^ 2 - 1)) * (41 * 5 ^ 1 + (2 ^ 2 - 1)) ∧
        (17 : ℕ) ^ 1 * (2 ^ 2 - 1) * 2 ^ 7 ≤ 2 ^ 2 * (5 * 17 + 1) ^ 1 * (5 ^ 2 - 1))) ∧
    -- 3. 3x - 1 {5, 7} & {17..91}
    ((((2 : ℕ) ^ 2 * (3 ^ 2 + 1) = (2 ^ 2 + 1) * 2 ^ 3) ∧
        (3 ^ 2 - (2 ^ 1 - 1) * 1 : ℕ) = 2 ^ 3) ∧
     (((3 : ℕ) ^ 7 - 2 ^ 11) * 1 = 2 ^ (3 + 2 - 1) * (2 ^ 3 - 1) + 3 ^ 3 * (2 ^ 1 - 1) ∧
        ((3 : ℕ) ^ 7 - 2 ^ 11) * 5 = 2 ^ (4 + 4 - 1) * (2 ^ 1 - 1) + 3 ^ 4 * (2 ^ 3 - 1) ∧
        (2 : ℕ) ^ 7 * (3 ^ 4 + 1) * (3 ^ 3 + 1) ≤ (2 ^ 4 + 1) * (2 ^ 3 + 1) * 2 ^ 11 ∧
        (3 ^ 4 - 1 : ℕ) * (3 ^ 3 - 7) ≤ 2 ^ 11 ∧
        (2 : ℕ) ^ 7 * (1 * 3 ^ 4 + 1) * (5 * 3 ^ 3 + 1) = (1 * 2 ^ 4 + 1) * (5 * 2 ^ 3 + 1) * 2 ^ 11 ∧
        (1 * 5 : ℕ) * 2 ^ 11 = (1 * 3 ^ 4 - 1) * (5 * 3 ^ 3 - 7))) ∧
    -- 4. Affine 3x + 5 & Z_(2) {5/7, 11/7}
    (((2 : ℕ) ^ 5 ≤ 3 ^ 3 + (2 ^ 2 - 1) * 5 ∧
        (2 : ℕ) ^ 5 ≤ (3 ^ 2 + (2 ^ 1 - 1) * 5) * (3 ^ 1 + (2 ^ 1 - 1) * 5)) ∧
     ((2 : ℕ) ^ 1 * 11 = 3 * 5 + 7 ∧ (2 : ℕ) ^ 3 * 5 = 3 * 11 + 7 ∧
        (2 : ℕ) ^ 2 * (3 ^ 2 - 1) < (2 ^ 2 - 1) * 2 ^ 4)) := by
  decide

end UniversalAllMCarryLiftAutomatonAndDualProductLocks

end
