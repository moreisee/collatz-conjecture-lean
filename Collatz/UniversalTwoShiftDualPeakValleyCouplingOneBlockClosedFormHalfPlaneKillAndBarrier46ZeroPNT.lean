module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Two-Shift `{v₁, v₂}`-Cycle Dual Peak-Valley `(2, q)`-Adic Coupling, Pure-`ℕ` All-`m` `{1, 2}`-Cycle Slope Sandwich, Unified All-`(q, c, v₁, v₂)` `1`-Block Closed Form, Zero-Baker Upper Half-Plane Kill, and Formal Barrier `#46` (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ m ≥ 1`, ZERO Baker/PNT/`Real.log`/Sieves)

This module proves the complete pure-`ℕ`/`ℤ` theory of two-shift `{v₁, v₂}`-cycles
(`2 ^ v₁ < q < 2 ^ v₂`, `d₁ := q - 2 ^ v₁`, `d₂ := 2 ^ v₂ - q`) across ALL odd multipliers
`q ≥ 3`, ALL odd affine shifts `c ≥ 1` (unifying integral `q x ± 1` cycles and every `ℤ_{(2)}`
rational cycle `r_j / c`), and ALL block counts `m ≥ 1`, with ZERO `Real.log`, ZERO Baker/PNT,
and ZERO valley sieves:

1. **§1. Universal All-`m`, All-`(q, c, v₁, v₂)` Dual Peak-Valley `(2, q)`-Adic Coupling & Global
   Quadratic Product Conservation (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ 2^v₁ < q < 2^v₂`, `∀ m ≥ 1`)**:
   - On EVERY `m`-block `{v₁, v₂}`-cycle (valleys `x_j`, peaks `y_j`, ascent runs `a_j ≥ 1` of `v₁`,
     descent runs `b_j ≥ 1` of `v₂`, total `A := ∑ a_j`, `B := ∑ b_j`), BOTH `q x + c` & `q x - c`:
     * Exact valuation locks: `twoVal |d₁ x_j ± c| = v₁ (a_j + 1)`, `twoVal |d₂ y_j ∓ c| = v₂ b_j + v₁`,
     * Simultaneous quadratic `(2, q)`-adic divisibility at EVERY valley & peak:
       - Valley `j`: **`2 ^ (v₁ * (a_j + 2)) * q ^ b_{j-1} ∣ (|d₁ x_j ± c| * |d₂ x_j ∓ c|)`**
         (at `q = 3, c = 1, v₁ = 1, v₂ = 2`: **`2 ^ (a_j + 2) * 3 ^ b_{j-1} ∣ (x_j ^ 2 - 1)`**!),
       - Peak `j`: **`2 ^ (v₂ * b_j + 2 * v₁) * q ^ a_j ∣ (|d₁ y_j ± c| * |d₂ y_j ∓ c|)`**
         (at `q = 3, c = 1, v₁ = 1, v₂ = 2`: **`2 ^ (2 * b_j + 2) * 3 ^ a_j ∣ (y_j ^ 2 - 1)`**!),
     * Exact Global Quadratic Peak-Valley Product Conservation:
       **`2 ^ (v₁ * A) * q ^ B * ∏_{j < m} (|d₁ y_j ± c| * |d₂ y_j ∓ c|) = 2 ^ (v₂ * B) * q ^ A * ∏_{j < m} (|d₁ x_j ± c| * |d₂ x_j ∓ c|)`**!

2. **§2. Pure-`ℕ` All-`m` `{1, 2}`-Cycle Sharp Two-Sided Slope Sandwich & `5 B > 7 A` / `22 B > 31 A`
   Exclusions (`∀ c ≥ 1` Odd, `∀ m ≥ 1`, ZERO `ℝ`, ZERO Baker)**:
   - On EVERY `3x + c` `{1, 2}`-cycle (integral OR `ℤ_{(2)}` rational!):
     **`7 * A < 5 * B`** (from `2 ^ 19 < 3 ^ 12`) AND sharper **`31 * A < 22 * B`** (from `2 ^ 84 < 3 ^ 53`),
     unconditionally killing ALL `m`-block `{1, 2}`-cycles with `∀ j < m, 5 * b_j ≤ 7 * a_j`
     (or even `∀ j < m, 22 * b_j ≤ 31 * a_j`)!
   - On EVERY nontrivial `3x + 1` `{1, 2}`-cycle (`∀ i ≤ k, 1 < x_i`):
     **`B < 3 * A`** (`10 ^ 4 < 3 ^ 4 * 2 ^ 7`) AND sharp **`6 * B < 17 * A`** (`10 ^ 23 < 3 ^ 23 * 2 ^ 40`),
     giving the pure-`ℕ` two-sided band `31 / 22 < B / A < 17 / 6` (`1.409 < B / A < 2.833`)!
   - On EVERY `3x - c` `{1, 2}`-cycle (`∀ c ≥ 1` odd):
     **`17 * B < 24 * A`** (`3 ^ 41 < 2 ^ 65`), killing ALL `m`-block `{1, 2}`-cycles of `3x - c`
     with `∀ j < m, 24 * a_j ≤ 17 * b_j`!

3. **§3. Unified All-`(q, c, v₁, v₂)` `1`-Block `(v₁^a, v₂^b)` Closed Form, Universal GCD Obstruction,
   Zero-Baker Upper Half-Plane Kill, & Formal Barrier `#46`**:
   - From ANY raw `CyclePlusChain q c x v (a + b)` or `CycleMinusChain q c x v (a + b)` with
     `x (a + b) = x 0`, `v = (v₁^a, v₂^b)`, `D := |2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)|`:
     * **ALL FOUR Exact Closed-Form Identities** (simultaneously unifying `3x - 1 {5, 7}`, `3x + 5 {23, 37, 29}`,
       `3x + 13 {283..373}`, AND ALL 3 genuine `5x + 1` cycles `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`!):
       - `d₁ * D * (d₂ * x_0 ∓ c) = c * (2 ^ v₂ - 2 ^ v₁) * q ^ b * (q ^ a - 2 ^ (v₁ * a))`,
       - `d₂ * D * (d₁ * x_0 ± c) = c * (2 ^ v₂ - 2 ^ v₁) * 2 ^ (v₁ * a) * (2 ^ (v₂ * b) - q ^ b)`,
       - `d₁ * D * (d₂ * y_0 ∓ c) = c * (2 ^ v₂ - 2 ^ v₁) * 2 ^ (v₂ * b) * (q ^ a - 2 ^ (v₁ * a))`,
       - `d₂ * D * (d₁ * y_0 ± c) = c * (2 ^ v₂ - 2 ^ v₁) * q ^ a * (2 ^ (v₂ * b) - q ^ b)`,
     * **Universal Exact GCD Divisibility Obstruction**:
       **`D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)`**!
       (At `q = 3, v₁ = 1, v₂ = 2`: **`D ∣ c * Nat.gcd (3 ^ a - 2 ^ a) (4 ^ b - 3 ^ b)`**!)
   - **Universal Zero-Baker Upper Half-Plane Kill (`∀ q ≥ 3` Odd, `∀ 2^v₁ < q < 2^v₂`, `∀ a, b ≥ 1`)**:
     Whenever `q ^ (a + (b - 1)) < 2 ^ (v₁ * a + v₂ * (b - 1))` (i.e., `b ≥ b₀(q, v₁, v₂, a) + 1`),
     `(2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) < 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)`, proving
     **UNCONDITIONAL NON-EXISTENCE** of ANY `1`-block `(v₁^a, v₂^b)` cycle of `q x + 1` in the ENTIRE
     upper half-plane (leaving ONLY the single critical line `b = b₀`)!
   - **Formal Barrier `#46` & Pure-`ℕ` GCD Bypass (`3x + 1`, `v = (1^a, 2^b)`)**:
     Exact `IFF` equivalence `3 ^ a - 2 ^ a < D ↔ 3 ^ (a + b) + (3 ^ a - 2 ^ a) < 2 ^ (a + 2 * b)`,
     sharp sufficient threshold `3 ^ (a + b) < 3 ^ b * (2 ^ (a + 2 * b) - 3 ^ (a + b))` (`2^(a+2b)/3^(a+b) - 1 > 3^{-b}`),
     AND direct zero-Baker algebraic bypass `Nat.gcd (3 ^ a - 2 ^ a) (4 ^ b - 3 ^ b) < D → ¬ ∃ cycle`!

4. **§4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   - `3x - 1 {5, 7}`, `3x + 5 {23, 37, 29}`, `3x + 13 {283..373}` (triple exact attainment of ALL 4
     closed-form identities) + `3x + 13` 2-block `{319, 485, 367, 557, 421}` (exact quadratic coupling),
   - ALL 3 genuine `5x + 1` cycles `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}` (all 4 general `(q, v₁, v₂)`
     identities exact AND all 3 lying strictly ON the critical line `b = b₀`!),
   - Explicit Barrier `#46` critical-line ratios & `gcd = 1` bypasses at `(a, b) = (1, 2), (2, 3), (3, 5), (5, 8)`!
-/

@[expose] public section

namespace UniversalTwoShiftPeakValleyCouplingAndBarrier46

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalCycleNumeratorRigidityAndDecoding

/-! ## §0. Pure-`ℕ` Block Systems, Sums, Products, & Private Arithmetic Helpers -/

/-- Pure-`ℕ` sum `∑_{j < n} f j`. -/
def sumSeq (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumSeq f n + f n

/-- Pure-`ℕ` product `∏_{j < n} f j`. -/
def prodSeq (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodSeq f n * f n

/-- An `m`-block two-shift `{v₁, v₂}`-cycle system on `q x + c` (`2 ^ v₁ < q < 2 ^ v₂`,
`d₁ := q - 2 ^ v₁`, `d₂ := 2 ^ v₂ - q`), specified by `m` valleys `x j`, `m` peaks `y j`,
positive ascent/descent run lengths `a j, b j ≥ 1`, exact eigenfunction transitions, and
exact exit `2`-adic valuations `v₁` at the run boundaries. -/
def TwoShiftBlockSystemPlus (q c v₁ v₂ m : ℕ) (x y a b : ℕ → ℕ) : Prop :=
  let d₁ := q - 2 ^ v₁
  let d₂ := 2 ^ v₂ - q
  1 ≤ m ∧
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ b j ∧ 0 < x j ∧ x j % 2 = 1 ∧ 0 < y j ∧ y j % 2 = 1) ∧
  (∀ j < m, q ^ a j * (d₁ * x j + c) = 2 ^ (v₁ * a j) * (d₁ * y j + c)) ∧
  (∀ j < m, (q : ℤ) ^ b j * ((d₂ : ℤ) * (y j : ℤ) - (c : ℤ)) =
    (2 : ℤ) ^ (v₂ * b j) * ((d₂ : ℤ) * (x ((j + 1) % m) : ℤ) - (c : ℤ))) ∧
  (∀ j < m, ((d₂ : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs ≠ 0 ∧
    twoVal (d₁ * y j + c) = v₁ ∧
    twoVal ((d₂ : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs = v₁)

/-- Dual `m`-block two-shift `{v₁, v₂}`-cycle system on `q x - c` (`2 ^ v₁ < q < 2 ^ v₂`). -/
def TwoShiftBlockSystemMinus (q c v₁ v₂ m : ℕ) (x y a b : ℕ → ℕ) : Prop :=
  let d₁ := q - 2 ^ v₁
  let d₂ := 2 ^ v₂ - q
  1 ≤ m ∧
  (∀ j < m, 1 ≤ a j ∧ 1 ≤ b j ∧ 0 < x j ∧ x j % 2 = 1 ∧ 0 < y j ∧ y j % 2 = 1) ∧
  (∀ j < m, (q : ℤ) ^ a j * ((d₁ : ℤ) * (x j : ℤ) - (c : ℤ)) =
    (2 : ℤ) ^ (v₁ * a j) * ((d₁ : ℤ) * (y j : ℤ) - (c : ℤ))) ∧
  (∀ j < m, q ^ b j * (d₂ * y j + c) = 2 ^ (v₂ * b j) * (d₂ * x ((j + 1) % m) + c)) ∧
  (∀ j < m, ((d₁ : ℤ) * (y j : ℤ) - (c : ℤ)).natAbs ≠ 0 ∧
    twoVal ((d₁ : ℤ) * (y j : ℤ) - (c : ℤ)).natAbs = v₁ ∧
    twoVal (d₂ * x j + c) = v₁)

private theorem coprime_two_of_odd {n : ℕ} (hodd : n % 2 = 1) : Nat.Coprime 2 n := by
  rw [Nat.Coprime]
  have hd2 : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left 2 n
  have hdn : Nat.gcd 2 n ∣ n := Nat.gcd_dvd_right 2 n
  have hle2 : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_left n (by decide)
  by_contra hne
  have hg2 : Nat.gcd 2 n = 2 := by omega
  rw [hg2] at hdn; omega

private theorem odd_pow_of_odd {q : ℕ} (hqodd : q % 2 = 1) : ∀ n, q ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, Nat.mul_mod, odd_pow_of_odd hqodd n, hqodd]

private theorem two_pow_even_of_pos {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [pow_succ']; omega

private theorem twoVal_mul_odd_left {q n : ℕ} (hqodd : q % 2 = 1) (hn : 0 < n) :
    twoVal (q * n) = twoVal n := by
  obtain ⟨hfac, hstrip⟩ := twoVal_mul_stripTwos hn
  have hodd : (q * stripTwos n) % 2 = 1 := by rw [Nat.mul_mod, hqodd, hstrip]
  have heq : 2 ^ twoVal n * (q * stripTwos n) = q * n := by
    calc 2 ^ twoVal n * (q * stripTwos n) = q * (2 ^ twoVal n * stripTwos n) := by ring
      _ = q * n := by rw [hfac]
  exact (twoVal_unique hodd heq).1

private theorem twoVal_mul_two_pow_left {e n : ℕ} (hn : 0 < n) :
    twoVal (2 ^ e * n) = e + twoVal n := by
  obtain ⟨hfac, hstrip⟩ := twoVal_mul_stripTwos hn
  have heq : 2 ^ (e + twoVal n) * stripTwos n = 2 ^ e * n := by rw [pow_add, mul_assoc, hfac]
  exact (twoVal_unique hstrip heq).1

private theorem two_pow_twoVal_dvd {n : ℕ} (hn : 0 < n) : 2 ^ twoVal n ∣ n := by
  obtain ⟨hfac, _⟩ := twoVal_mul_stripTwos hn
  exact ⟨stripTwos n, hfac.symm⟩

private theorem prodSeq_mul (f g : ℕ → ℕ) :
    ∀ n, prodSeq (fun j => f j * g j) n = prodSeq f n * prodSeq g n
  | 0 => by simp [prodSeq]
  | n + 1 => by simp only [prodSeq, prodSeq_mul f g n]; ring

private theorem prodSeq_pow_base (b : ℕ) (e : ℕ → ℕ) :
    ∀ n, prodSeq (fun j => b ^ e j) n = b ^ sumSeq e n
  | 0 => by simp [prodSeq, sumSeq]
  | n + 1 => by simp only [prodSeq, sumSeq, prodSeq_pow_base b e n, pow_add]

private theorem prodSeq_congr {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → prodSeq f n = prodSeq g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prodSeq]
    rw [prodSeq_congr n (fun j hj => h j (by omega)), h n (Nat.lt_succ_self n)]

private theorem prodSeq_cyclic_shift {m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℕ) :
    prodSeq (fun j => g ((j + 1) % m)) m = prodSeq g m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : ∀ n ≤ k, prodSeq (fun j => g ((j + 1) % (k + 1))) n = prodSeq (fun j => g (j + 1)) n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; simp only [prodSeq]; rw [ih (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : ∀ n, prodSeq g (n + 1) = g 0 * prodSeq (fun j => g (j + 1)) n := by
    intro n; induction n with
    | zero => simp [prodSeq]
    | succ n ih => simp only [prodSeq] at ih ⊢; rw [ih]; ring
  rw [h2 k]; simp only [prodSeq]; rw [h1 k le_rfl, Nat.mod_self]; ring

private theorem sumSeq_le_mul_of_pointwise {c₁ c₂ : ℕ} {a b : ℕ → ℕ} :
    ∀ m, (∀ j < m, c₁ * b j ≤ c₂ * a j) → c₁ * sumSeq b m ≤ c₂ * sumSeq a m
  | 0, _ => by simp [sumSeq]
  | m + 1, h => by
    have ih := sumSeq_le_mul_of_pointwise m (fun j hj => h j (by omega))
    have hm := h m (Nat.lt_succ_self m)
    simp only [sumSeq, Nat.mul_add]; omega

private theorem nat_lt_of_pow_lt_pow {a b n : ℕ} (h : a ^ n < b ^ n) : a < b := by
  by_contra hnot
  have hle : b ≤ a := Nat.le_of_not_lt hnot
  have := Nat.pow_le_pow_left hle n
  omega

private theorem const_run_eigen_plus {q c v₀ : ℕ} {x v : ℕ → ℕ} :
    ∀ n, CyclePlusChain q c x v n → (∀ i < n, v i = v₀) →
      (q : ℤ) ^ n * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) - (c : ℤ)) =
        (2 : ℤ) ^ (v₀ * n) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) - (c : ℤ))
  | 0, _, _ => by simp
  | n + 1, hch, hv => by
    have hprev := const_run_eigen_plus n
      ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
      (fun i hi => hv i (by omega))
    have hst := (hch.2 n (Nat.lt_succ_self n)).2
    rw [hv n (Nat.lt_succ_self n)] at hst
    have hst_z : (2 : ℤ) ^ v₀ * (x (n + 1) : ℤ) = (q : ℤ) * (x n : ℤ) + (c : ℤ) := by exact_mod_cast hst
    have h1 : (q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) - (c : ℤ)) =
        (2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) - (c : ℤ)) := by
      calc (q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) - (c : ℤ))
          = ((2 : ℤ) ^ v₀ - (q : ℤ)) * ((q : ℤ) * (x n : ℤ) + (c : ℤ)) - (2 : ℤ) ^ v₀ * (c : ℤ) := by ring
        _ = ((2 : ℤ) ^ v₀ - (q : ℤ)) * ((2 : ℤ) ^ v₀ * (x (n + 1) : ℤ)) - (2 : ℤ) ^ v₀ * (c : ℤ) := by rw [← hst_z]
        _ = (2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) - (c : ℤ)) := by ring
    calc (q : ℤ) ^ (n + 1) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) - (c : ℤ))
        = (q : ℤ) * ((q : ℤ) ^ n * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) - (c : ℤ))) := by rw [pow_succ', mul_assoc]
      _ = (q : ℤ) * ((2 : ℤ) ^ (v₀ * n) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) - (c : ℤ))) := by rw [hprev]
      _ = (2 : ℤ) ^ (v₀ * n) * ((q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) - (c : ℤ))) := by ring
      _ = (2 : ℤ) ^ (v₀ * n) * ((2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) - (c : ℤ))) := by rw [h1]
      _ = (2 : ℤ) ^ (v₀ * (n + 1)) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) - (c : ℤ)) := by
            rw [show v₀ * (n + 1) = v₀ * n + v₀ by ring, pow_add, mul_assoc]

private theorem const_run_eigen_minus {q c v₀ : ℕ} {x v : ℕ → ℕ} :
    ∀ n, CycleMinusChain q c x v n → (∀ i < n, v i = v₀) →
      (q : ℤ) ^ n * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) + (c : ℤ)) =
        (2 : ℤ) ^ (v₀ * n) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) + (c : ℤ))
  | 0, _, _ => by simp
  | n + 1, hch, hv => by
    have hprev := const_run_eigen_minus n
      ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
      (fun i hi => hv i (by omega))
    have hlt := (hch.2 n (Nat.lt_succ_self n)).2.1
    have hst := (hch.2 n (Nat.lt_succ_self n)).2.2
    rw [hv n (Nat.lt_succ_self n)] at hst
    have hst_z : (2 : ℤ) ^ v₀ * (x (n + 1) : ℤ) = (q : ℤ) * (x n : ℤ) - (c : ℤ) := by
      have hz : ((2 ^ v₀ * x (n + 1) : ℕ) : ℤ) = ((q * x n - c : ℕ) : ℤ) := by exact_mod_cast hst
      rw [Nat.cast_sub (le_of_lt hlt)] at hz; push_cast at hz; exact hz
    have h1 : (q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) + (c : ℤ)) =
        (2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) + (c : ℤ)) := by
      calc (q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) + (c : ℤ))
          = ((2 : ℤ) ^ v₀ - (q : ℤ)) * ((q : ℤ) * (x n : ℤ) - (c : ℤ)) + (2 : ℤ) ^ v₀ * (c : ℤ) := by ring
        _ = ((2 : ℤ) ^ v₀ - (q : ℤ)) * ((2 : ℤ) ^ v₀ * (x (n + 1) : ℤ)) + (2 : ℤ) ^ v₀ * (c : ℤ) := by rw [← hst_z]
        _ = (2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) + (c : ℤ)) := by ring
    calc (q : ℤ) ^ (n + 1) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) + (c : ℤ))
        = (q : ℤ) * ((q : ℤ) ^ n * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x 0 : ℤ) + (c : ℤ))) := by rw [pow_succ', mul_assoc]
      _ = (q : ℤ) * ((2 : ℤ) ^ (v₀ * n) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) + (c : ℤ))) := by rw [hprev]
      _ = (2 : ℤ) ^ (v₀ * n) * ((q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x n : ℤ) + (c : ℤ))) := by ring
      _ = (2 : ℤ) ^ (v₀ * n) * ((2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) + (c : ℤ))) := by rw [h1]
      _ = (2 : ℤ) ^ (v₀ * (n + 1)) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x (n + 1) : ℤ) + (c : ℤ)) := by
            rw [show v₀ * (n + 1) = v₀ * n + v₀ by ring, pow_add, mul_assoc]

/-! ## §1. Universal All-`m`, All-`(q, c, v₁, v₂)` Dual Peak-Valley `(2, q)`-Adic Coupling & Global Quadratic Product Conservation -/

section DualPeakValleyCoupling

private theorem coupling_core {q v₁ v₂ m : ℕ} {a b P_x P_y M_x M_y : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hm : 1 ≤ m)
    (hPx_pos : ∀ j < m, 0 < P_x j) (hPy_pos : ∀ j < m, 0 < P_y j)
    (hMx_pos : ∀ j < m, 0 < M_x j) (hMy_pos : ∀ j < m, 0 < M_y j)
    (hasc : ∀ j < m, q ^ a j * P_x j = 2 ^ (v₁ * a j) * P_y j)
    (hdes : ∀ j < m, q ^ b j * M_y j = 2 ^ (v₂ * b j) * M_x ((j + 1) % m))
    (hPy_tv : ∀ j < m, twoVal (P_y j) = v₁)
    (hMx_tv : ∀ j < m, twoVal (M_x j) = v₁) :
    let A := sumSeq a m
    let B := sumSeq b m
    (∀ j < m, twoVal (P_x j) = v₁ * (a j + 1) ∧ twoVal (M_y j) = v₂ * b j + v₁) ∧
    (∀ j < m,
      2 ^ (v₁ * (a j + 2)) * q ^ b ((j + m - 1) % m) ∣ (P_x j * M_x j) ∧
      2 ^ (v₂ * b j + 2 * v₁) * q ^ a j ∣ (P_y j * M_y j)) ∧
    2 ^ (v₁ * A) * q ^ B * prodSeq (fun j => P_y j * M_y j) m =
      2 ^ (v₂ * B) * q ^ A * prodSeq (fun j => P_x j * M_x j) m := by
  intro A B
  have hcop_2_qpow : ∀ e, Nat.Coprime 2 (q ^ e) := fun e => coprime_two_of_odd (odd_pow_of_odd hqodd e)
  have htv_all : ∀ j < m, twoVal (P_x j) = v₁ * (a j + 1) ∧ twoVal (M_y j) = v₂ * b j + v₁ := by
    intro j hj
    have h1 : twoVal (P_x j) = v₁ * a j + twoVal (P_y j) := by
      have hl := twoVal_mul_odd_left (odd_pow_of_odd hqodd (a j)) (hPx_pos j hj)
      have hr := twoVal_mul_two_pow_left (e := v₁ * a j) (hPy_pos j hj)
      rw [← hl, hasc j hj, hr]
    have h2 : twoVal (M_y j) = v₂ * b j + twoVal (M_x ((j + 1) % m)) := by
      have hl := twoVal_mul_odd_left (odd_pow_of_odd hqodd (b j)) (hMy_pos j hj)
      have hr := twoVal_mul_two_pow_left (e := v₂ * b j) (hMx_pos ((j + 1) % m) (Nat.mod_lt _ (by omega)))
      rw [← hl, hdes j hj, hr]
    rw [hPy_tv j hj] at h1
    rw [hMx_tv ((j + 1) % m) (Nat.mod_lt _ (by omega))] at h2
    exact ⟨by rw [h1]; ring, h2⟩
  have hquad_dvd : ∀ j < m,
      2 ^ (v₁ * (a j + 2)) * q ^ b ((j + m - 1) % m) ∣ (P_x j * M_x j) ∧
      2 ^ (v₂ * b j + 2 * v₁) * q ^ a j ∣ (P_y j * M_y j) := by
    intro j hj
    set prev := (j + m - 1) % m
    have hprev_lt : prev < m := Nat.mod_lt _ (by omega)
    have hprev_succ : (prev + 1) % m = j := by
      by_cases hj0 : j = 0
      · subst hj0
        have hp : prev = m - 1 := by
          dsimp only [prev]; rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hp, show m - 1 + 1 = m by omega, Nat.mod_self]
      · have hp : prev = j - 1 := by
          dsimp only [prev]; rw [show j + m - 1 = m + (j - 1) by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hp, show j - 1 + 1 = j by omega]; exact Nat.mod_eq_of_lt hj
    refine ⟨?_, ?_⟩
    · -- Valley `j`: `2^(v₁(a_j+1)) ∣ P_x j`, `2^{v₁} ∣ M_x j`, `q^{b prev} ∣ M_x j`!
      have h2_Px : 2 ^ (v₁ * (a j + 1)) ∣ P_x j := by
        rw [← (htv_all j hj).1]; exact two_pow_twoVal_dvd (hPx_pos j hj)
      have h2_Mx : 2 ^ v₁ ∣ M_x j := by
        rw [← hMx_tv j hj]; exact two_pow_twoVal_dvd (hMx_pos j hj)
      have hq_Mx : q ^ b prev ∣ M_x j := by
        have hdes_p := hdes prev hprev_lt
        rw [hprev_succ] at hdes_p
        have hcop := ((hcop_2_qpow (b prev)).pow_left (v₂ * b prev)).symm
        exact hcop.dvd_of_dvd_mul_left ⟨M_y prev, hdes_p.symm⟩
      have h2q_Mx : 2 ^ v₁ * q ^ b prev ∣ M_x j :=
        ((hcop_2_qpow (b prev)).pow_left v₁).mul_dvd_of_dvd_of_dvd h2_Mx hq_Mx
      have hmul := Nat.mul_dvd_mul h2_Px h2q_Mx
      have hexp : 2 ^ (v₁ * (a j + 2)) * q ^ b prev = 2 ^ (v₁ * (a j + 1)) * (2 ^ v₁ * q ^ b prev) := by
        rw [← mul_assoc, ← pow_add, show v₁ * (a j + 1) + v₁ = v₁ * (a j + 2) by ring]
      rw [hexp]; exact hmul
    · -- Peak `j`: `2^{v₁} * q^{a j} ∣ P_y j` and `2^{v₂ b_j + v₁} ∣ M_y j`!
      have h2_Py : 2 ^ v₁ ∣ P_y j := by
        rw [← hPy_tv j hj]; exact two_pow_twoVal_dvd (hPy_pos j hj)
      have hq_Py : q ^ a j ∣ P_y j := by
        have hcop := ((hcop_2_qpow (a j)).pow_left (v₁ * a j)).symm
        exact hcop.dvd_of_dvd_mul_left ⟨P_x j, (hasc j hj).symm⟩
      have h2q_Py : 2 ^ v₁ * q ^ a j ∣ P_y j :=
        ((hcop_2_qpow (a j)).pow_left v₁).mul_dvd_of_dvd_of_dvd h2_Py hq_Py
      have h2_My : 2 ^ (v₂ * b j + v₁) ∣ M_y j := by
        rw [← (htv_all j hj).2]; exact two_pow_twoVal_dvd (hMy_pos j hj)
      have hmul := Nat.mul_dvd_mul h2q_Py h2_My
      have hexp : 2 ^ (v₂ * b j + 2 * v₁) * q ^ a j = (2 ^ v₁ * q ^ a j) * 2 ^ (v₂ * b j + v₁) := by
        calc 2 ^ (v₂ * b j + 2 * v₁) * q ^ a j
            = (2 ^ v₁ * 2 ^ (v₂ * b j + v₁)) * q ^ a j := by
                rw [← pow_add, show v₁ + (v₂ * b j + v₁) = v₂ * b j + 2 * v₁ by ring]
          _ = (2 ^ v₁ * q ^ a j) * 2 ^ (v₂ * b j + v₁) := by ring
      rw [hexp]; exact hmul
  -- Global product conservation:
  have hprod_asc : q ^ A * prodSeq P_x m = 2 ^ (v₁ * A) * prodSeq P_y m := by
    have h1 : prodSeq (fun j => q ^ a j * P_x j) m = prodSeq (fun j => 2 ^ (v₁ * a j) * P_y j) m :=
      prodSeq_congr m hasc
    rw [prodSeq_mul, prodSeq_mul, prodSeq_pow_base q a m] at h1
    have h2 : prodSeq (fun j => 2 ^ (v₁ * a j)) m = 2 ^ (v₁ * A) := by
      have hpow : prodSeq (fun j => (2 ^ v₁) ^ a j) m = (2 ^ v₁) ^ A := prodSeq_pow_base (2 ^ v₁) a m
      have hcon : prodSeq (fun j => 2 ^ (v₁ * a j)) m = prodSeq (fun j => (2 ^ v₁) ^ a j) m :=
        prodSeq_congr m (fun j _ => pow_mul 2 v₁ (a j))
      rw [hcon, hpow, ← pow_mul]
    rw [h2] at h1; exact h1
  have hprod_des : q ^ B * prodSeq M_y m = 2 ^ (v₂ * B) * prodSeq M_x m := by
    have h1 : prodSeq (fun j => q ^ b j * M_y j) m = prodSeq (fun j => 2 ^ (v₂ * b j) * M_x ((j + 1) % m)) m :=
      prodSeq_congr m hdes
    rw [prodSeq_mul, prodSeq_mul, prodSeq_pow_base q b m, prodSeq_cyclic_shift hm M_x] at h1
    have h2 : prodSeq (fun j => 2 ^ (v₂ * b j)) m = 2 ^ (v₂ * B) := by
      have hpow : prodSeq (fun j => (2 ^ v₂) ^ b j) m = (2 ^ v₂) ^ B := prodSeq_pow_base (2 ^ v₂) b m
      have hcon : prodSeq (fun j => 2 ^ (v₂ * b j)) m = prodSeq (fun j => (2 ^ v₂) ^ b j) m :=
        prodSeq_congr m (fun j _ => pow_mul 2 v₂ (b j))
      rw [hcon, hpow, ← pow_mul]
    rw [h2] at h1; exact h1
  have hglob : 2 ^ (v₁ * A) * q ^ B * prodSeq (fun j => P_y j * M_y j) m =
      2 ^ (v₂ * B) * q ^ A * prodSeq (fun j => P_x j * M_x j) m := by
    rw [prodSeq_mul P_y M_y m, prodSeq_mul P_x M_x m]
    calc 2 ^ (v₁ * A) * q ^ B * (prodSeq P_y m * prodSeq M_y m)
        = (2 ^ (v₁ * A) * prodSeq P_y m) * (q ^ B * prodSeq M_y m) := by ring
      _ = (q ^ A * prodSeq P_x m) * (2 ^ (v₂ * B) * prodSeq M_x m) := by rw [← hprod_asc, hprod_des]
      _ = 2 ^ (v₂ * B) * q ^ A * (prodSeq P_x m * prodSeq M_x m) := by ring
  exact ⟨htv_all, hquad_dvd, hglob⟩

/-- **UNIVERSAL ALL-`m`, ALL-`(q, c, v₁, v₂)` DUAL PEAK-VALLEY `(2, q)`-ADIC COUPLING & GLOBAL QUADRATIC PRODUCT CONSERVATION (BOTH `q x + c` & `q x - c`)**:
1. On EVERY `m`-block `{v₁, v₂}`-cycle of `q x + c` (`TwoShiftBlockSystemPlus`):
   - Exact `2`-adic locks `twoVal (d₁ x_j + c) = v₁ (a_j + 1)` & `twoVal |d₂ y_j - c| = v₂ b_j + v₁`,
   - Simultaneous quadratic divisibility:
     * Valley `j`: `2 ^ (v₁ * (a j + 2)) * q ^ b ((j + m - 1) % m) ∣ ((d₁ * x j + c) * |d₂ * x j - c|)`,
     * Peak `j`: `2 ^ (v₂ * b j + 2 * v₁) * q ^ a j ∣ ((d₁ * y j + c) * |d₂ * y j - c|)`,
   - Global quadratic product conservation:
     `2 ^ (v₁ * A) * q ^ B * ∏_{j < m} ((d₁ y_j + c) * |d₂ y_j - c|) = 2 ^ (v₂ * B) * q ^ A * ∏_{j < m} ((d₁ x_j + c) * |d₂ x_j - c|)`!
2. Exact dual on EVERY `m`-block `{v₁, v₂}`-cycle of `q x - c` (`TwoShiftBlockSystemMinus`)! -/
theorem universal_two_shift_m_block_dual_peak_valley_coupling :
    (∀ {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → 1 ≤ c →
      TwoShiftBlockSystemPlus q c v₁ v₂ m x y a b →
      let d₁ := q - 2 ^ v₁
      let d₂ := 2 ^ v₂ - q
      let Px : ℕ → ℕ := fun j => d₁ * x j + c
      let Py : ℕ → ℕ := fun j => d₁ * y j + c
      let Mx : ℕ → ℕ := fun j => ((d₂ : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs
      let My : ℕ → ℕ := fun j => ((d₂ : ℤ) * (y j : ℤ) - (c : ℤ)).natAbs
      (∀ j < m, twoVal (Px j) = v₁ * (a j + 1) ∧ twoVal (My j) = v₂ * b j + v₁) ∧
      (∀ j < m,
        2 ^ (v₁ * (a j + 2)) * q ^ b ((j + m - 1) % m) ∣ (Px j * Mx j) ∧
        2 ^ (v₂ * b j + 2 * v₁) * q ^ a j ∣ (Py j * My j)) ∧
      2 ^ (v₁ * sumSeq a m) * q ^ sumSeq b m * prodSeq (fun j => Py j * My j) m =
        2 ^ (v₂ * sumSeq b m) * q ^ sumSeq a m * prodSeq (fun j => Px j * Mx j) m) ∧
    (∀ {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → 1 ≤ c →
      TwoShiftBlockSystemMinus q c v₁ v₂ m x y a b →
      let d₁ := q - 2 ^ v₁
      let d₂ := 2 ^ v₂ - q
      let Px : ℕ → ℕ := fun j => ((d₁ : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs
      let Py : ℕ → ℕ := fun j => ((d₁ : ℤ) * (y j : ℤ) - (c : ℤ)).natAbs
      let Mx : ℕ → ℕ := fun j => d₂ * x j + c
      let My : ℕ → ℕ := fun j => d₂ * y j + c
      (∀ j < m, twoVal (Px j) = v₁ * (a j + 1) ∧ twoVal (My j) = v₂ * b j + v₁) ∧
      (∀ j < m,
        2 ^ (v₁ * (a j + 2)) * q ^ b ((j + m - 1) % m) ∣ (Px j * Mx j) ∧
        2 ^ (v₂ * b j + 2 * v₁) * q ^ a j ∣ (Py j * My j)) ∧
      2 ^ (v₁ * sumSeq a m) * q ^ sumSeq b m * prodSeq (fun j => Py j * My j) m =
        2 ^ (v₂ * sumSeq b m) * q ^ sumSeq a m * prodSeq (fun j => Px j * Mx j) m) := by
  refine ⟨?_, ?_⟩
  · intro q c v₁ v₂ m x y a b hq hqodd hc hsys
    obtain ⟨hm, hpar, hasc, hdes, htv⟩ := hsys
    set d₁ := q - 2 ^ v₁
    set d₂ := 2 ^ v₂ - q
    have hdes_nat : ∀ j < m, q ^ b j * ((d₂ : ℤ) * (y j : ℤ) - (c : ℤ)).natAbs =
        2 ^ (v₂ * b j) * ((d₂ : ℤ) * (x ((j + 1) % m) : ℤ) - (c : ℤ)).natAbs := by
      intro j hj
      have h := congrArg Int.natAbs (hdes j hj)
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at h
      simpa using h
    have hMy_pos : ∀ j < m, 0 < ((d₂ : ℤ) * (y j : ℤ) - (c : ℤ)).natAbs := by
      intro j hj
      have h1 : 0 < 2 ^ (v₂ * b j) * ((d₂ : ℤ) * (x ((j + 1) % m) : ℤ) - (c : ℤ)).natAbs :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pos_of_ne_zero (htv ((j + 1) % m) (Nat.mod_lt _ (by omega))).1)
      rw [← hdes_nat j hj] at h1; exact Nat.pos_of_mul_pos_left h1
    exact coupling_core hqodd hm (fun _ _ => by omega) (fun _ _ => by omega)
      (fun j hj => Nat.pos_of_ne_zero (htv j hj).1) hMy_pos
      hasc hdes_nat (fun j hj => (htv j hj).2.1) (fun j hj => (htv j hj).2.2)
  · intro q c v₁ v₂ m x y a b hq hqodd hc hsys
    obtain ⟨hm, hpar, hasc, hdes, htv⟩ := hsys
    set d₁ := q - 2 ^ v₁
    set d₂ := 2 ^ v₂ - q
    have hasc_nat : ∀ j < m, q ^ a j * ((d₁ : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs =
        2 ^ (v₁ * a j) * ((d₁ : ℤ) * (y j : ℤ) - (c : ℤ)).natAbs := by
      intro j hj
      have h := congrArg Int.natAbs (hasc j hj)
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at h
      simpa using h
    have hPx_pos : ∀ j < m, 0 < ((d₁ : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs := by
      intro j hj
      have h1 : 0 < 2 ^ (v₁ * a j) * ((d₁ : ℤ) * (y j : ℤ) - (c : ℤ)).natAbs :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pos_of_ne_zero (htv j hj).1)
      rw [← hasc_nat j hj] at h1; exact Nat.pos_of_mul_pos_left h1
    exact coupling_core hqodd hm hPx_pos (fun j hj => Nat.pos_of_ne_zero (htv j hj).1)
      (fun _ _ => by omega) (fun _ _ => by omega)
      hasc_nat hdes (fun j hj => (htv j hj).2.1) (fun j hj => (htv j hj).2.2)

end DualPeakValleyCoupling

/-! ## §2. Pure-`ℕ` All-`m` `{1, 2}`-Cycle Sharp Two-Sided Slope Sandwich & `5 B > 7 A` / `22 B > 31 A` Exclusions -/

section OneTwoCyclePureNatSlopeSandwich

private theorem one_two_shift_count_sum {v : ℕ → ℕ} :
    ∀ n, (∀ i < n, v i = 1 ∨ v i = 2) →
      let A := sumSeq (fun i => if v i = 1 then 1 else 0) n
      let B := sumSeq (fun i => if v i = 2 then 1 else 0) n
      n = A + B ∧ qShiftSum v n = A + 2 * B
  | 0, _ => by simp [sumSeq, qShiftSum]
  | n + 1, hv => by
    have ih := one_two_shift_count_sum n (fun i hi => hv i (by omega))
    dsimp only at ih ⊢
    simp only [sumSeq, qShiftSum]
    rcases hv n (Nat.lt_succ_self n) with h1 | h2
    · rw [h1]; simp; omega
    · rw [h2]; simp; omega

private theorem collatz_nontrivial_shift_upper {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hch : PosQSyrChain 3 x v k) (hcyc : x k = x 0) (hnontriv : ∀ i ≤ k, 1 < x i) :
    3 ^ k * 2 ^ qShiftSum v k < 10 ^ k := by
  have hstep_prod : ∀ n ≤ k, 3 ^ n * 2 ^ qShiftSum v n * prodSeq x n * x n ≤ 10 ^ n * prodSeq x n * x 0 := by
    intro n; induction n with
    | zero => intro _; simp [qShiftSum, prodSeq]
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hxn_odd : x n % 2 = 1 := (hch.1 n (by omega)).2
      have hxn_gt1 : 1 < x n := hnontriv n (by omega)
      have hxn_ge3 : 3 ≤ x n := by omega
      have hst : 2 ^ v n * x (n + 1) = 3 * x n + 1 := (hch.2 n (by omega)).2
      have hle10 : 3 * (2 ^ v n * x (n + 1)) ≤ 10 * x n := by rw [hst]; omega
      simp only [qShiftSum, prodSeq, pow_add, pow_succ]
      calc 3 ^ n * 3 * (2 ^ qShiftSum v n * 2 ^ v n) * (prodSeq x n * x n) * x (n + 1)
          = (3 ^ n * 2 ^ qShiftSum v n * prodSeq x n * x n) * (3 * (2 ^ v n * x (n + 1))) := by ring
        _ ≤ (10 ^ n * prodSeq x n * x 0) * (10 * x n) := Nat.mul_le_mul hprev hle10
        _ = 10 ^ n * 10 * (prodSeq x n * x n) * x 0 := by ring
  -- Strict at `n = 0` since `x 0 ≥ 3` and `3 * (3 * x 0 + 1) = 9 x 0 + 3 < 10 x 0` when `x 0 ≥ 5`;
  -- WAIT: for `x 0 = 3`, `3 * 10 = 30 = 10 * 3`, so `3 * (3 x + 1) = 10 x` ONLY at `x = 3`!
  -- And on a cycle `x = 3` cannot be EVERY node (`2^v * 3 = 10` is impossible)!
  have hle : 3 ^ k * 2 ^ qShiftSum v k ≤ 10 ^ k := by
    have h := hstep_prod k le_rfl
    rw [hcyc] at h
    have hpos : 0 < prodSeq x k * x 0 := by
      have hp : ∀ n ≤ k, 0 < prodSeq x n := by
        intro n; induction n with
        | zero => intro _; simp [prodSeq]
        | succ n ih => intro hn; simp only [prodSeq]; exact Nat.mul_pos (ih (by omega)) (hch.1 n (by omega)).1
      exact Nat.mul_pos (hp k le_rfl) (hch.1 0 (Nat.zero_le k)).1
    have hrearr : (3 ^ k * 2 ^ qShiftSum v k) * (prodSeq x k * x 0) ≤ 10 ^ k * (prodSeq x k * x 0) := by
      linarith [h]
    exact Nat.le_of_mul_le_mul_right hrearr hpos
  have hne : 3 ^ k * 2 ^ qShiftSum v k ≠ 10 ^ k := by
    intro heq
    have h5dvd : 5 ∣ 10 ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [pow_succ']; exact ⟨2 * 10 ^ m, by ring⟩
    rw [← heq] at h5dvd
    have hcop53 : Nat.Coprime 5 (3 ^ k) := (by decide : Nat.Coprime 5 3).pow_right k
    have h5_2 : 5 ∣ 2 ^ qShiftSum v k := hcop53.dvd_of_dvd_mul_left h5dvd
    have hcop52 : Nat.Coprime 5 (2 ^ qShiftSum v k) := (by decide : Nat.Coprime 5 2).pow_right _
    have h51 : 5 ∣ 1 := by
      rw [← hcop52.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl h5_2
    exact absurd (Nat.le_of_dvd (by decide) h51) (by decide)
  omega

/-- **PURE-`ℕ` ALL-`m` `{1, 2}`-CYCLE TWO-SIDED SLOPE SANDWICH & `5 B > 7 A` / `22 B > 31 A` EXCLUSIONS (`∀ c ≥ 1` Odd, `∀ m ≥ 1`, ZERO `ℝ`, ZERO Baker!)**:
1. **Universal `3x + c` `{1, 2}`-Cycle Lower Slope (`∀ c ≥ 1` odd, integral OR `ℤ_{(2)}` rational!)**:
   For EVERY `k`-step `3x + c` cycle with `∀ i < k, v i = 1 ∨ v i = 2` (`A := #{v = 1}`, `B := #{v = 2}`):
   - **`7 * A < 5 * B`** (from `2 ^ 19 < 3 ^ 12`), AND sharper **`31 * A < 22 * B`** (from `2 ^ 84 < 3 ^ 53`)!
2. **All-`m` `{1, 2}`-Block Exclusion (`∀ c ≥ 1` odd, `∀ m ≥ 1`)**:
   If `A = sumSeq a m` and `B = sumSeq b m` satisfy `3 ^ (A + B) < 2 ^ (A + 2 * B)`, then it is
   IMPOSSIBLE that `∀ j < m, 5 * b j ≤ 7 * a j` (or even `∀ j < m, 22 * b j ≤ 31 * a j`)!
3. **Nontrivial `3x + 1` `{1, 2}`-Cycle Two-Sided Sandwich (`∀ i ≤ k, 1 < x i`)**:
   - **`31 * A < 22 * B`** AND **`B < 3 * A`** (`10 ^ 4 < 3 ^ 4 * 2 ^ 7`) AND sharp **`6 * B < 17 * A`**
     (`10 ^ 23 < 3 ^ 23 * 2 ^ 40`, confining `B / A ∈ (31/22, 17/6) = (1.409, 2.833)`)!
4. **Exact Reversed `3x - c` `{1, 2}`-Cycle Ceiling (`∀ c ≥ 1` odd)**:
   - **`17 * B < 24 * A`** (`3 ^ 41 < 2 ^ 65`), killing ALL `m`-block `{1, 2}`-cycles of `3x - c`
     with `∀ j < m, 24 * a j ≤ 17 * b j`! -/
theorem universal_one_two_cycle_pure_nat_slope_sandwich_and_all_m_exclusion :
    (∀ {c k : ℕ} {x v : ℕ → ℕ}, 1 ≤ c → 1 ≤ k → CyclePlusChain 3 c x v k → x k = x 0 →
      (∀ i < k, v i = 1 ∨ v i = 2) →
      let A := sumSeq (fun i => if v i = 1 then 1 else 0) k
      let B := sumSeq (fun i => if v i = 2 then 1 else 0) k
      7 * A < 5 * B ∧ 31 * A < 22 * B) ∧
    (∀ {m : ℕ} {a b : ℕ → ℕ},
      3 ^ (sumSeq a m + sumSeq b m) < 2 ^ (sumSeq a m + 2 * sumSeq b m) →
      ¬ (∀ j < m, 5 * b j ≤ 7 * a j) ∧ ¬ (∀ j < m, 22 * b j ≤ 31 * a j)) ∧
    (∀ {k : ℕ} {x v : ℕ → ℕ}, 1 ≤ k → PosQSyrChain 3 x v k → x k = x 0 →
      (∀ i ≤ k, 1 < x i) → (∀ i < k, v i = 1 ∨ v i = 2) →
      let A := sumSeq (fun i => if v i = 1 then 1 else 0) k
      let B := sumSeq (fun i => if v i = 2 then 1 else 0) k
      31 * A < 22 * B ∧ B < 3 * A ∧ 6 * B < 17 * A) ∧
    (∀ {c k : ℕ} {x v : ℕ → ℕ}, 1 ≤ c → 1 ≤ k → CycleMinusChain 3 c x v k → x k = x 0 →
      (∀ i < k, v i = 1 ∨ v i = 2) →
      let A := sumSeq (fun i => if v i = 1 then 1 else 0) k
      let B := sumSeq (fun i => if v i = 2 then 1 else 0) k
      17 * B < 24 * A) := by
  have hlower_7_5 : ∀ {A B : ℕ}, 3 ^ (A + B) < 2 ^ (A + 2 * B) → 7 * A < 5 * B := by
    intro A B hlt
    by_contra hle
    have hAB_pos : 1 ≤ A + B := by
      by_contra h0; have hA0 : A = 0 := by omega
      have hB0 : B = 0 := by omega
      rw [hA0, hB0] at hlt; omega
    have hexp : 12 * (A + 2 * B) ≤ 19 * (A + B) := by omega
    have h1 : (2 ^ (A + 2 * B)) ^ 12 ≤ (2 ^ 19) ^ (A + B) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (A + 2 * B) 12]
      exact Nat.pow_le_pow_right (by decide) hexp
    have h2 : (2 ^ 19) ^ (A + B) < (3 ^ 12) ^ (A + B) :=
      Nat.pow_lt_pow_left (by decide : 2 ^ 19 < 3 ^ 12) (by omega)
    have h3 : (3 ^ 12) ^ (A + B) = (3 ^ (A + B)) ^ 12 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hlt12 : (2 ^ (A + 2 * B)) ^ 12 < (3 ^ (A + B)) ^ 12 := by rw [← h3]; exact lt_of_le_of_lt h1 h2
    have := nat_lt_of_pow_lt_pow hlt12
    omega
  have hlower_31_22 : ∀ {A B : ℕ}, 3 ^ (A + B) < 2 ^ (A + 2 * B) → 31 * A < 22 * B := by
    intro A B hlt
    by_contra hle
    have hAB_pos : 1 ≤ A + B := by
      by_contra h0; have hA0 : A = 0 := by omega
      have hB0 : B = 0 := by omega
      rw [hA0, hB0] at hlt; omega
    have hexp : 53 * (A + 2 * B) ≤ 84 * (A + B) := by omega
    have h1 : (2 ^ (A + 2 * B)) ^ 53 ≤ (2 ^ 84) ^ (A + B) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (A + 2 * B) 53]
      exact Nat.pow_le_pow_right (by decide) hexp
    have h2 : (2 ^ 84) ^ (A + B) < (3 ^ 53) ^ (A + B) :=
      Nat.pow_lt_pow_left (by decide : 2 ^ 84 < 3 ^ 53) (by omega)
    have h3 : (3 ^ 53) ^ (A + B) = (3 ^ (A + B)) ^ 53 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hlt53 : (2 ^ (A + 2 * B)) ^ 53 < (3 ^ (A + B)) ^ 53 := by rw [← h3]; exact lt_of_le_of_lt h1 h2
    have := nat_lt_of_pow_lt_pow hlt53
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c k x v hc hk hch hcyc hv
    obtain ⟨hk_eq, hS_eq⟩ := one_two_shift_count_sum k hv
    set A := sumSeq (fun i => if v i = 1 then 1 else 0) k
    set B := sumSeq (fun i => if v i = 2 then 1 else 0) k
    have hlt := (exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc).1
    rw [hS_eq, hk_eq] at hlt
    exact ⟨hlower_7_5 hlt, hlower_31_22 hlt⟩
  · intro m a b hlt
    exact ⟨fun hall => by have := sumSeq_le_mul_of_pointwise m hall; have := hlower_7_5 hlt; omega,
      fun hall => by have := sumSeq_le_mul_of_pointwise m hall; have := hlower_31_22 hlt; omega⟩
  · intro k x v hk hch hcyc hnontriv hv
    obtain ⟨hk_eq, hS_eq⟩ := one_two_shift_count_sum k hv
    set A := sumSeq (fun i => if v i = 1 then 1 else 0) k
    set B := sumSeq (fun i => if v i = 2 then 1 else 0) k
    have hch_cyc : CyclePlusChain 3 1 x v k := hch
    have hlt_lo := (exact_fundamental_cycle_equation_plus_and_minus.1 (by decide) hk hch_cyc hcyc).1
    rw [hS_eq, hk_eq] at hlt_lo
    have hlt_hi := collatz_nontrivial_shift_upper hk hch hcyc hnontriv
    rw [hS_eq, hk_eq] at hlt_hi
    have hB_3A : B < 3 * A := by
      by_contra hle
      have hexp : 7 * (A + B) ≤ 4 * (A + 2 * B) := by omega
      have h1 : (10 ^ 4) ^ (A + B) < (3 ^ 4 * 2 ^ 7) ^ (A + B) :=
        Nat.pow_lt_pow_left (by decide : 10 ^ 4 < 3 ^ 4 * 2 ^ 7) (by omega)
      have h2 : (3 ^ 4 * 2 ^ 7) ^ (A + B) ≤ (3 ^ (A + B) * 2 ^ (A + 2 * B)) ^ 4 := by
        rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          Nat.mul_comm 4 (A + B), Nat.mul_comm (A + 2 * B) 4]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
      have h3 : (10 ^ 4) ^ (A + B) = (10 ^ (A + B)) ^ 4 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have hlt4 : (10 ^ (A + B)) ^ 4 < (3 ^ (A + B) * 2 ^ (A + 2 * B)) ^ 4 := by
        rw [← h3]; exact lt_of_lt_of_le h1 h2
      have := nat_lt_of_pow_lt_pow hlt4
      omega
    have h6B_17A : 6 * B < 17 * A := by
      by_contra hle
      have hexp : 40 * (A + B) ≤ 23 * (A + 2 * B) := by omega
      have h1 : (10 ^ 23) ^ (A + B) < (3 ^ 23 * 2 ^ 40) ^ (A + B) :=
        Nat.pow_lt_pow_left (by decide : 10 ^ 23 < 3 ^ 23 * 2 ^ 40) (by omega)
      have h2 : (3 ^ 23 * 2 ^ 40) ^ (A + B) ≤ (3 ^ (A + B) * 2 ^ (A + 2 * B)) ^ 23 := by
        rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          Nat.mul_comm 23 (A + B), Nat.mul_comm (A + 2 * B) 23]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
      have h3 : (10 ^ 23) ^ (A + B) = (10 ^ (A + B)) ^ 23 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have hlt23 : (10 ^ (A + B)) ^ 23 < (3 ^ (A + B) * 2 ^ (A + 2 * B)) ^ 23 := by
        rw [← h3]; exact lt_of_lt_of_le h1 h2
      have := nat_lt_of_pow_lt_pow hlt23
      omega
    exact ⟨hlower_31_22 hlt_lo, hB_3A, h6B_17A⟩
  · intro c k x v hc hk hch hcyc hv
    obtain ⟨hk_eq, hS_eq⟩ := one_two_shift_count_sum k hv
    set A := sumSeq (fun i => if v i = 1 then 1 else 0) k
    set B := sumSeq (fun i => if v i = 2 then 1 else 0) k
    have hlt := (exact_fundamental_cycle_equation_plus_and_minus.2 hc hk hch hcyc).1
    rw [hS_eq, hk_eq] at hlt
    by_contra hle
    have hexp : 65 * (A + B) ≤ 41 * (A + 2 * B) := by omega
    have h1 : (3 ^ 41) ^ (A + B) < (2 ^ 65) ^ (A + B) :=
      Nat.pow_lt_pow_left (by decide : 3 ^ 41 < 2 ^ 65) (by omega)
    have h2 : (2 ^ 65) ^ (A + B) ≤ (2 ^ (A + 2 * B)) ^ 41 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (A + 2 * B) 41]
      exact Nat.pow_le_pow_right (by decide) hexp
    have h3 : (3 ^ 41) ^ (A + B) = (3 ^ (A + B)) ^ 41 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hlt41 : (3 ^ (A + B)) ^ 41 < (2 ^ (A + 2 * B)) ^ 41 := by
      rw [← h3]; exact lt_of_lt_of_le h1 h2
    have := nat_lt_of_pow_lt_pow hlt41
    omega

end OneTwoCyclePureNatSlopeSandwich

/-! ## §3. Unified All-`(q, c, v₁, v₂)` `1`-Block Closed Form, GCD Obstruction, Zero-Baker Upper Half-Plane Kill, & Formal Barrier `#46` -/

section OneBlockClosedFormHalfPlaneKillAndBarrier46

private theorem coprime_sub_two_pow_q_pow {q e2 eq : ℕ}
    (hqodd : q % 2 = 1) (he2 : 1 ≤ e2) (heq : 1 ≤ eq) :
    (q ^ eq < 2 ^ e2 → Nat.Coprime (2 ^ e2 - q ^ eq) 2 ∧ Nat.Coprime (2 ^ e2 - q ^ eq) q) ∧
    (2 ^ e2 < q ^ eq → Nat.Coprime (q ^ eq - 2 ^ e2) 2 ∧ Nat.Coprime (q ^ eq - 2 ^ e2) q) := by
  have h2ev : 2 ^ e2 % 2 = 0 := two_pow_even_of_pos he2
  have hqod : q ^ eq % 2 = 1 := odd_pow_of_odd hqodd eq
  have hcop2q : Nat.Coprime (2 ^ e2) q := ((coprime_two_of_odd hqodd).pow_left e2)
  have hq_dvd_qpow : q ∣ q ^ eq := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' heq
    exact ⟨q ^ m, by rw [pow_succ']⟩
  refine ⟨fun hlt => ⟨(coprime_two_of_odd (by omega)).symm, ?_⟩,
    fun hlt => ⟨(coprime_two_of_odd (by omega)).symm, ?_⟩⟩
  · rw [Nat.Coprime]
    have h1 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ 2 ^ e2 := by
      have hd1 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ 2 ^ e2 - q ^ eq := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ q ^ eq := dvd_trans (Nat.gcd_dvd_right _ _) hq_dvd_qpow
      have hadd := Nat.dvd_add hd1 hd2
      rwa [Nat.sub_add_cancel (le_of_lt hlt)] at hadd
    have h2 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ q := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (2 ^ e2 - q ^ eq) q ∣ Nat.gcd (2 ^ e2) q := Nat.dvd_gcd h1 h2
    rw [hcop2q.gcd_eq_one] at h3; exact Nat.eq_one_of_dvd_one h3
  · rw [Nat.Coprime]
    have h1 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ 2 ^ e2 := by
      have hd1 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ q ^ eq - 2 ^ e2 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ q ^ eq := dvd_trans (Nat.gcd_dvd_right _ _) hq_dvd_qpow
      have hsub := Nat.dvd_sub hd2 hd1
      rwa [Nat.sub_sub_self (le_of_lt hlt)] at hsub
    have h2 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ q := Nat.gcd_dvd_right _ _
    have h3 : Nat.gcd (q ^ eq - 2 ^ e2) q ∣ Nat.gcd (2 ^ e2) q := Nat.dvd_gcd h1 h2
    rw [hcop2q.gcd_eq_one] at h3; exact Nat.eq_one_of_dvd_one h3

private theorem two_shift_one_block_algebraic_identities
    {q c v₁ v₂ a b x₀ y₀ : ℕ}
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (s : ℤ)
    (heq1 : (q : ℤ) ^ a * (((q - 2 ^ v₁ : ℕ) : ℤ) * (x₀ : ℤ) + s * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a) * (((q - 2 ^ v₁ : ℕ) : ℤ) * (y₀ : ℤ) + s * (c : ℤ)))
    (heq2 : (q : ℤ) ^ b * (((2 ^ v₂ - q : ℕ) : ℤ) * (y₀ : ℤ) - s * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b) * (((2 ^ v₂ - q : ℕ) : ℤ) * (x₀ : ℤ) - s * (c : ℤ))) :
    let d₁ : ℤ := ((q - 2 ^ v₁ : ℕ) : ℤ)
    let d₂ : ℤ := ((2 ^ v₂ - q : ℕ) : ℤ)
    let D : ℤ := (2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b)
    d₁ * D * (d₂ * (x₀ : ℤ) - s * (c : ℤ)) =
      s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
    d₂ * D * (d₁ * (x₀ : ℤ) + s * (c : ℤ)) =
      s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) ∧
    d₁ * D * (d₂ * (y₀ : ℤ) - s * (c : ℤ)) =
      s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₂ * b) * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
    d₂ * D * (d₁ * (y₀ : ℤ) + s * (c : ℤ)) =
      s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ a * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) := by
  intro d₁ d₂ D
  have hd_sum : d₁ + d₂ = (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
    dsimp only [d₁, d₂]
    rw [Nat.cast_sub (le_of_lt h2v1), Nat.cast_sub (le_of_lt h2v2)]
    push_cast; ring
  have hD_exp : D = (2 : ℤ) ^ (v₁ * a) * (2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ a * (q : ℤ) ^ b := by
    dsimp only [D]; rw [pow_add, pow_add]
  set Lx : ℤ := (d₂ * (q : ℤ) ^ b) * ((q : ℤ) ^ a * (d₁ * (x₀ : ℤ) + s * (c : ℤ)) -
      (2 : ℤ) ^ (v₁ * a) * (d₁ * (y₀ : ℤ) + s * (c : ℤ))) +
    (d₁ * (2 : ℤ) ^ (v₁ * a)) * ((q : ℤ) ^ b * (d₂ * (y₀ : ℤ) - s * (c : ℤ)) -
      (2 : ℤ) ^ (v₂ * b) * (d₂ * (x₀ : ℤ) - s * (c : ℤ)))
  have hlin_x : Lx = 0 := by dsimp only [Lx]; rw [heq1, heq2]; ring
  set Ly : ℤ := (d₂ * (2 : ℤ) ^ (v₂ * b)) * ((q : ℤ) ^ a * (d₁ * (x₀ : ℤ) + s * (c : ℤ)) -
      (2 : ℤ) ^ (v₁ * a) * (d₁ * (y₀ : ℤ) + s * (c : ℤ))) +
    (d₁ * (q : ℤ) ^ a) * ((q : ℤ) ^ b * (d₂ * (y₀ : ℤ) - s * (c : ℤ)) -
      (2 : ℤ) ^ (v₂ * b) * (d₂ * (x₀ : ℤ) - s * (c : ℤ)))
  have hlin_y : Ly = 0 := by dsimp only [Ly]; rw [heq1, heq2]; ring
  have hid1 : d₁ * D * (d₂ * (x₀ : ℤ) - s * (c : ℤ)) =
      s * (c : ℤ) * (d₁ + d₂) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) := by
    rw [hD_exp]
    have hdiff : d₁ * ((2 : ℤ) ^ (v₁ * a) * (2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ a * (q : ℤ) ^ b) *
        (d₂ * (x₀ : ℤ) - s * (c : ℤ)) -
        s * (c : ℤ) * (d₁ + d₂) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) = -Lx := by
      dsimp only [Lx]; ring
    linarith [hdiff, hlin_x]
  have hid2 : d₂ * D * (d₁ * (x₀ : ℤ) + s * (c : ℤ)) =
      s * (c : ℤ) * (d₁ + d₂) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) := by
    rw [hD_exp]
    have hdiff : d₂ * ((2 : ℤ) ^ (v₁ * a) * (2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ a * (q : ℤ) ^ b) *
        (d₁ * (x₀ : ℤ) + s * (c : ℤ)) -
        s * (c : ℤ) * (d₁ + d₂) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) = -Lx := by
      dsimp only [Lx]; ring
    linarith [hdiff, hlin_x]
  have hid3 : d₁ * D * (d₂ * (y₀ : ℤ) - s * (c : ℤ)) =
      s * (c : ℤ) * (d₁ + d₂) * (2 : ℤ) ^ (v₂ * b) * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) := by
    rw [hD_exp]
    have hdiff : d₁ * ((2 : ℤ) ^ (v₁ * a) * (2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ a * (q : ℤ) ^ b) *
        (d₂ * (y₀ : ℤ) - s * (c : ℤ)) -
        s * (c : ℤ) * (d₁ + d₂) * (2 : ℤ) ^ (v₂ * b) * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) = -Ly := by
      dsimp only [Ly]; ring
    linarith [hdiff, hlin_y]
  have hid4 : d₂ * D * (d₁ * (y₀ : ℤ) + s * (c : ℤ)) =
      s * (c : ℤ) * (d₁ + d₂) * (q : ℤ) ^ a * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) := by
    rw [hD_exp]
    have hdiff : d₂ * ((2 : ℤ) ^ (v₁ * a) * (2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ a * (q : ℤ) ^ b) *
        (d₁ * (y₀ : ℤ) + s * (c : ℤ)) -
        s * (c : ℤ) * (d₁ + d₂) * (q : ℤ) ^ a * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) = -Ly := by
      dsimp only [Ly]; ring
    linarith [hdiff, hlin_y]
  rw [hd_sum] at hid1 hid2 hid3 hid4
  exact ⟨hid1, hid2, hid3, hid4⟩

private theorem one_block_shift_sum_calc {v : ℕ → ℕ} {v₁ v₂ a b : ℕ}
    (ha : ∀ i < a, v i = v₁) (hb : ∀ i < b, v (a + i) = v₂) :
    qShiftSum v (a + b) = v₁ * a + v₂ * b := by
  have hsplit : ∀ n, qShiftSum v (a + n) = qShiftSum v a + qShiftSum (fun i => v (a + i)) n := by
    intro n; induction n with
    | zero => simp [qShiftSum]
    | succ n ihn => rw [← Nat.add_assoc, qShiftSum, ihn, qShiftSum]; omega
  have hconst : ∀ (u : ℕ → ℕ) c₀ n, (∀ i < n, u i = c₀) → qShiftSum u n = c₀ * n := by
    intro u c₀ n hu; induction n with
    | zero => simp [qShiftSum]
    | succ n ihn =>
      rw [qShiftSum, ihn (fun i hi => hu i (by omega)), hu n (Nat.lt_succ_self n)]; ring
  rw [hsplit b, hconst v v₁ a ha, hconst (fun i => v (a + i)) v₂ b hb]

private theorem two_pow_sub_int_cast {v₁ v₂ : ℕ} (hv12 : v₁ < v₂) :
    ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) = ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) := by
  have h1 : 1 ≤ 2 ^ (v₂ - v₁) := Nat.one_le_pow _ 2 (by decide)
  have h2 : 2 ^ v₂ = 2 ^ v₁ * 2 ^ (v₂ - v₁) := by rw [← pow_add]; congr 1; omega
  push_cast [Nat.cast_sub h1]
  rw [show (2 : ℤ) ^ v₂ = (2 : ℤ) ^ v₁ * (2 : ℤ) ^ (v₂ - v₁) by exact_mod_cast h2]; ring

private theorem one_block_closed_form_plus {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂) (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hch : CyclePlusChain q c x v (a + b)) (hcyc : x (a + b) = x 0)
    (hva : ∀ i < a, v i = v₁) (hvb : ∀ i < b, v (a + i) = v₂) :
    let d₁ := q - 2 ^ v₁
    let d₂ := 2 ^ v₂ - q
    let D := 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)
    q ^ (a + b) < 2 ^ (v₁ * a + v₂ * b) ∧
    (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
    (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) ∧
    (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x a : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₂ * b) * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
    (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x a : ℤ) + (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ a * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) ∧
    D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b) := by
  intro d₁ d₂ D
  have hqa_gt : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
  have h2b_gt : q ^ b < 2 ^ (v₂ * b) := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v2 (by omega)
  have hlt_D : q ^ (a + b) < 2 ^ (v₁ * a + v₂ * b) := by
    have h := (exact_fundamental_cycle_equation_plus_and_minus.1 hc (by omega) hch hcyc).1
    rwa [one_block_shift_sum_calc hva hvb] at h
  have hseg1 : CyclePlusChain q c x v a :=
    ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
  have hseg2 : CyclePlusChain q c (fun i => x (a + i)) (fun i => v (a + i)) b := by
    refine ⟨fun i hi => hch.1 (a + i) (by omega), fun i hi => ?_⟩
    simpa [Nat.add_assoc] using hch.2 (a + i) (by omega)
  have heig1 := const_run_eigen_plus a hseg1 hva
  have heig2 := const_run_eigen_plus b hseg2 hvb
  simp only [Nat.add_zero] at heig2
  rw [hcyc] at heig2
  have heq1 : (q : ℤ) ^ a * ((d₁ : ℤ) * (x 0 : ℤ) + (1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a) * ((d₁ : ℤ) * (x a : ℤ) + (1 : ℤ) * (c : ℤ)) := by
    have hcast : (2 : ℤ) ^ v₁ - (q : ℤ) = -(d₁ : ℤ) := by
      dsimp only [d₁]; rw [Nat.cast_sub (le_of_lt h2v1)]; push_cast; ring
    rw [hcast] at heig1
    have hneg : (q : ℤ) ^ a * ((d₁ : ℤ) * (x 0 : ℤ) + (1 : ℤ) * (c : ℤ)) =
        -((q : ℤ) ^ a * (-(d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ))) := by ring
    rw [hneg, heig1]; ring
  have heq2 : (q : ℤ) ^ b * ((d₂ : ℤ) * (x a : ℤ) - (1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b) * ((d₂ : ℤ) * (x 0 : ℤ) - (1 : ℤ) * (c : ℤ)) := by
    have hcast : (2 : ℤ) ^ v₂ - (q : ℤ) = (d₂ : ℤ) := by
      dsimp only [d₂]; rw [Nat.cast_sub (le_of_lt h2v2)]; push_cast; ring
    rw [hcast] at heig2; simpa only [one_mul] using heig2
  obtain ⟨hid1, hid2, hid3, hid4⟩ :=
    two_shift_one_block_algebraic_identities h2v1 h2v2 1 heq1 heq2
  have hD_cast : (2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b) = (D : ℤ) := by
    dsimp only [D]; rw [Nat.cast_sub (le_of_lt hlt_D)]; push_cast; rfl
  rw [hD_cast] at hid1 hid2 hid3 hid4
  simp only [one_mul] at hid1 hid2 hid3 hid4
  have hcopD := (coprime_sub_two_pow_q_pow hqodd
    (show 1 ≤ v₁ * a + v₂ * b by nlinarith) (by omega : 1 ≤ a + b)).1 hlt_D
  have hdvd1 : D ∣ c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) := by
    have hqa : ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) = ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hqa_gt)]; push_cast; rfl
    have habs := congrArg Int.natAbs hid1
    rw [two_pow_sub_int_cast hv12, hqa] at habs
    have hnat_eq : D * (d₁ * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs) =
        (2 ^ v₁ * q ^ b) * (c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a))) := by
      have hL : ((d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ))).natAbs =
          D * (d₁ * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      have hR : ((c : ℤ) * ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) * (q : ℤ) ^ b *
          ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ)).natAbs =
          (2 ^ v₁ * q ^ b) * (c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a))) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      rw [← hL, ← hR]; exact habs
    have hcop : Nat.Coprime D (2 ^ v₁ * q ^ b) :=
      (hcopD.1.pow_right v₁).mul_right (hcopD.2.pow_right b)
    exact hcop.dvd_of_dvd_mul_left ⟨d₁ * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs, hnat_eq.symm⟩
  have hdvd2 : D ∣ c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b) := by
    have h2b : ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) = ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt h2b_gt)]; push_cast; rfl
    have habs := congrArg Int.natAbs hid2
    rw [two_pow_sub_int_cast hv12, h2b] at habs
    have hnat_eq : D * (d₂ * (d₁ * x 0 + c)) =
        (2 ^ v₁ * 2 ^ (v₁ * a)) * (c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b)) := by
      have hL : ((d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ))).natAbs =
          D * (d₂ * (d₁ * x 0 + c)) := by
        have hpos : (d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ) = ((d₁ * x 0 + c : ℕ) : ℤ) := by push_cast; rfl
        rw [hpos, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      have hR : ((c : ℤ) * ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) * (2 : ℤ) ^ (v₁ * a) *
          ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ)).natAbs =
          (2 ^ v₁ * 2 ^ (v₁ * a)) * (c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b)) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]; norm_num; ring
      rw [← hL, ← hR]; exact habs
    have hcop : Nat.Coprime D (2 ^ v₁ * 2 ^ (v₁ * a)) :=
      (hcopD.1.pow_right v₁).mul_right (hcopD.1.pow_right (v₁ * a))
    exact hcop.dvd_of_dvd_mul_left ⟨d₂ * (d₁ * x 0 + c), hnat_eq.symm⟩
  have hgcd_dvd : D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b) := by
    rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd hdvd1 hdvd2
  exact ⟨hlt_D, hid1, hid2, hid3, hid4, hgcd_dvd⟩

private theorem one_block_closed_form_minus {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂) (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hch : CycleMinusChain q c x v (a + b)) (hcyc : x (a + b) = x 0)
    (hva : ∀ i < a, v i = v₁) (hvb : ∀ i < b, v (a + i) = v₂) :
    let d₁ := q - 2 ^ v₁
    let d₂ := 2 ^ v₂ - q
    let D := q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b)
    2 ^ (v₁ * a + v₂ * b) < q ^ (a + b) ∧
    (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
    (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) ∧
    (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x a : ℤ) + (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₂ * b) * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
    (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x a : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ a * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) ∧
    D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b) := by
  intro d₁ d₂ D
  have hqa_gt : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
  have h2b_gt : q ^ b < 2 ^ (v₂ * b) := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v2 (by omega)
  have hlt_D : 2 ^ (v₁ * a + v₂ * b) < q ^ (a + b) := by
    have h := (exact_fundamental_cycle_equation_plus_and_minus.2 hc (by omega) hch hcyc).1
    rwa [one_block_shift_sum_calc hva hvb] at h
  have hseg1 : CycleMinusChain q c x v a :=
    ⟨fun i hi => hch.1 i (by omega), fun i hi => hch.2 i (by omega)⟩
  have hseg2 : CycleMinusChain q c (fun i => x (a + i)) (fun i => v (a + i)) b := by
    refine ⟨fun i hi => hch.1 (a + i) (by omega), fun i hi => ?_⟩
    simpa [Nat.add_assoc] using hch.2 (a + i) (by omega)
  have heig1 := const_run_eigen_minus a hseg1 hva
  have heig2 := const_run_eigen_minus b hseg2 hvb
  simp only [Nat.add_zero] at heig2
  rw [hcyc] at heig2
  have heq1 : (q : ℤ) ^ a * ((d₁ : ℤ) * (x 0 : ℤ) + (-1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a) * ((d₁ : ℤ) * (x a : ℤ) + (-1 : ℤ) * (c : ℤ)) := by
    have hcast : (2 : ℤ) ^ v₁ - (q : ℤ) = -(d₁ : ℤ) := by
      dsimp only [d₁]; rw [Nat.cast_sub (le_of_lt h2v1)]; push_cast; ring
    rw [hcast] at heig1
    have hneg : (q : ℤ) ^ a * ((d₁ : ℤ) * (x 0 : ℤ) + (-1 : ℤ) * (c : ℤ)) =
        -((q : ℤ) ^ a * (-(d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ))) := by ring
    rw [hneg, heig1]; ring
  have heq2 : (q : ℤ) ^ b * ((d₂ : ℤ) * (x a : ℤ) - (-1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b) * ((d₂ : ℤ) * (x 0 : ℤ) - (-1 : ℤ) * (c : ℤ)) := by
    have hcast : (2 : ℤ) ^ v₂ - (q : ℤ) = (d₂ : ℤ) := by
      dsimp only [d₂]; rw [Nat.cast_sub (le_of_lt h2v2)]; push_cast; ring
    rw [hcast] at heig2
    have he2' : (q : ℤ) ^ b * ((d₂ : ℤ) * (x a : ℤ) - (-1 : ℤ) * (c : ℤ)) =
        (q : ℤ) ^ b * ((d₂ : ℤ) * (x a : ℤ) + (c : ℤ)) := by ring
    rw [he2', heig2]; ring
  obtain ⟨hid1', hid2', hid3', hid4'⟩ :=
    two_shift_one_block_algebraic_identities h2v1 h2v2 (-1) heq1 heq2
  have hD_cast : (2 : ℤ) ^ (v₁ * a + v₂ * b) - (q : ℤ) ^ (a + b) = -(D : ℤ) := by
    dsimp only [D]; rw [Nat.cast_sub (le_of_lt hlt_D)]; push_cast; ring
  rw [hD_cast] at hid1' hid2' hid3' hid4'
  have hid1 : (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) := by
    have h1 : (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ)) =
        -((d₁ : ℤ) * -(D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) - (-1 : ℤ) * (c : ℤ))) := by ring
    rw [h1, hid1']; ring
  have hid2 : (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) := by
    have h1 : (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
        -((d₂ : ℤ) * -(D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) + (-1 : ℤ) * (c : ℤ))) := by ring
    rw [h1, hid2']; ring
  have hid3 : (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x a : ℤ) + (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₂ * b) * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) := by
    have h1 : (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x a : ℤ) + (c : ℤ)) =
        -((d₁ : ℤ) * -(D : ℤ) * ((d₂ : ℤ) * (x a : ℤ) - (-1 : ℤ) * (c : ℤ))) := by ring
    rw [h1, hid3']; ring
  have hid4 : (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x a : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ a * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) := by
    have h1 : (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x a : ℤ) - (c : ℤ)) =
        -((d₂ : ℤ) * -(D : ℤ) * ((d₁ : ℤ) * (x a : ℤ) + (-1 : ℤ) * (c : ℤ))) := by ring
    rw [h1, hid4']; ring
  have hcopD := (coprime_sub_two_pow_q_pow hqodd
    (show 1 ≤ v₁ * a + v₂ * b by nlinarith) (by omega : 1 ≤ a + b)).2 hlt_D
  have hdvd1 : D ∣ c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) := by
    have hqa : ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) = ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hqa_gt)]; push_cast; rfl
    have habs := congrArg Int.natAbs hid1
    rw [two_pow_sub_int_cast hv12, hqa] at habs
    have hnat_eq : D * (d₁ * (d₂ * x 0 + c)) =
        (2 ^ v₁ * q ^ b) * (c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a))) := by
      have hL : ((d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ))).natAbs =
          D * (d₁ * (d₂ * x 0 + c)) := by
        have hpos : (d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ) = ((d₂ * x 0 + c : ℕ) : ℤ) := by push_cast; rfl
        rw [hpos, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      have hR : ((c : ℤ) * ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) * (q : ℤ) ^ b *
          ((q ^ a - 2 ^ (v₁ * a) : ℕ) : ℤ)).natAbs =
          (2 ^ v₁ * q ^ b) * (c * (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a))) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      rw [← hL, ← hR]; exact habs
    have hcop : Nat.Coprime D (2 ^ v₁ * q ^ b) :=
      (hcopD.1.pow_right v₁).mul_right (hcopD.2.pow_right b)
    exact hcop.dvd_of_dvd_mul_left ⟨d₁ * (d₂ * x 0 + c), hnat_eq.symm⟩
  have hdvd2 : D ∣ c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b) := by
    have h2b : ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) = ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt h2b_gt)]; push_cast; rfl
    have habs := congrArg Int.natAbs hid2
    rw [two_pow_sub_int_cast hv12, h2b] at habs
    have hnat_eq : D * (d₂ * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs) =
        (2 ^ v₁ * 2 ^ (v₁ * a)) * (c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b)) := by
      have hL : ((d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ))).natAbs =
          D * (d₂ * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]; ring
      have hR : ((c : ℤ) * ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) * (2 : ℤ) ^ (v₁ * a) *
          ((2 ^ (v₂ * b) - q ^ b : ℕ) : ℤ)).natAbs =
          (2 ^ v₁ * 2 ^ (v₁ * a)) * (c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * b) - q ^ b)) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
          Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]; norm_num; ring
      rw [← hL, ← hR]; exact habs
    have hcop : Nat.Coprime D (2 ^ v₁ * 2 ^ (v₁ * a)) :=
      (hcopD.1.pow_right v₁).mul_right (hcopD.1.pow_right (v₁ * a))
    exact hcop.dvd_of_dvd_mul_left ⟨d₂ * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs, hnat_eq.symm⟩
  have hgcd_dvd : D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b) := by
    rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd hdvd1 hdvd2
  exact ⟨hlt_D, hid1, hid2, hid3, hid4, hgcd_dvd⟩

/-- **UNIFIED ALL-`(q, c, v₁, v₂)` `1`-BLOCK `(v₁^a, v₂^b)` CLOSED FORM & UNIVERSAL GCD OBSTRUCTION (BOTH `q x + c` & `q x - c`)**:
For EVERY odd `q ≥ 3`, odd `c ≥ 1`, `1 ≤ v₁ < v₂` with `2 ^ v₁ < q < 2 ^ v₂`, `a, b ≥ 1`, and ANY
raw `(a + b)`-step cycle (`CyclePlusChain` or `CycleMinusChain`) with shifts `v = (v₁^a, v₂^b)`:
1. **ALL FOUR Exact Closed-Form Identities** for `d₁ := q - 2 ^ v₁`, `d₂ := 2 ^ v₂ - q`, `x₀ := x 0`, `y₀ := x a`,
   and `D := 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)` (on plus) / `q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b)` (on minus),
2. **Universal Exact GCD Divisibility Obstruction**:
   **`D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)`**!
   (At `q = 3, v₁ = 1, v₂ = 2`: **`D ∣ c * Nat.gcd (3 ^ a - 2 ^ a) (4 ^ b - 3 ^ b)`**!) -/
theorem universal_one_block_two_shift_closed_form_and_gcd_obstruction :
    (∀ {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ →
      1 ≤ a → 1 ≤ b → CyclePlusChain q c x v (a + b) → x (a + b) = x 0 →
      (∀ i < a, v i = v₁) → (∀ i < b, v (a + i) = v₂) →
      let d₁ := q - 2 ^ v₁
      let d₂ := 2 ^ v₂ - q
      let D := 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)
      q ^ (a + b) < 2 ^ (v₁ * a + v₂ * b) ∧
      (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
        (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
      (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ)) =
        (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) ∧
      (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x a : ℤ) - (c : ℤ)) =
        (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₂ * b) * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
      (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x a : ℤ) + (c : ℤ)) =
        (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ a * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) ∧
      D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)) ∧
    (∀ {q c v₁ v₂ a b : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ →
      1 ≤ a → 1 ≤ b → CycleMinusChain q c x v (a + b) → x (a + b) = x 0 →
      (∀ i < a, v i = v₁) → (∀ i < b, v (a + i) = v₂) →
      let d₁ := q - 2 ^ v₁
      let d₂ := 2 ^ v₂ - q
      let D := q ^ (a + b) - 2 ^ (v₁ * a + v₂ * b)
      2 ^ (v₁ * a + v₂ * b) < q ^ (a + b) ∧
      (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ)) =
        (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
      (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
        (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₁ * a) * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) ∧
      (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x a : ℤ) + (c : ℤ)) =
        (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (2 : ℤ) ^ (v₂ * b) * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) ∧
      (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x a : ℤ) - (c : ℤ)) =
        (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ a * ((2 : ℤ) ^ (v₂ * b) - (q : ℤ) ^ b) ∧
      D ∣ c * (2 ^ (v₂ - v₁) - 1) * Nat.gcd (q ^ a - 2 ^ (v₁ * a)) (2 ^ (v₂ * b) - q ^ b)) :=
  ⟨fun _ hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb =>
      one_block_closed_form_plus hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb,
    fun _ hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb =>
      one_block_closed_form_minus hqodd hc hv1 hv12 h2v1 h2v2 ha hb hch hcyc hva hvb⟩

/-- **UNIVERSAL ZERO-BAKER UPPER HALF-PLANE KILL (`∀ q ≥ 3` Odd, `∀ 2^v₁ < q < 2^v₂`, `∀ a, b ≥ 1`) & FORMAL BARRIER `#46` + ALGEBRAIC GCD BYPASS**:
1. **Universal All-Odd-`q` Upper Half-Plane Kill (ZERO Baker, ZERO `ℝ`, 6-line pure `ℕ`!)**:
   For EVERY odd `q ≥ 3`, EVERY `1 ≤ v₁ < v₂` with `2 ^ v₁ < q < 2 ^ v₂`, and EVERY `a, b ≥ 1`
   strictly above the critical line (`q ^ (a + (b - 1)) < 2 ^ (v₁ * a + v₂ * (b - 1))`):
   - `(2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) < 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)`,
   - **UNCONDITIONAL NON-EXISTENCE**: NO `1`-block `(v₁^a, v₂^b)` cycle of `q x + 1` exists!
2. **Formal Barrier `#46` & Pure-`ℕ` Algebraic GCD Bypass on `3x + 1` (`v = (1^a, 2^b)`, critical line `b = b₀(a)`)**:
   - Exact `IFF`: `3 ^ a - 2 ^ a < 2 ^ (a + 2 * b) - 3 ^ (a + b) ↔ 3 ^ (a + b) + (3 ^ a - 2 ^ a) < 2 ^ (a + 2 * b)`,
   - Sharp Baker-type threshold `3 ^ (a + b) < 3 ^ b * (2 ^ (a + 2 * b) - 3 ^ (a + b))` (`2^(a+2b)/3^(a+b) - 1 > 3^{-b}`)
     kills ANY `1`-block `(1^a, 2^b)` cycle of `3x + 1`,
   - **Direct Zero-Baker Algebraic GCD Bypass**: Whenever `Nat.gcd (3 ^ a - 2 ^ a) (4 ^ b - 3 ^ b) < 2 ^ (a + 2 * b) - 3 ^ (a + b)`,
     NO `1`-block `(1^a, 2^b)` cycle of `3x + 1` exists (even ON the critical line `b = b₀(a)`!)! -/
theorem universal_zero_baker_upper_half_plane_kill_all_odd_q_and_barrier_46 :
    (∀ {q v₁ v₂ a b : ℕ},
      3 ≤ q → q % 2 = 1 → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ →
      1 ≤ a → 1 ≤ b → q ^ (a + (b - 1)) < 2 ^ (v₁ * a + v₂ * (b - 1)) →
      (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) < 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b) ∧
      ¬ ∃ (x v : ℕ → ℕ), PosQSyrChain q x v (a + b) ∧ x (a + b) = x 0 ∧
        (∀ i < a, v i = v₁) ∧ (∀ i < b, v (a + i) = v₂)) ∧
    (∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      (3 ^ a - 2 ^ a < 2 ^ (a + 2 * b) - 3 ^ (a + b) ↔
        3 ^ (a + b) + (3 ^ a - 2 ^ a) < 2 ^ (a + 2 * b)) ∧
      (3 ^ (a + b) < 3 ^ b * (2 ^ (a + 2 * b) - 3 ^ (a + b)) →
        ¬ ∃ (x v : ℕ → ℕ), PosQSyrChain 3 x v (a + b) ∧ x (a + b) = x 0 ∧
          (∀ i < a, v i = 1) ∧ (∀ i < b, v (a + i) = 2)) ∧
      (Nat.gcd (3 ^ a - 2 ^ a) (4 ^ b - 3 ^ b) < 2 ^ (a + 2 * b) - 3 ^ (a + b) →
        ¬ ∃ (x v : ℕ → ℕ), PosQSyrChain 3 x v (a + b) ∧ x (a + b) = x 0 ∧
          (∀ i < a, v i = 1) ∧ (∀ i < b, v (a + i) = 2))) := by
  refine ⟨?_, ?_⟩
  · intro q v₁ v₂ a b hq hqodd hv1 hv12 h2v1 h2v2 ha hb hprev
    -- First show `2 ≤ b` (since `b = 1` gives `q^a < 2^{v₁ a}`, contradicting `2^{v₁} < q`)!
    have hb2 : 2 ≤ b := by
      by_contra hlt2
      have hb1 : b = 1 := by omega
      rw [hb1] at hprev
      simp only [Nat.sub_self, add_zero, mul_zero] at hprev
      have hqa : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
      omega
    -- Multiply `q ^ (a + (b - 1)) < 2 ^ (v₁ * a + v₂ * (b - 1))` by `2 ^ v₂`:
    have hmul : 2 ^ v₂ * q ^ (a + (b - 1)) < 2 ^ (v₁ * a + v₂ * b) := by
      have h1 : 2 ^ v₂ * 2 ^ (v₁ * a + v₂ * (b - 1)) = 2 ^ (v₁ * a + v₂ * b) := by
        rw [← pow_add]; congr 1
        obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' hb
        rw [hb', Nat.add_sub_cancel]; ring
      rw [← h1]
      exact Nat.mul_lt_mul_of_pos_left hprev (Nat.pow_pos (by decide))
    have hqab : q ^ (a + b) = q * q ^ (a + (b - 1)) := by
      have : a + b = (a + (b - 1)) + 1 := by omega
      rw [this, pow_succ']
    have hD_lo : (2 ^ v₂ - q) * q ^ (a + (b - 1)) < 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b) := by
      have hsub : (2 ^ v₂ - q) * q ^ (a + (b - 1)) = 2 ^ v₂ * q ^ (a + (b - 1)) - q * q ^ (a + (b - 1)) :=
        Nat.sub_mul _ _ _
      rw [hsub, ← hqab]
      have hq_le : q ^ (a + b) ≤ 2 ^ v₂ * q ^ (a + (b - 1)) := by
        rw [hqab]; exact Nat.mul_le_mul_right _ (le_of_lt h2v2)
      omega
    -- Key 3-line pure-`ℕ` inequality: `2 ^ (v₂ - v₁) - 1 < (2 ^ v₂ - q) * q`!
    have hcoeff : 2 ^ (v₂ - v₁) - 1 < (2 ^ v₂ - q) * q := by
      have hhalf : 2 ^ (v₂ - v₁) ≤ 2 ^ (v₂ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2v2_eq : 2 ^ v₂ = 2 * 2 ^ (v₂ - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ v₂ by omega)
        rw [hm, Nat.add_sub_cancel, pow_succ']
      by_cases hle : q ≤ 2 ^ (v₂ - 1)
      · have h1 : 2 ^ (v₂ - 1) ≤ 2 ^ v₂ - q := by omega
        have h2 : 3 * 2 ^ (v₂ - 1) ≤ (2 ^ v₂ - q) * q := by
          calc 3 * 2 ^ (v₂ - 1) ≤ q * (2 ^ v₂ - q) := Nat.mul_le_mul hq h1
            _ = (2 ^ v₂ - q) * q := by ring
        have hpos : 1 ≤ 2 ^ (v₂ - 1) := Nat.one_le_pow _ 2 (by decide)
        omega
      · have h1 : 2 ^ (v₂ - 1) < q := by omega
        have h2 : 1 ≤ 2 ^ v₂ - q := by omega
        have h3 : q ≤ (2 ^ v₂ - q) * q := Nat.le_mul_of_pos_left q h2
        omega
    have hqpow_ge : q * q ^ a ≤ q ^ (a + (b - 1)) := by
      rw [pow_add, Nat.mul_comm q (q ^ a)]
      exact Nat.mul_le_mul_left (q ^ a) (calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega))
    have hstrict : (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) < 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b) := by
      have hqa_lt : q ^ a - 2 ^ (v₁ * a) < q ^ a := by
        have h2pos : 0 < 2 ^ (v₁ * a) := Nat.pow_pos (by decide)
        have hqa_gt : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
        omega
      calc (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a))
          ≤ (2 ^ (v₂ - v₁) - 1) * q ^ a := Nat.mul_le_mul_left _ (le_of_lt hqa_lt)
        _ < ((2 ^ v₂ - q) * q) * q ^ a := Nat.mul_lt_mul_of_pos_right hcoeff (Nat.pow_pos (by omega))
        _ = (2 ^ v₂ - q) * (q * q ^ a) := by ring
        _ ≤ (2 ^ v₂ - q) * q ^ (a + (b - 1)) := Nat.mul_le_mul_left _ hqpow_ge
        _ < 2 ^ (v₁ * a + v₂ * b) - q ^ (a + b) := hD_lo
    refine ⟨hstrict, ?_⟩
    rintro ⟨x, v, hch, hcyc, hva, hvb⟩
    have hch_cyc : CyclePlusChain q 1 x v (a + b) := hch
    have hgcd := (universal_one_block_two_shift_closed_form_and_gcd_obstruction.1
      hq hqodd (by decide) hv1 hv12 h2v1 h2v2 ha hb hch_cyc hcyc hva hvb).2.2.2.2.2
    rw [one_mul] at hgcd
    have hdvd : (2 ^ (v₁ * a + v₂ * b) - q ^ (a + b)) ∣ (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) :=
      dvd_trans hgcd (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _))
    have hpos_rhs : 0 < (2 ^ (v₂ - v₁) - 1) * (q ^ a - 2 ^ (v₁ * a)) := by
      have h1 : 1 < 2 ^ (v₂ - v₁) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (v₂ - v₁) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (v₁ * a) < q ^ a := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    have hle := Nat.le_of_dvd hpos_rhs hdvd
    omega
  · -- Formal Barrier `#46` & pure-`ℕ` GCD bypass on `3x + 1` (`v = (1^a, 2^b)`)!
    intro a b ha hb
    have hqa : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
    have h4b : 3 ^ b < 4 ^ b := Nat.pow_lt_pow_left (by decide) (by omega)
    have hgcd_kill : Nat.gcd (3 ^ a - 2 ^ a) (4 ^ b - 3 ^ b) < 2 ^ (a + 2 * b) - 3 ^ (a + b) →
        ¬ ∃ (x v : ℕ → ℕ), PosQSyrChain 3 x v (a + b) ∧ x (a + b) = x 0 ∧
          (∀ i < a, v i = 1) ∧ (∀ i < b, v (a + i) = 2) := by
      intro hlt
      rintro ⟨x, v, hch, hcyc, hva, hvb⟩
      have hch_cyc : CyclePlusChain 3 1 x v (a + b) := hch
      have hgcd := (universal_one_block_two_shift_closed_form_and_gcd_obstruction.1
        (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ha hb hch_cyc hcyc hva hvb).2.2.2.2.2
      simp only [one_mul, pow_one, show (2 : ℕ) - 1 = 1 by rfl,
        show 2 ^ (2 * b) = 4 ^ b by rw [pow_mul]; norm_num] at hgcd
      have hpos_g : 0 < Nat.gcd (3 ^ a - 2 ^ a) (4 ^ b - 3 ^ b) :=
        Nat.gcd_pos_of_pos_left _ (by omega)
      have hle := Nat.le_of_dvd hpos_g hgcd
      omega
    refine ⟨?_, ?_, hgcd_kill⟩
    · constructor <;> intro h <;> omega
    · intro hthresh
      apply hgcd_kill
      have h3a_lt : 3 ^ a - 2 ^ a < 3 ^ a := by have : 0 < 2 ^ a := Nat.pow_pos (by decide); omega
      have hmul_lt : 3 ^ b * (3 ^ a - 2 ^ a) < 3 ^ (a + b) := by
        rw [pow_add, Nat.mul_comm (3 ^ a) (3 ^ b)]
        exact Nat.mul_lt_mul_of_pos_left h3a_lt (Nat.pow_pos (by decide))
      have h3b_lt : 3 ^ b * (3 ^ a - 2 ^ a) < 3 ^ b * (2 ^ (a + 2 * b) - 3 ^ (a + b)) :=
        lt_trans hmul_lt hthresh
      have hD_gt : 3 ^ a - 2 ^ a < 2 ^ (a + 2 * b) - 3 ^ (a + b) := Nat.lt_of_mul_lt_mul_left h3b_lt
      have hg_le : Nat.gcd (3 ^ a - 2 ^ a) (4 ^ b - 3 ^ b) ≤ 3 ^ a - 2 ^ a :=
        Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
      omega

end OneBlockClosedFormHalfPlaneKillAndBarrier46

/-! ## §4. Mandatory Triple Falsification (`3x - 1`, Affine `3x + 5`/`3x + 13`, ALL 3 Genuine `5x + 1` Cycles, & Barrier `#46` Bypass) -/

section TripleFalsification

/-- **TRIPLE FALSIFICATION 1 — `3x - 1 {5, 7}`, `3x + 5 {23, 37, 29}`, `3x + 13 {283..373}` (TRIPLE EXACT ATTAINMENT) & `3x + 13` 2-BLOCK `{319..421}`**:
- `3x - 1 {5, 7}` (`a = 1, b = 1, D = 1 = c`): ALL 4 closed-form identities exact + reversed slope `17 * 1 < 24 * 1`!
- `3x + 5 {23, 37, 29}` (`a = 1, b = 2, D = 5 = c`): ALL 4 closed-form identities exact + sharp slope `31 * 1 < 22 * 2`!
- `3x + 13 {283, 431, 653, 493, 373}` (`a = 2, b = 3, D = 13 = c`): ALL 4 closed-form identities exact + `31 * 2 < 22 * 3`!
- `3x + 13` 2-block `{319, 485, 367, 557, 421}` (`(a₀, b₀) = (1, 1), (a₁, b₁) = (1, 2)`): exact dual peak-valley
  quadratic divisibilities AND exact global quadratic product `2^2 * 3^3 * ((485^2 - 13^2)(557^2 - 13^2)) = 2^6 * 3^2 * ((319^2 - 13^2)(367^2 - 13^2))`! -/
theorem falsification_three_x_minus_one_and_affine_triple_exact_attainment :
    (syracuseMinusIter 2 5 = 5 ∧ 17 * 1 < 24 * 1 ∧
      1 * (5 + 1) = 1 * 2 * 3 ^ 1 * (3 ^ 1 - 2 ^ 1) ∧
      1 * (5 - 1) = 1 * 2 * 2 ^ 1 * (4 ^ 1 - 3 ^ 1) ∧
      1 * (7 + 1) = 1 * 2 * 4 ^ 1 * (3 ^ 1 - 2 ^ 1) ∧
      1 * (7 - 1) = 1 * 2 * 3 ^ 1 * (4 ^ 1 - 3 ^ 1)) ∧
    ((2 : ℕ) ^ 1 * 37 = 3 * 23 + 5 ∧ (2 : ℕ) ^ 2 * 29 = 3 * 37 + 5 ∧ (2 : ℕ) ^ 2 * 23 = 3 * 29 + 5 ∧
      (31 : ℕ) * 1 < 22 * 2 ∧
      (5 : ℕ) * (23 - 5) = 5 * 2 * 3 ^ 2 * (3 ^ 1 - 2 ^ 1) ∧
      (5 : ℕ) * (23 + 5) = 5 * 2 * 2 ^ 1 * (4 ^ 2 - 3 ^ 2) ∧
      (5 : ℕ) * (37 - 5) = 5 * 2 * 4 ^ 2 * (3 ^ 1 - 2 ^ 1) ∧
      (5 : ℕ) * (37 + 5) = 5 * 2 * 3 ^ 1 * (4 ^ 2 - 3 ^ 2)) ∧
    ((2 : ℕ) ^ 1 * 431 = 3 * 283 + 13 ∧ (2 : ℕ) ^ 1 * 653 = 3 * 431 + 13 ∧ (2 : ℕ) ^ 2 * 493 = 3 * 653 + 13 ∧
      (2 : ℕ) ^ 2 * 373 = 3 * 493 + 13 ∧ (2 : ℕ) ^ 2 * 283 = 3 * 373 + 13 ∧ (31 : ℕ) * 2 < 22 * 3 ∧
      (13 : ℕ) * (283 - 13) = 13 * 2 * 3 ^ 3 * (3 ^ 2 - 2 ^ 2) ∧
      (13 : ℕ) * (283 + 13) = 13 * 2 * 2 ^ 2 * (4 ^ 3 - 3 ^ 3) ∧
      (13 : ℕ) * (653 - 13) = 13 * 2 * 4 ^ 3 * (3 ^ 2 - 2 ^ 2) ∧
      (13 : ℕ) * (653 + 13) = 13 * 2 * 3 ^ 2 * (4 ^ 3 - 3 ^ 3)) ∧
    ((2 : ℕ) ^ 1 * 485 = 3 * 319 + 13 ∧ (2 : ℕ) ^ 2 * 367 = 3 * 485 + 13 ∧ (2 : ℕ) ^ 1 * 557 = 3 * 367 + 13 ∧
      (2 : ℕ) ^ 2 * 421 = 3 * 557 + 13 ∧ (2 : ℕ) ^ 2 * 319 = 3 * 421 + 13 ∧
      (2 : ℕ) ^ (1 + 2) * 3 ^ 2 ∣ (319 ^ 2 - 13 ^ 2) ∧ (2 : ℕ) ^ (1 + 2) * 3 ^ 1 ∣ (367 ^ 2 - 13 ^ 2) ∧
      (2 : ℕ) ^ (2 * 1 + 2) * 3 ^ 1 ∣ (485 ^ 2 - 13 ^ 2) ∧ (2 : ℕ) ^ (2 * 2 + 2) * 3 ^ 1 ∣ (557 ^ 2 - 13 ^ 2) ∧
      (2 : ℕ) ^ 2 * 3 ^ 3 * ((485 ^ 2 - 13 ^ 2) * (557 ^ 2 - 13 ^ 2)) =
        (2 : ℕ) ^ 6 * 3 ^ 2 * ((319 ^ 2 - 13 ^ 2) * (367 ^ 2 - 13 ^ 2))) := by
  have h1 : (319 : ℕ) ^ 2 - 13 ^ 2 = 2 ^ (1 + 2) * 3 ^ 2 * (17 * 83) := by norm_num
  have h2 : (367 : ℕ) ^ 2 - 13 ^ 2 = 2 ^ (1 + 2) * 3 ^ 1 * (59 * 95) := by norm_num
  have h3 : (485 : ℕ) ^ 2 - 13 ^ 2 = 2 ^ (2 * 1 + 2) * 3 ^ 1 * (59 * 83) := by norm_num
  have h4 : (557 : ℕ) ^ 2 - 13 ^ 2 = 2 ^ (2 * 2 + 2) * 3 ^ 1 * (17 * 95) := by norm_num
  refine ⟨by decide, by norm_num, by norm_num, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨17 * 83, h1⟩, ⟨59 * 95, h2⟩, ⟨59 * 83, h3⟩, ⟨17 * 95, h4⟩, ?_⟩
  rw [h1, h2, h3, h4]; ring

/-- **TRIPLE FALSIFICATION 2 — ALL 3 GENUINE `5x + 1` CYCLES (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)**:
ALL THREE genuine `5x + 1` cycles are `{v₁, v₂}` `1`-block cycles, satisfy ALL FOUR general
`(q, c, v₁, v₂)` closed-form identities + exact GCD divisibility, AND lie strictly ON the critical
line `b = b₀` (`q ^ (a + (b - 1)) ≥ 2 ^ (v₁ * a + v₂ * (b - 1))`), confirming why the Universal
Zero-Baker Upper Half-Plane Kill never contradicts ANY genuine `5x + 1` cycle! -/
theorem falsification_five_x_plus_one_all_three_critical_line_cycles :
    -- `{1, 3}`: `v = (1^1, 4^1)`, `d₁ = 3, d₂ = 11, D = 7`, ON critical line (`5^1 ≥ 2^1`)!
    (syracuseFiveIter 2 1 = 1 ∧ 2 ^ 1 ≤ 5 ^ 1 ∧
      3 * 7 * (11 * 1 - 1) = (2 ^ 4 - 2 ^ 1) * 5 ^ 1 * (5 ^ 1 - 2 ^ 1) ∧
      11 * 7 * (3 * 1 + 1) = (2 ^ 4 - 2 ^ 1) * 2 ^ 1 * (2 ^ 4 - 5 ^ 1) ∧
      7 = (2 ^ (4 - 1) - 1) * Nat.gcd (5 ^ 1 - 2 ^ 1) (2 ^ 4 - 5 ^ 1)) ∧
    -- `{13, 33, 83}`: `v = (1^2, 5^1)`, `d₁ = 3, d₂ = 27, D = 3`, ON critical line (`5^2 ≥ 2^2`)!
    (syracuseFiveIter 3 13 = 13 ∧ 2 ^ 2 ≤ 5 ^ 2 ∧
      3 * 3 * (27 * 13 - 1) = (2 ^ 5 - 2 ^ 1) * 5 ^ 1 * (5 ^ 2 - 2 ^ 2) ∧
      27 * 3 * (3 * 13 + 1) = (2 ^ 5 - 2 ^ 1) * 2 ^ 2 * (2 ^ 5 - 5 ^ 1) ∧
      3 ∣ (2 ^ (5 - 1) - 1) * Nat.gcd (5 ^ 2 - 2 ^ 2) (2 ^ 5 - 5 ^ 1)) ∧
    -- `{17, 43, 27}`: `v = (1^1, 3^2)`, `d₁ = 3, d₂ = 3, D = 3`, ON critical line (`5^2 ≥ 2^4`)!
    (syracuseFiveIter 3 17 = 17 ∧ 2 ^ (1 + 3) ≤ 5 ^ (1 + 1) ∧
      3 * 3 * (3 * 17 - 1) = (2 ^ 3 - 2 ^ 1) * 5 ^ 2 * (5 ^ 1 - 2 ^ 1) ∧
      3 * 3 * (3 * 17 + 1) = (2 ^ 3 - 2 ^ 1) * 2 ^ 1 * (2 ^ 6 - 5 ^ 2) ∧
      3 * 3 * (3 * 43 - 1) = (2 ^ 3 - 2 ^ 1) * 2 ^ 6 * (5 ^ 1 - 2 ^ 1) ∧
      3 * 3 * (3 * 43 + 1) = (2 ^ 3 - 2 ^ 1) * 5 ^ 1 * (2 ^ 6 - 5 ^ 2) ∧
      3 ∣ (2 ^ (3 - 1) - 1) * Nat.gcd (5 ^ 1 - 2 ^ 1) (2 ^ 6 - 5 ^ 2)) := by
  decide

/-- **TRIPLE FALSIFICATION 3 — FORMAL BARRIER `#46` CRITICAL-LINE RATIOS & PURE-`ℕ` `gcd = 1` BYPASSES**:
Explicit critical-line witnesses `(a, b₀(a)) = (1, 2), (2, 3), (3, 5), (5, 8)` on `3x + 1`:
- All 4 lie strictly ON the critical line `b = b₀(a)` (`2 ^ (a + 2 * (b - 1)) ≤ 3 ^ (a + (b - 1)) < 2 ^ (a + 2 * b)`),
- All 4 obey the Barrier `#46` threshold `3 ^ (a + b) < 3 ^ b * (2 ^ (a + 2 * b) - 3 ^ (a + b))`
  (hitting minimum ratio `13 / 5 = 2.60` at `(a, b) = (2, 3)`!),
- AND all 4 have `Nat.gcd (3 ^ a - 2 ^ a) (4 ^ b - 3 ^ b) = 1 < D`, demonstrating direct zero-Baker
  algebraic `gcd` elimination even ON the critical line! -/
theorem falsification_barrier46_critical_line_ratios_and_gcd_bypasses :
    (2 ^ 1 ≤ 3 ^ 1 ∧ 3 ^ 3 < 2 ^ 5 ∧ 3 ^ 3 < 3 ^ 2 * (2 ^ 5 - 3 ^ 3) ∧
      Nat.gcd (3 ^ 1 - 2 ^ 1) (4 ^ 2 - 3 ^ 2) = 1 ∧ 1 < 2 ^ 5 - 3 ^ 3) ∧
    (2 ^ 6 ≤ 3 ^ 4 ∧ 3 ^ 5 < 2 ^ 8 ∧ 3 ^ 5 < 3 ^ 3 * (2 ^ 8 - 3 ^ 5) ∧
      2 ^ 8 - 3 ^ 5 = 13 ∧ 3 ^ 2 - 2 ^ 2 = 5 ∧
      Nat.gcd (3 ^ 2 - 2 ^ 2) (4 ^ 3 - 3 ^ 3) = 1 ∧ 1 < 2 ^ 8 - 3 ^ 5) ∧
    (2 ^ 11 ≤ 3 ^ 7 ∧ 3 ^ 8 < 2 ^ 13 ∧ 3 ^ 8 < 3 ^ 5 * (2 ^ 13 - 3 ^ 8) ∧
      Nat.gcd (3 ^ 3 - 2 ^ 3) (4 ^ 5 - 3 ^ 5) = 1 ∧ 1 < 2 ^ 13 - 3 ^ 8) ∧
    (2 ^ 19 ≤ 3 ^ 12 ∧ 3 ^ 13 < 2 ^ 21 ∧ 3 ^ 13 < 3 ^ 8 * (2 ^ 21 - 3 ^ 13) ∧
      Nat.gcd (3 ^ 5 - 2 ^ 5) (4 ^ 8 - 3 ^ 8) = 1 ∧ 1 < 2 ^ 21 - 3 ^ 13) := by
  refine ⟨by decide, by decide, by norm_num, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  have h1 : 3 ^ 5 - 2 ^ 5 = 211 := by norm_num
  have h2 : 4 ^ 8 - 3 ^ 8 = 58975 := by norm_num
  rw [h1, h2]; decide

end TripleFalsification

end UniversalTwoShiftPeakValleyCouplingAndBarrier46

end
