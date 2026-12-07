module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalTwoShiftDualPeakValleyCouplingOneBlockClosedFormHalfPlaneKillAndBarrier46ZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal All-`m` Two-Shift `{v₁, v₂}`-Cycle Exact Closed Form, Telescoping `Σ_B - Σ_A = D` & `D = gcd(Σ_A, Σ_B)` Rigidity, Pure-`ℕ` All-`m` Product Upper Envelope (`B ≤ B₀ + m - 1`), and All-Odd-`q` `2`-Block Critical-Line Collapse (`B = B₀`) (`∀ m ≥ 1`, `∀ q ≥ 3` Odd, ZERO Baker/PNT/`Real.log`/Sieves)

This module generalizes our `1`-block closed-form and `D = gcd` rigidity theorems to ALL block counts
`m ≥ 1`, ALL odd multipliers `q ≥ 3`, ALL affine shifts `c ≥ 1`, and ALL shift pairs `2 ^ v₁ < q < 2 ^ v₂`,
and proves an unconditional zero-Baker all-`m` product upper envelope together with the complete
all-odd-`q` `2`-block critical-line collapse (`B ≥ B₀(q, v₀, A) + 1` unconditionally killed!):

1. **§1. Universal All-`m` Exact Closed Form, Telescoping `Σ_B - Σ_A = D`, & Exact All-`m`
   `D = gcd(Σ_A, Σ_B)` Rigidity (`∀ m ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, `∀ 2^v₁ < q < 2^v₂`)**:
   - Defines pure-`ℕ` recursive block sums `blockSigmaA`, `blockSigmaB`, and factored `blockSigmaADiv`
     satisfying `blockSigmaA (n + 1) = q ^ b n * blockSigmaADiv n`.
   - **Unconditional All-`m` Telescoping Law**:
     `(blockSigmaB m : ℤ) - (blockSigmaA m : ℤ) = (2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B) = D`
     (hence `Nat.gcd Σ_A Σ_B ∣ |D|` unconditionally for EVERY `m ≥ 1`, ZERO cycle hypothesis!).
   - **Exact All-`m` Closed Form (`TwoShiftBlockSystemPlus` & `TwoShiftBlockSystemMinus`)**:
     * `d₁ * D * (d₂ * x 0 ∓ c) = ± c * (2 ^ v₂ - 2 ^ v₁) * Σ_A`,
     * `d₂ * D * (d₁ * x 0 ± c) = ± c * (2 ^ v₂ - 2 ^ v₁) * Σ_B`,
     * Exact all-`m` quotient divisibility **`(|D| / Nat.gcd Σ_A Σ_B) ∣ c * (2 ^ (v₂ - v₁) - 1)`**,
     * **Exact All-`m` Adjacent-Shift `D = gcd` Rigidity (`c = 1, 2 ^ v₀ < q < 2 ^ (v₀ + 1)`)**:
       literal equality **`|2 ^ (v₀ * A + (v₀ + 1) * B) - q ^ (A + B)| = Nat.gcd Σ_A Σ_B`** for EVERY `m ≥ 1`!
     * Exact factored upper bound **`d₁ * D ≤ c * (2 ^ (v₂ - v₁) - 1) * blockSigmaADiv (m - 1)`** on every
       nontrivial `m`-block `q x + c` cycle (`c < d₂ * x 0`).

2. **§2. Universal Pure-`ℕ` All-`m` Product Upper Envelope & Upper Half-Plane Kill `B ≤ B₀ + m - 1`
   (`∀ m ≥ 1`, `∀ q ≥ 3` Odd, `∀ 2^v₁ < q < 2^v₂`, ZERO `ℝ`, ZERO Baker)**:
   - On EVERY nontrivial `m`-block `{v₁, v₂}`-cycle of `q x + c` (`∀ j < m, c < d₂ * x j`):
     **`2 ^ (v₁ * A + v₂ * B) * d₁ ^ m * q ^ B < q ^ (A + B) * ∏_{j < m} (d₁ * q ^ b j + c * (2 ^ (v₂ - v₁) - 1))`**!
   - **All-`m`, All-Odd-`q` Upper Half-Plane Kill (`c = 1`)**:
     Using the universal 2-line bound `2 ^ (v₂ - v₁) - 1 ≤ d₁ * d₂`, unconditionally proves
     **`2 ^ (v₁ * A + v₂ * (B - m)) < q ^ (A + B - m)`** (`B ≤ B₀(q, v₁, v₂, A) + m - 1` for EVERY `m ≥ 1`!).
   - **Sharp `3x + 1` High-Descent (`∀ j < m, 2 ≤ b j`) Compression**:
     **`9 ^ m * 2 ^ (A + 2 * B) < 10 ^ m * 3 ^ (A + B)`** (at `m = 2`: `81 * 2 ^ (A + 2 * B) < 100 * 3 ^ (A + B)`!).

3. **§3. Universal All-Odd-`q` `2`-Block Critical-Line Collapse (`B = B₀(q, v₀, A)`) & `3x + 1`
   `2`-Block Exponential Proximity (`∀ q ≥ 3` Odd, `∀ a₀, b₀, a₁, b₁ ≥ 1`, ZERO Baker)**:
   - **All-Odd-`q` `2`-Block Upper Half-Plane Kill**: For EVERY odd `q ≥ 3` and adjacent shifts
     `2 ^ v₀ < q < 2 ^ (v₀ + 1)`, EVERY nontrivial `2`-block `{v₀, v₀ + 1}`-cycle of `q x + 1` satisfies
     **`2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) < q ^ (A + B - 1)`** (killing the ENTIRE `2`-block upper
     half-plane `B ≥ B₀ + 1` across ALL odd `q ≥ 3`!).
     - For `q ≥ 5`: via `(d₁ * q + 1) ^ 2 < d₁ ^ 2 * q * 2 ^ (v₀ + 1)` (`d₁ * d₂ ≥ 3`)!
     - For `q = 3, v₀ = 1`: Case A (`2 ^ (a 0 + 2 * b 0) ≤ 3 ^ (a 0 + b 0)`) forces `2 ≤ b 1` and
       `s₀ < 2 * 3 ^ (A + B - 1) / 3 < 3 ^ (A + B - 1) < D`; Case B (both blocks `> 1`) forces
       `2 ≤ b 0 ∧ 2 ≤ b 1` and `81 * 2 ^ (A + 2 * B) < 100 * 3 ^ (A + B) < 108 * 3 ^ (A + B)`!
   - **`3x + 1` `2`-Block Critical-Line Exponential Proximity & `(1, 1, 1, 2)` Kill**:
     * Whenever `2 ^ (a 0 + 2 * b 0) ≤ 3 ^ (a 0 + b 0)`, **`3 ^ b 1 * (2 ^ (A + 2 * B) - 3 ^ (A + B)) < 2 * 3 ^ (A + B)`**;
     * Unconditional kill of `(a₀, b₀, a₁, b₁) = (1, 1, 1, 2)` and `(1, 2, 1, 1)` on `3x + 1` via
       `D = 13 ≠ 1 = Nat.gcd 153 166`!

4. **§4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   - `3x + 13` primitive `2`-block `{319, 485, 367, 557, 421}` (`a = [1, 1], b = [1, 2]`, BOTH valleys
     exact, `D = 13, Σ_A = 153, Σ_B = 166, gcd = 1, D / gcd = 13 = c`),
   - `3x + 295` primitive `2`-block `{1213, 1967, 1549, 2471, 1927, 1519}` (`a = [1, 1], b = [1, 3]`,
     `3 ^ 5 = 243 < 256 = 2 ^ 8` strictly in the `2`-block upper half-plane `B = B₀ + 1`, proving
     `c = 1` in our `2`-block critical-line collapse is SHARP!),
   - `3x - 1` replicated `2`-block `{5, 7, 5, 7}` (`D = 17 = Nat.gcd 51 34`) & `3x - 115` primitive
     `2`-block `{251, 319, 421, 287, 373}` (`D = 115, Σ_A = 183, Σ_B = 68, gcd = 1`),
   - ALL THREE genuine positive `5x + 1` cycles (`{1, 3}` + replicated `2`-block `D = 399, Σ_A = 855,
     Σ_B = 1254, gcd = 57, D / gcd = 7 ∣ 2 ^ 3 - 1`, `{13, 33, 83}`, `{17, 43, 27}`)!
-/

@[expose] public section

namespace UniversalAllMBlockTwoShiftClosedFormAndTwoBlockCollapse

open UniversalNineFourthsAndAllOddQEntropy
open UniversalTwoShiftPeakValleyCouplingAndBarrier46

/-! ## §0. Pure-`ℕ` All-`m` Block Sums & Private Arithmetic Helpers -/

/-- Exact all-`m` descent-adjusted block sum `Σ_A(m)` appearing in
`d₁ * D * (d₂ * x 0 ∓ c) = ± c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m`. -/
def blockSigmaA (q v₁ v₂ : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    q ^ (a n + b n) * blockSigmaA q v₁ v₂ a b n +
      2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * q ^ b n * (q ^ a n - 2 ^ (v₁ * a n))

/-- Exact all-`m` ascent-adjusted block sum `Σ_B(m)` appearing in
`d₂ * D * (d₁ * x 0 ± c) = ± c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaB q v₁ v₂ a b m`,
satisfying the exact telescoping identity `Σ_B - Σ_A = 2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)`. -/
def blockSigmaB (q v₁ v₂ : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    q ^ (a n + b n) * blockSigmaB q v₁ v₂ a b n +
      2 ^ (v₁ * (sumSeq a n + a n) + v₂ * sumSeq b n) * (2 ^ (v₂ * b n) - q ^ b n)

/-- Factored `q ^ b n`-divided block sum satisfying
`blockSigmaA q v₁ v₂ a b (n + 1) = q ^ b n * blockSigmaADiv q v₁ v₂ a b n`. -/
def blockSigmaADiv (q v₁ v₂ : ℕ) (a b : ℕ → ℕ) (n : ℕ) : ℕ :=
  q ^ a n * blockSigmaA q v₁ v₂ a b n +
    2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (q ^ a n - 2 ^ (v₁ * a n))

private theorem odd_coprime_two_loc {n : ℕ} (hn : n % 2 = 1) : Nat.Coprime n 2 := by
  rw [Nat.Coprime]
  have hd2 : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right n 2
  have hle : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hpos : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by decide)
  have hne2 : Nat.gcd n 2 ≠ 2 := by
    intro h2
    have h2n : 2 ∣ n := by rw [← h2]; exact Nat.gcd_dvd_left n 2
    omega
  omega

private theorem odd_pow_loc {q : ℕ} (hqodd : q % 2 = 1) : ∀ n, q ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, Nat.mul_mod, odd_pow_loc hqodd n, hqodd]

private theorem two_pow_even_loc {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  rw [show e = (e - 1) + 1 by omega, pow_succ]; omega

private theorem coprime_sub_two_pow_q_pow_2 {q e2 eq : ℕ} (hqodd : q % 2 = 1)
    (he2 : 1 ≤ e2) :
    (q ^ eq < 2 ^ e2 → Nat.Coprime (2 ^ e2 - q ^ eq) 2) ∧
    (2 ^ e2 < q ^ eq → Nat.Coprime (q ^ eq - 2 ^ e2) 2) := by
  have h2e := two_pow_even_loc he2
  have hqo := odd_pow_loc hqodd eq
  exact ⟨fun hlt => odd_coprime_two_loc (by omega), fun hlt => odd_coprime_two_loc (by omega)⟩

private theorem two_pow_sub_int_cast_2 {v₁ v₂ : ℕ} (hv12 : v₁ < v₂) :
    ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) = ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) := by
  have h1 : 1 ≤ 2 ^ (v₂ - v₁) := Nat.one_le_pow _ 2 (by decide)
  have h2 : 2 ^ v₂ = 2 ^ v₁ * 2 ^ (v₂ - v₁) := by rw [← pow_add]; congr 1; omega
  push_cast [Nat.cast_sub h1]
  rw [show (2 : ℤ) ^ v₂ = (2 : ℤ) ^ v₁ * (2 : ℤ) ^ (v₂ - v₁) by exact_mod_cast h2]; ring

private theorem sumSeq_ge_len {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, 1 ≤ f j) → n ≤ sumSeq f n
  | 0, _ => by simp [sumSeq]
  | n + 1, h => by
    have ih := sumSeq_ge_len n (fun j hj => h j (by omega))
    have hn := h n (Nat.lt_succ_self n)
    simp only [sumSeq]; omega

private theorem prodSeq_mul_loc (f g : ℕ → ℕ) :
    ∀ n, prodSeq (fun j => f j * g j) n = prodSeq f n * prodSeq g n
  | 0 => by simp [prodSeq]
  | n + 1 => by simp only [prodSeq, prodSeq_mul_loc f g n]; ring

private theorem prodSeq_pow_base_loc (b : ℕ) (e : ℕ → ℕ) :
    ∀ n, prodSeq (fun j => b ^ e j) n = b ^ sumSeq e n
  | 0 => by simp [prodSeq, sumSeq]
  | n + 1 => by simp only [prodSeq, sumSeq, prodSeq_pow_base_loc b e n, pow_add]

private theorem prodSeq_const_loc (c₀ : ℕ) :
    ∀ n, prodSeq (fun _ => c₀) n = c₀ ^ n
  | 0 => by simp [prodSeq]
  | n + 1 => by simp only [prodSeq, prodSeq_const_loc c₀ n, pow_succ]

private theorem prodSeq_pos_loc {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, 0 < f j) → 0 < prodSeq f n
  | 0, _ => by simp [prodSeq]
  | n + 1, h => by
    simp only [prodSeq]
    exact Nat.mul_pos (prodSeq_pos_loc n (fun j hj => h j (by omega))) (h n (Nat.lt_succ_self n))

private theorem prodSeq_lt_of_lt_loc {f g : ℕ → ℕ} :
    ∀ n, 1 ≤ n → (∀ j < n, 0 < f j) → (∀ j < n, f j < g j) → prodSeq f n < prodSeq g n
  | 0, h1, _, _ => by omega
  | 1, _, _, hlt => by simp only [prodSeq, one_mul]; exact hlt 0 (by omega)
  | n + 2, _, hpos, hlt => by
    have ih := prodSeq_lt_of_lt_loc (n + 1) (by omega)
      (fun j hj => hpos j (by omega)) (fun j hj => hlt j (by omega))
    have hlast := hlt (n + 1) (Nat.lt_succ_self (n + 1))
    have hgn : 0 < prodSeq g (n + 1) :=
      prodSeq_pos_loc (n + 1) (fun j hj => lt_trans (hpos j (by omega)) (hlt j (by omega)))
    have hfn1 : 0 < f (n + 1) := hpos (n + 1) (Nat.lt_succ_self (n + 1))
    simp only [prodSeq]
    calc prodSeq f (n + 1) * f (n + 1)
        < prodSeq g (n + 1) * f (n + 1) := Nat.mul_lt_mul_of_pos_right ih hfn1
      _ < prodSeq g (n + 1) * g (n + 1) := Nat.mul_lt_mul_of_pos_left hlast hgn

private theorem prodSeq_le_of_le_loc {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j ≤ g j) → prodSeq f n ≤ prodSeq g n
  | 0, _ => by simp [prodSeq]
  | n + 1, hle => by
    simp only [prodSeq]
    exact Nat.mul_le_mul (prodSeq_le_of_le_loc n (fun j hj => hle j (by omega)))
      (hle n (Nat.lt_succ_self n))

private theorem prodSeq_congr_loc {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, f j = g j) → prodSeq f n = prodSeq g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prodSeq]
    rw [prodSeq_congr_loc n (fun j hj => h j (by omega)), h n (Nat.lt_succ_self n)]

private theorem prodSeq_cyclic_shift_loc {m : ℕ} (hm : 1 ≤ m) (g : ℕ → ℕ) :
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

private theorem single_block_propagator {q c v₁ v₂ a b x₀ y₀ x₁ : ℕ}
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (s : ℤ)
    (heq1 : (q : ℤ) ^ a * (((q - 2 ^ v₁ : ℕ) : ℤ) * (x₀ : ℤ) + s * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a) * (((q - 2 ^ v₁ : ℕ) : ℤ) * (y₀ : ℤ) + s * (c : ℤ)))
    (heq2 : (q : ℤ) ^ b * (((2 ^ v₂ - q : ℕ) : ℤ) * (y₀ : ℤ) - s * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b) * (((2 ^ v₂ - q : ℕ) : ℤ) * (x₁ : ℤ) - s * (c : ℤ))) :
    let d₁ : ℤ := ((q - 2 ^ v₁ : ℕ) : ℤ)
    let d₂ : ℤ := ((2 ^ v₂ - q : ℕ) : ℤ)
    d₁ * ((2 : ℤ) ^ (v₁ * a + v₂ * b) * (d₂ * (x₁ : ℤ) - s * (c : ℤ)) -
        (q : ℤ) ^ (a + b) * (d₂ * (x₀ : ℤ) - s * (c : ℤ))) =
      s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b *
        ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) := by
  intro d₁ d₂
  have hd_sum : d₁ + d₂ = (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
    dsimp only [d₁, d₂]
    rw [Nat.cast_sub (le_of_lt h2v1), Nat.cast_sub (le_of_lt h2v2)]
    push_cast; ring
  rw [← hd_sum, pow_add, pow_add]
  set L : ℤ := (d₂ * (q : ℤ) ^ b) * ((q : ℤ) ^ a * (d₁ * (x₀ : ℤ) + s * (c : ℤ)) -
      (2 : ℤ) ^ (v₁ * a) * (d₁ * (y₀ : ℤ) + s * (c : ℤ))) +
    (d₁ * (2 : ℤ) ^ (v₁ * a)) * ((q : ℤ) ^ b * (d₂ * (y₀ : ℤ) - s * (c : ℤ)) -
      (2 : ℤ) ^ (v₂ * b) * (d₂ * (x₁ : ℤ) - s * (c : ℤ)))
  have hL0 : L = 0 := by dsimp only [L]; rw [heq1, heq2]; ring
  have hdiff : d₁ * ((2 : ℤ) ^ (v₁ * a) * (2 : ℤ) ^ (v₂ * b) * (d₂ * (x₁ : ℤ) - s * (c : ℤ)) -
      (q : ℤ) ^ a * (q : ℤ) ^ b * (d₂ * (x₀ : ℤ) - s * (c : ℤ))) -
      s * (c : ℤ) * (d₁ + d₂) * (q : ℤ) ^ b * ((q : ℤ) ^ a - (2 : ℤ) ^ (v₁ * a)) = -L := by
    dsimp only [L]; ring
  linarith [hdiff, hL0]

private theorem m_block_propagator {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ}
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) (s : ℤ)
    (ha_pos : ∀ j < m, 1 ≤ a j)
    (heq1 : ∀ j < m, (q : ℤ) ^ a j * (((q - 2 ^ v₁ : ℕ) : ℤ) * (x j : ℤ) + s * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a j) * (((q - 2 ^ v₁ : ℕ) : ℤ) * (y j : ℤ) + s * (c : ℤ)))
    (heq2 : ∀ j < m, (q : ℤ) ^ b j * (((2 ^ v₂ - q : ℕ) : ℤ) * (y j : ℤ) - s * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b j) * (((2 ^ v₂ - q : ℕ) : ℤ) * (x ((j + 1) % m) : ℤ) - s * (c : ℤ))) :
    ∀ n ≤ m,
      let d₁ : ℤ := ((q - 2 ^ v₁ : ℕ) : ℤ)
      let d₂ : ℤ := ((2 ^ v₂ - q : ℕ) : ℤ)
      d₁ * ((2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (d₂ * (x (n % m) : ℤ) - s * (c : ℤ)) -
          (q : ℤ) ^ (sumSeq a n + sumSeq b n) * (d₂ * (x 0 : ℤ) - s * (c : ℤ))) =
        s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaA q v₁ v₂ a b n : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro _ d₁ d₂
    simp [sumSeq, blockSigmaA]
  | succ n ihn =>
    intro hnm d₁ d₂
    have hlt : n < m := by omega
    have hprev := ihn (by omega)
    rw [Nat.mod_eq_of_lt hlt] at hprev
    have hstep := single_block_propagator h2v1 h2v2 s (heq1 n hlt) (heq2 n hlt)
    have hqa : 2 ^ (v₁ * a n) < q ^ a n := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by have := ha_pos n hlt; omega)
    have hsig_cast : (blockSigmaA q v₁ v₂ a b (n + 1) : ℤ) =
        (q : ℤ) ^ (a n + b n) * (blockSigmaA q v₁ v₂ a b n : ℤ) +
          (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (q : ℤ) ^ b n *
            ((q : ℤ) ^ a n - (2 : ℤ) ^ (v₁ * a n)) := by
      simp only [blockSigmaA]
      push_cast [Nat.cast_sub (le_of_lt hqa)]
      ring
    have hpow2 : (2 : ℤ) ^ (v₁ * sumSeq a (n + 1) + v₂ * sumSeq b (n + 1)) =
        (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (2 : ℤ) ^ (v₁ * a n + v₂ * b n) := by
      simp only [sumSeq]
      rw [← pow_add]; congr 1; ring
    have hpowq : (q : ℤ) ^ (sumSeq a (n + 1) + sumSeq b (n + 1)) =
        (q : ℤ) ^ (sumSeq a n + sumSeq b n) * (q : ℤ) ^ (a n + b n) := by
      simp only [sumSeq]
      rw [← pow_add]; congr 1; ring
    rw [hsig_cast, hpow2, hpowq]
    calc d₁ * ((2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (2 : ℤ) ^ (v₁ * a n + v₂ * b n) *
              (d₂ * (x ((n + 1) % m) : ℤ) - s * (c : ℤ)) -
            (q : ℤ) ^ (sumSeq a n + sumSeq b n) * (q : ℤ) ^ (a n + b n) *
              (d₂ * (x 0 : ℤ) - s * (c : ℤ)))
        = (q : ℤ) ^ (a n + b n) * (d₁ * ((2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) *
              (d₂ * (x n : ℤ) - s * (c : ℤ)) -
            (q : ℤ) ^ (sumSeq a n + sumSeq b n) * (d₂ * (x 0 : ℤ) - s * (c : ℤ)))) +
          (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (d₁ * ((2 : ℤ) ^ (v₁ * a n + v₂ * b n) *
              (d₂ * (x ((n + 1) % m) : ℤ) - s * (c : ℤ)) -
            (q : ℤ) ^ (a n + b n) * (d₂ * (x n : ℤ) - s * (c : ℤ)))) := by ring
      _ = (q : ℤ) ^ (a n + b n) * (s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) *
              (blockSigmaA q v₁ v₂ a b n : ℤ)) +
          (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (s * (c : ℤ) *
              ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (q : ℤ) ^ b n *
              ((q : ℤ) ^ a n - (2 : ℤ) ^ (v₁ * a n))) := by rw [hprev, hstep]
      _ = s * (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) *
            ((q : ℤ) ^ (a n + b n) * (blockSigmaA q v₁ v₂ a b n : ℤ) +
              (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (q : ℤ) ^ b n *
                ((q : ℤ) ^ a n - (2 : ℤ) ^ (v₁ * a n))) := by ring

private theorem two_block_swap_system {q c v₁ v₂ : ℕ} {x y a b : ℕ → ℕ}
    (hsys : TwoShiftBlockSystemPlus q c v₁ v₂ 2 x y a b) :
    TwoShiftBlockSystemPlus q c v₁ v₂ 2
      (fun j => x ((j + 1) % 2)) (fun j => y ((j + 1) % 2))
      (fun j => a ((j + 1) % 2)) (fun j => b ((j + 1) % 2)) := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := hsys
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · intro j hj; exact h1 ((j + 1) % 2) (Nat.mod_lt _ (by decide))
  · intro j hj; exact h2 ((j + 1) % 2) (Nat.mod_lt _ (by decide))
  · intro j hj
    have hidx : (((j + 1) % 2 + 1) % 2) = (((j + 1) % 2 + 1) % 2) := rfl
    have hmod : (((j + 1) % 2 + 1) % 2) = ((j + 1) % 2 + 1) % 2 := rfl
    have h := h3 ((j + 1) % 2) (Nat.mod_lt _ (by decide))
    have hwrap : ((j + 1) % 2 + 1) % 2 = ((j + 1) % 2 + 1) % 2 := rfl
    exact h
  · intro j hj; exact h4 ((j + 1) % 2) (Nat.mod_lt _ (by decide))

private theorem valley_divisibility_plus {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hsys : TwoShiftBlockSystemPlus q c v₁ v₂ m x y a b)
    (j : ℕ) (hj : j < m) :
    2 ^ v₁ * q ^ b ((j + m - 1) % m) ∣ (((2 ^ v₂ - q : ℕ) : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs := by
  set d₂ := 2 ^ v₂ - q
  obtain ⟨hm, _, _, hdes, htv⟩ := hsys
  set prev := (j + m - 1) % m
  have hprev_lt : prev < m := Nat.mod_lt _ (by omega)
  have hsucc : (prev + 1) % m = j := by
    by_cases hj0 : j = 0
    · subst hj0
      have hp : prev = m - 1 := by
        dsimp only [prev]; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hp, show m - 1 + 1 = m by omega, Nat.mod_self]
    · have hp : prev = j - 1 := by
        dsimp only [prev]
        rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp, show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
  have hdes_p := hdes prev hprev_lt
  rw [hsucc] at hdes_p
  have habs := congrArg Int.natAbs hdes_p
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    show Int.natAbs (2 : ℤ) = 2 from rfl] at habs
  have hq_dvd : q ^ b prev ∣ ((d₂ : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs := by
    have hcop : Nat.Coprime (q ^ b prev) (2 ^ (v₂ * b prev)) :=
      ((odd_coprime_two_loc hqodd).pow_left (b prev)).pow_right (v₂ * b prev)
    exact hcop.dvd_of_dvd_mul_left ⟨((d₂ : ℤ) * (y prev : ℤ) - (c : ℤ)).natAbs, habs.symm⟩
  have h2_dvd : 2 ^ v₁ ∣ ((d₂ : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs := by
    have hne := (htv j hj).1
    have htv_eq := (htv j hj).2.2
    obtain ⟨hfac, _⟩ := twoVal_mul_stripTwos (Nat.pos_of_ne_zero hne)
    rw [htv_eq] at hfac
    exact ⟨stripTwos ((d₂ : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs, hfac.symm⟩
  have hcop2q : Nat.Coprime (2 ^ v₁) (q ^ b prev) :=
    ((odd_coprime_two_loc hqodd).symm.pow_left v₁).pow_right (b prev)
  exact hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd

/-! ## §1. Universal All-`m` Exact Closed Form, Telescoping `Σ_B - Σ_A = D`, & Exact All-`m`
`D = gcd(Σ_A, Σ_B)` Rigidity -/

/-- **Unconditional All-`m` Telescoping Master Identity & `gcd(Σ_A, Σ_B) ∣ |D|` (`∀ m, q, v₁, v₂`)**:
1. For EVERY `m : ℕ` (ZERO cycle hypothesis!):
   `(blockSigmaB q v₁ v₂ a b m : ℤ) - (blockSigmaA q v₁ v₂ a b m : ℤ) = (2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B)`,
2. Exact last-block `q ^ b n` factorization:
   `blockSigmaA q v₁ v₂ a b (n + 1) = q ^ b n * blockSigmaADiv q v₁ v₂ a b n`,
3. Whenever `1 ≤ m` and `∀ j < m, 1 ≤ a j ∧ 1 ≤ b j`:
   `0 < Σ_A`, `0 < Σ_B`, `0 < Nat.gcd Σ_A Σ_B`, AND **`Nat.gcd Σ_A Σ_B ∣ |2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)|`**! -/
theorem universal_m_block_telescoping_sigma_sub_and_gcd_dvd {q v₁ v₂ : ℕ} {a b : ℕ → ℕ}
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂) :
    (∀ m, (∀ j < m, 1 ≤ a j ∧ 1 ≤ b j) →
      (blockSigmaB q v₁ v₂ a b m : ℤ) - (blockSigmaA q v₁ v₂ a b m : ℤ) =
        (2 : ℤ) ^ (v₁ * sumSeq a m + v₂ * sumSeq b m) - (q : ℤ) ^ (sumSeq a m + sumSeq b m)) ∧
    (∀ n, blockSigmaA q v₁ v₂ a b (n + 1) = q ^ b n * blockSigmaADiv q v₁ v₂ a b n) ∧
    (∀ m, 1 ≤ m → (∀ j < m, 1 ≤ a j ∧ 1 ≤ b j) →
      let A := sumSeq a m
      let B := sumSeq b m
      let g := Nat.gcd (blockSigmaA q v₁ v₂ a b m) (blockSigmaB q v₁ v₂ a b m)
      0 < blockSigmaA q v₁ v₂ a b m ∧ 0 < blockSigmaB q v₁ v₂ a b m ∧ 0 < g ∧
      g ∣ Int.natAbs ((2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B))) := by
  have htele : ∀ m, (∀ j < m, 1 ≤ a j ∧ 1 ≤ b j) →
      (blockSigmaB q v₁ v₂ a b m : ℤ) - (blockSigmaA q v₁ v₂ a b m : ℤ) =
        (2 : ℤ) ^ (v₁ * sumSeq a m + v₂ * sumSeq b m) - (q : ℤ) ^ (sumSeq a m + sumSeq b m) := by
    intro m
    induction m with
    | zero => intro _; simp [blockSigmaA, blockSigmaB, sumSeq]
    | succ n ihn =>
      intro hab
      have ih := ihn (fun j hj => hab j (by omega))
      have han := (hab n (Nat.lt_succ_self n)).1
      have hbn := (hab n (Nat.lt_succ_self n)).2
      have hqa : 2 ^ (v₁ * a n) < q ^ a n := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
      have h2b : q ^ b n < 2 ^ (v₂ * b n) := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v2 (by omega)
      have hA_cast : (blockSigmaA q v₁ v₂ a b (n + 1) : ℤ) =
          (q : ℤ) ^ (a n + b n) * (blockSigmaA q v₁ v₂ a b n : ℤ) +
            (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (q : ℤ) ^ b n *
              ((q : ℤ) ^ a n - (2 : ℤ) ^ (v₁ * a n)) := by
        simp only [blockSigmaA]; push_cast [Nat.cast_sub (le_of_lt hqa)]; ring
      have hB_cast : (blockSigmaB q v₁ v₂ a b (n + 1) : ℤ) =
          (q : ℤ) ^ (a n + b n) * (blockSigmaB q v₁ v₂ a b n : ℤ) +
            (2 : ℤ) ^ (v₁ * (sumSeq a n + a n) + v₂ * sumSeq b n) *
              ((2 : ℤ) ^ (v₂ * b n) - (q : ℤ) ^ b n) := by
        simp only [blockSigmaB]; push_cast [Nat.cast_sub (le_of_lt h2b)]; ring
      rw [hB_cast, hA_cast]
      have h2mid : (2 : ℤ) ^ (v₁ * (sumSeq a n + a n) + v₂ * sumSeq b n) =
          (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (2 : ℤ) ^ (v₁ * a n) := by
        rw [← pow_add]; congr 1; ring
      have h2tot : (2 : ℤ) ^ (v₁ * sumSeq a (n + 1) + v₂ * sumSeq b (n + 1)) =
          (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (2 : ℤ) ^ (v₁ * a n) * (2 : ℤ) ^ (v₂ * b n) := by
        simp only [sumSeq]; rw [← pow_add, ← pow_add]; congr 1; ring
      have hqtot : (q : ℤ) ^ (sumSeq a (n + 1) + sumSeq b (n + 1)) =
          (q : ℤ) ^ (sumSeq a n + sumSeq b n) * (q : ℤ) ^ (a n + b n) := by
        simp only [sumSeq]; rw [← pow_add]; congr 1; ring
      have hqab : (q : ℤ) ^ (a n + b n) = (q : ℤ) ^ a n * (q : ℤ) ^ b n := pow_add _ _ _
      rw [h2mid, h2tot, hqtot]
      calc (q : ℤ) ^ (a n + b n) * (blockSigmaB q v₁ v₂ a b n : ℤ) +
              (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (2 : ℤ) ^ (v₁ * a n) *
                ((2 : ℤ) ^ (v₂ * b n) - (q : ℤ) ^ b n) -
            ((q : ℤ) ^ (a n + b n) * (blockSigmaA q v₁ v₂ a b n : ℤ) +
              (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (q : ℤ) ^ b n *
                ((q : ℤ) ^ a n - (2 : ℤ) ^ (v₁ * a n)))
          = (q : ℤ) ^ (a n + b n) * ((blockSigmaB q v₁ v₂ a b n : ℤ) -
                (blockSigmaA q v₁ v₂ a b n : ℤ)) +
              (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) *
                ((2 : ℤ) ^ (v₁ * a n) * (2 : ℤ) ^ (v₂ * b n) - (q : ℤ) ^ a n * (q : ℤ) ^ b n) := by ring
        _ = (q : ℤ) ^ (a n + b n) * ((2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) -
                (q : ℤ) ^ (sumSeq a n + sumSeq b n)) +
              (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) *
                ((2 : ℤ) ^ (v₁ * a n) * (2 : ℤ) ^ (v₂ * b n) - (q : ℤ) ^ (a n + b n)) := by
              rw [ih, ← hqab]
        _ = (2 : ℤ) ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * (2 : ℤ) ^ (v₁ * a n) * (2 : ℤ) ^ (v₂ * b n) -
              (q : ℤ) ^ (sumSeq a n + sumSeq b n) * (q : ℤ) ^ (a n + b n) := by ring
  have hfac : ∀ n, blockSigmaA q v₁ v₂ a b (n + 1) = q ^ b n * blockSigmaADiv q v₁ v₂ a b n := by
    intro n; simp only [blockSigmaA, blockSigmaADiv, pow_add]; ring
  refine ⟨htele, hfac, ?_⟩
  intro m hm hab A B g
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have han := (hab n (Nat.lt_succ_self n)).1
  have hbn := (hab n (Nat.lt_succ_self n)).2
  have hqa : 2 ^ (v₁ * a n) < q ^ a n := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
  have h2b : q ^ b n < 2 ^ (v₂ * b n) := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v2 (by omega)
  have hqpos : 0 < q := by have := Nat.one_le_pow v₁ 2 (by decide); omega
  have hA_pos : 0 < blockSigmaA q v₁ v₂ a b (n + 1) := by
    simp only [blockSigmaA]
    have ht : 0 < 2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * q ^ b n * (q ^ a n - 2 ^ (v₁ * a n)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hqpos)) (by omega)
    omega
  have hB_pos : 0 < blockSigmaB q v₁ v₂ a b (n + 1) := by
    simp only [blockSigmaB]
    have ht : 0 < 2 ^ (v₁ * (sumSeq a n + a n) + v₂ * sumSeq b n) * (2 ^ (v₂ * b n) - q ^ b n) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hA_pos
  have hdvdZ : (g : ℤ) ∣ ((2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B)) := by
    rw [← htele (n + 1) hab]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  exact ⟨hA_pos, hB_pos, hg_pos, Int.natCast_dvd.mp hdvdZ⟩

private theorem m_block_closed_form_plus {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂)
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂)
    (hsys : TwoShiftBlockSystemPlus q c v₁ v₂ m x y a b) (hx0_gt : c < (2 ^ v₂ - q) * x 0) :
    let d₁ := q - 2 ^ v₁
    let d₂ := 2 ^ v₂ - q
    let A := sumSeq a m
    let B := sumSeq b m
    let D := 2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)
    let g := Nat.gcd (blockSigmaA q v₁ v₂ a b m) (blockSigmaB q v₁ v₂ a b m)
    q ^ (A + B) < 2 ^ (v₁ * A + v₂ * B) ∧
    d₁ * D * (d₂ * x 0 - c) = c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m ∧
    d₂ * D * (d₁ * x 0 + c) = c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaB q v₁ v₂ a b m ∧
    (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1) ∧
    d₁ * D ≤ c * (2 ^ (v₂ - v₁) - 1) * blockSigmaADiv q v₁ v₂ a b (m - 1) := by
  intro d₁ d₂ A B D g
  have ⟨hm, h1, hasc, hdes, _⟩ := hsys
  have hab : ∀ j < m, 1 ≤ a j ∧ 1 ≤ b j := fun j hj => ⟨(h1 j hj).1, (h1 j hj).2.1⟩
  have heq1 : ∀ j < m, (q : ℤ) ^ a j * (((q - 2 ^ v₁ : ℕ) : ℤ) * (x j : ℤ) + (1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a j) * (((q - 2 ^ v₁ : ℕ) : ℤ) * (y j : ℤ) + (1 : ℤ) * (c : ℤ)) := by
    intro j hj; simp only [one_mul]; exact_mod_cast hasc j hj
  have heq2 : ∀ j < m, (q : ℤ) ^ b j * (((2 ^ v₂ - q : ℕ) : ℤ) * (y j : ℤ) - (1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b j) * (((2 ^ v₂ - q : ℕ) : ℤ) * (x ((j + 1) % m) : ℤ) - (1 : ℤ) * (c : ℤ)) := by
    intro j hj; simp only [one_mul]; exact hdes j hj
  have hprop := m_block_propagator h2v1 h2v2 1 (fun j hj => (hab j hj).1) heq1 heq2 m le_rfl
  rw [Nat.mod_self] at hprop
  simp only [one_mul] at hprop
  have hidA_Z : (d₁ : ℤ) * ((2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B)) *
      ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaA q v₁ v₂ a b m : ℤ) := by
    linarith [hprop]
  obtain ⟨hA_pos, _, hg_pos, hg_abs⟩ :=
    (universal_m_block_telescoping_sigma_sub_and_gcd_dvd h2v1 h2v2).2.2 m hm hab
  have htele := (universal_m_block_telescoping_sigma_sub_and_gcd_dvd h2v1 h2v2).1 m hab
  have h2v_lt : 2 ^ v₁ < 2 ^ v₂ := lt_trans h2v1 h2v2
  have hD_pos_Z : (0 : ℤ) < (2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B) := by
    have hR : (0 : ℤ) < (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaA q v₁ v₂ a b m : ℤ) := by
      have h1z : (0 : ℤ) < (c : ℤ) := by exact_mod_cast (by omega : 0 < c)
      have h2z : (0 : ℤ) < (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
        have : ((2 ^ v₁ : ℕ) : ℤ) < ((2 ^ v₂ : ℕ) : ℤ) := by exact_mod_cast h2v_lt
        push_cast at this; linarith
      have h3z : (0 : ℤ) < (blockSigmaA q v₁ v₂ a b m : ℤ) := by exact_mod_cast hA_pos
      positivity
    have hd1z : (0 : ℤ) < (d₁ : ℤ) := by exact_mod_cast (by omega : 0 < d₁)
    have hx0z : (0 : ℤ) < (d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ) := by
      have : (c : ℤ) < ((d₂ * x 0 : ℕ) : ℤ) := by exact_mod_cast hx0_gt
      push_cast at this; linarith
    by_contra hle
    push Not at hle
    have hL : (d₁ : ℤ) * ((2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B)) *
        ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)) ≤ 0 := by
      have h12 : (d₁ : ℤ) * ((2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd1z) hle
      exact mul_nonpos_of_nonpos_of_nonneg h12 (le_of_lt hx0z)
    linarith
  have hlt_D : q ^ (A + B) < 2 ^ (v₁ * A + v₂ * B) := by
    have : ((q ^ (A + B) : ℕ) : ℤ) < ((2 ^ (v₁ * A + v₂ * B) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have hD_cast : (2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B) = (D : ℤ) := by
    dsimp only [D]; rw [Nat.cast_sub (le_of_lt hlt_D)]; push_cast; rfl
  have hidA_N : d₁ * D * (d₂ * x 0 - c) = c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m := by
    have hx0_d2 : c < d₂ * x 0 := hx0_gt
    have hz : ((d₁ * D * (d₂ * x 0 - c) : ℕ) : ℤ) =
        ((c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_sub (le_of_lt hx0_d2), Nat.cast_sub (le_of_lt h2v_lt),
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← hD_cast]; exact hidA_Z
    exact_mod_cast hz
  have hidB_Z : (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaB q v₁ v₂ a b m : ℤ) := by
    have hd_sum : (d₁ : ℤ) + (d₂ : ℤ) = (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
      dsimp only [d₁, d₂]; rw [Nat.cast_sub (le_of_lt h2v1), Nat.cast_sub (le_of_lt h2v2)]
      push_cast; ring
    rw [hD_cast] at hidA_Z htele
    calc (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) + (c : ℤ))
        = (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) - (c : ℤ)) +
            (c : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ)) * (D : ℤ) := by ring
      _ = (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaA q v₁ v₂ a b m : ℤ) +
            (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) *
              ((blockSigmaB q v₁ v₂ a b m : ℤ) - (blockSigmaA q v₁ v₂ a b m : ℤ)) := by
            rw [hidA_Z, hd_sum, ← htele]
      _ = (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaB q v₁ v₂ a b m : ℤ) := by ring
  have hidB_N : d₂ * D * (d₁ * x 0 + c) = c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaB q v₁ v₂ a b m := by
    have hz : ((d₂ * D * (d₁ * x 0 + c) : ℕ) : ℤ) =
        ((c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaB q v₁ v₂ a b m : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt h2v_lt),
        Nat.cast_pow, Nat.cast_ofNat]
      exact hidB_Z
    exact_mod_cast hz
  have h2v_fac : 2 ^ v₂ - 2 ^ v₁ = 2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) := by
    have h1z := two_pow_sub_int_cast_2 hv12
    have h2z : ((2 ^ v₂ - 2 ^ v₁ : ℕ) : ℤ) = (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
      rw [Nat.cast_sub (le_of_lt h2v_lt)]; push_cast; rfl
    exact_mod_cast h2z.trans h1z
  have hA_ge : 1 ≤ A := by have := sumSeq_ge_len m (fun j hj => (hab j hj).1); omega
  have hB_ge : 1 ≤ B := by have := sumSeq_ge_len m (fun j hj => (hab j hj).2); omega
  have hcop2D : Nat.Coprime D 2 :=
    (coprime_sub_two_pow_q_pow_2 hqodd (show 1 ≤ v₁ * A + v₂ * B by nlinarith)).1 hlt_D
  have hD_dvd_A : D ∣ c * (2 ^ (v₂ - v₁) - 1) * blockSigmaA q v₁ v₂ a b m := by
    have heq : D * (d₁ * (d₂ * x 0 - c)) =
        2 ^ v₁ * (c * (2 ^ (v₂ - v₁) - 1) * blockSigmaA q v₁ v₂ a b m) := by
      rw [h2v_fac] at hidA_N; linarith
    exact (hcop2D.pow_right v₁).dvd_of_dvd_mul_left ⟨d₁ * (d₂ * x 0 - c), heq.symm⟩
  have hD_dvd_B : D ∣ c * (2 ^ (v₂ - v₁) - 1) * blockSigmaB q v₁ v₂ a b m := by
    have heq : D * (d₂ * (d₁ * x 0 + c)) =
        2 ^ v₁ * (c * (2 ^ (v₂ - v₁) - 1) * blockSigmaB q v₁ v₂ a b m) := by
      rw [h2v_fac] at hidB_N; linarith
    exact (hcop2D.pow_right v₁).dvd_of_dvd_mul_left ⟨d₂ * (d₁ * x 0 + c), heq.symm⟩
  have hD_dvd_g : D ∣ c * (2 ^ (v₂ - v₁) - 1) * g := by
    rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd hD_dvd_A hD_dvd_B
  have hg_dvd_D : g ∣ D := by
    rw [hD_cast, Int.natAbs_natCast] at hg_abs; exact hg_abs
  have hq_dvd : (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1) := by
    have hmul : g * (D / g) ∣ g * (c * (2 ^ (v₂ - v₁) - 1)) := by
      rw [Nat.mul_div_cancel' hg_dvd_D, Nat.mul_comm]; exact hD_dvd_g
    exact Nat.dvd_of_mul_dvd_mul_left hg_pos hmul
  have hdiv_le : d₁ * D ≤ c * (2 ^ (v₂ - v₁) - 1) * blockSigmaADiv q v₁ v₂ a b (m - 1) := by
    have hdvd0 := valley_divisibility_plus hqodd hsys 0 (by omega)
    have hidx : (0 + m - 1) % m = m - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hidx] at hdvd0
    have habs0 : (((2 ^ v₂ - q : ℕ) : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs = d₂ * x 0 - c := by
      have hx0_d2 : c < d₂ * x 0 := hx0_gt
      have hcast : ((d₂ * x 0 - c : ℕ) : ℤ) = ((2 ^ v₂ - q : ℕ) : ℤ) * (x 0 : ℤ) - (c : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hx0_d2)]; push_cast; rfl
      rw [← hcast, Int.natAbs_natCast]
    rw [habs0] at hdvd0
    have hle_x0 : 2 ^ v₁ * q ^ b (m - 1) ≤ d₂ * x 0 - c :=
      Nat.le_of_dvd (by omega) hdvd0
    have hsig_fac : blockSigmaA q v₁ v₂ a b m = q ^ b (m - 1) * blockSigmaADiv q v₁ v₂ a b (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      exact (universal_m_block_telescoping_sigma_sub_and_gcd_dvd h2v1 h2v2).2.1 (m - 1)
    have hstep1 : d₁ * D * (2 ^ v₁ * q ^ b (m - 1)) ≤
        c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m := by
      rw [← hidA_N]; exact Nat.mul_le_mul_left _ hle_x0
    rw [h2v_fac, hsig_fac] at hstep1
    have hqpos : 0 < q := by have := Nat.one_le_pow v₁ 2 (by decide); omega
    have hmul_pos : 0 < 2 ^ v₁ * q ^ b (m - 1) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hqpos)
    have hre : (2 ^ v₁ * q ^ b (m - 1)) * (d₁ * D) ≤
        (2 ^ v₁ * q ^ b (m - 1)) * (c * (2 ^ (v₂ - v₁) - 1) * blockSigmaADiv q v₁ v₂ a b (m - 1)) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hre hmul_pos
  exact ⟨hlt_D, hidA_N, hidB_N, hq_dvd, hdiv_le⟩

private theorem m_block_closed_form_minus {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂)
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂)
    (hsys : TwoShiftBlockSystemMinus q c v₁ v₂ m x y a b) :
    let d₁ := q - 2 ^ v₁
    let d₂ := 2 ^ v₂ - q
    let A := sumSeq a m
    let B := sumSeq b m
    let D := q ^ (A + B) - 2 ^ (v₁ * A + v₂ * B)
    let g := Nat.gcd (blockSigmaA q v₁ v₂ a b m) (blockSigmaB q v₁ v₂ a b m)
    2 ^ (v₁ * A + v₂ * B) < q ^ (A + B) ∧
    d₁ * D * (d₂ * x 0 + c) = c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m ∧
    (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaB q v₁ v₂ a b m : ℤ) ∧
    (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1) := by
  intro d₁ d₂ A B D g
  have ⟨hm, h1, hasc, hdes, _⟩ := hsys
  have hab : ∀ j < m, 1 ≤ a j ∧ 1 ≤ b j := fun j hj => ⟨(h1 j hj).1, (h1 j hj).2.1⟩
  have heq1 : ∀ j < m, (q : ℤ) ^ a j * (((q - 2 ^ v₁ : ℕ) : ℤ) * (x j : ℤ) + (-1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₁ * a j) * (((q - 2 ^ v₁ : ℕ) : ℤ) * (y j : ℤ) + (-1 : ℤ) * (c : ℤ)) := by
    intro j hj
    have h := hasc j hj
    have hsim : ∀ z : ℤ, ((q - 2 ^ v₁ : ℕ) : ℤ) * z + (-1 : ℤ) * (c : ℤ) =
        ((q - 2 ^ v₁ : ℕ) : ℤ) * z - (c : ℤ) := fun z => by ring
    simpa only [hsim] using h
  have heq2 : ∀ j < m, (q : ℤ) ^ b j * (((2 ^ v₂ - q : ℕ) : ℤ) * (y j : ℤ) - (-1 : ℤ) * (c : ℤ)) =
      (2 : ℤ) ^ (v₂ * b j) * (((2 ^ v₂ - q : ℕ) : ℤ) * (x ((j + 1) % m) : ℤ) - (-1 : ℤ) * (c : ℤ)) := by
    intro j hj
    have h : (q : ℤ) ^ b j * (((2 ^ v₂ - q : ℕ) : ℤ) * (y j : ℤ) + (c : ℤ)) =
        (2 : ℤ) ^ (v₂ * b j) * (((2 ^ v₂ - q : ℕ) : ℤ) * (x ((j + 1) % m) : ℤ) + (c : ℤ)) := by
      exact_mod_cast hdes j hj
    have hsim : ∀ z : ℤ, ((2 ^ v₂ - q : ℕ) : ℤ) * z - (-1 : ℤ) * (c : ℤ) =
        ((2 ^ v₂ - q : ℕ) : ℤ) * z + (c : ℤ) := fun z => by ring
    simpa only [hsim] using h
  have hprop := m_block_propagator h2v1 h2v2 (-1) (fun j hj => (hab j hj).1) heq1 heq2 m le_rfl
  rw [Nat.mod_self] at hprop
  have hidA_Z : (d₁ : ℤ) * ((q : ℤ) ^ (A + B) - (2 : ℤ) ^ (v₁ * A + v₂ * B)) *
      ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaA q v₁ v₂ a b m : ℤ) := by
    linarith [hprop]
  obtain ⟨hA_pos, _, hg_pos, hg_abs⟩ :=
    (universal_m_block_telescoping_sigma_sub_and_gcd_dvd h2v1 h2v2).2.2 m hm hab
  have htele := (universal_m_block_telescoping_sigma_sub_and_gcd_dvd h2v1 h2v2).1 m hab
  have h2v_lt : 2 ^ v₁ < 2 ^ v₂ := lt_trans h2v1 h2v2
  have hD_pos_Z : (0 : ℤ) < (q : ℤ) ^ (A + B) - (2 : ℤ) ^ (v₁ * A + v₂ * B) := by
    have hR : (0 : ℤ) < (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaA q v₁ v₂ a b m : ℤ) := by
      have h1z : (0 : ℤ) < (c : ℤ) := by exact_mod_cast (by omega : 0 < c)
      have h2z : (0 : ℤ) < (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
        have : ((2 ^ v₁ : ℕ) : ℤ) < ((2 ^ v₂ : ℕ) : ℤ) := by exact_mod_cast h2v_lt
        push_cast at this; linarith
      have h3z : (0 : ℤ) < (blockSigmaA q v₁ v₂ a b m : ℤ) := by exact_mod_cast hA_pos
      positivity
    have hd1z : (0 : ℤ) < (d₁ : ℤ) := by exact_mod_cast (by omega : 0 < d₁)
    have hx0z : (0 : ℤ) < (d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ) := by
      have hcz : (0 : ℤ) < (c : ℤ) := by exact_mod_cast (by omega : 0 < c)
      have hnn : (0 : ℤ) ≤ (d₂ : ℤ) * (x 0 : ℤ) := by positivity
      linarith
    by_contra hle
    push Not at hle
    have hL : (d₁ : ℤ) * ((q : ℤ) ^ (A + B) - (2 : ℤ) ^ (v₁ * A + v₂ * B)) *
        ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ)) ≤ 0 := by
      have h12 : (d₁ : ℤ) * ((q : ℤ) ^ (A + B) - (2 : ℤ) ^ (v₁ * A + v₂ * B)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd1z) hle
      exact mul_nonpos_of_nonpos_of_nonneg h12 (le_of_lt hx0z)
    linarith
  have hlt_D : 2 ^ (v₁ * A + v₂ * B) < q ^ (A + B) := by
    have : ((2 ^ (v₁ * A + v₂ * B) : ℕ) : ℤ) < ((q ^ (A + B) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have hD_cast : (q : ℤ) ^ (A + B) - (2 : ℤ) ^ (v₁ * A + v₂ * B) = (D : ℤ) := by
    dsimp only [D]; rw [Nat.cast_sub (le_of_lt hlt_D)]; push_cast; rfl
  have hidA_N : d₁ * D * (d₂ * x 0 + c) = c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m := by
    have hz : ((d₁ * D * (d₂ * x 0 + c) : ℕ) : ℤ) =
        ((c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (le_of_lt h2v_lt),
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← hD_cast]; exact hidA_Z
    exact_mod_cast hz
  have hidB_Z : (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
      (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaB q v₁ v₂ a b m : ℤ) := by
    have hd_sum : (d₁ : ℤ) + (d₂ : ℤ) = (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
      dsimp only [d₁, d₂]; rw [Nat.cast_sub (le_of_lt h2v1), Nat.cast_sub (le_of_lt h2v2)]
      push_cast; ring
    have htele' : (blockSigmaA q v₁ v₂ a b m : ℤ) - (blockSigmaB q v₁ v₂ a b m : ℤ) = (D : ℤ) := by
      linarith [htele, hD_cast]
    rw [hD_cast] at hidA_Z
    calc (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ))
        = (d₁ : ℤ) * (D : ℤ) * ((d₂ : ℤ) * (x 0 : ℤ) + (c : ℤ)) -
            (c : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ)) * (D : ℤ) := by ring
      _ = (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaA q v₁ v₂ a b m : ℤ) -
            (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) *
              ((blockSigmaA q v₁ v₂ a b m : ℤ) - (blockSigmaB q v₁ v₂ a b m : ℤ)) := by
            rw [hidA_Z, hd_sum, ← htele']
      _ = (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaB q v₁ v₂ a b m : ℤ) := by ring
  have h2v_fac : 2 ^ v₂ - 2 ^ v₁ = 2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) := by
    have h1z := two_pow_sub_int_cast_2 hv12
    have h2z : ((2 ^ v₂ - 2 ^ v₁ : ℕ) : ℤ) = (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
      rw [Nat.cast_sub (le_of_lt h2v_lt)]; push_cast; rfl
    exact_mod_cast h2z.trans h1z
  have hA_ge : 1 ≤ A := by have := sumSeq_ge_len m (fun j hj => (hab j hj).1); omega
  have hB_ge : 1 ≤ B := by have := sumSeq_ge_len m (fun j hj => (hab j hj).2); omega
  have hcop2D : Nat.Coprime D 2 :=
    (coprime_sub_two_pow_q_pow_2 hqodd (show 1 ≤ v₁ * A + v₂ * B by nlinarith)).2 hlt_D
  have hD_dvd_A : D ∣ c * (2 ^ (v₂ - v₁) - 1) * blockSigmaA q v₁ v₂ a b m := by
    have heq : D * (d₁ * (d₂ * x 0 + c)) =
        2 ^ v₁ * (c * (2 ^ (v₂ - v₁) - 1) * blockSigmaA q v₁ v₂ a b m) := by
      rw [h2v_fac] at hidA_N; linarith
    exact (hcop2D.pow_right v₁).dvd_of_dvd_mul_left ⟨d₁ * (d₂ * x 0 + c), heq.symm⟩
  have hD_dvd_B : D ∣ c * (2 ^ (v₂ - v₁) - 1) * blockSigmaB q v₁ v₂ a b m := by
    have habs := congrArg Int.natAbs hidB_Z
    rw [two_pow_sub_int_cast_2 hv12] at habs
    have hL : ((d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ))).natAbs =
        D * (d₂ * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]; ring
    have hR : ((c : ℤ) * ((2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) : ℕ) : ℤ) *
        (blockSigmaB q v₁ v₂ a b m : ℤ)).natAbs =
        2 ^ v₁ * (c * (2 ^ (v₂ - v₁) - 1) * blockSigmaB q v₁ v₂ a b m) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        Int.natAbs_natCast]; ring
    rw [hL, hR] at habs
    exact (hcop2D.pow_right v₁).dvd_of_dvd_mul_left
      ⟨d₂ * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)).natAbs, habs.symm⟩
  have hD_dvd_g : D ∣ c * (2 ^ (v₂ - v₁) - 1) * g := by
    rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd hD_dvd_A hD_dvd_B
  have hg_dvd_D : g ∣ D := by
    have hneg : (2 : ℤ) ^ (v₁ * A + v₂ * B) - (q : ℤ) ^ (A + B) = -(D : ℤ) := by linarith [hD_cast]
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast] at hg_abs; exact hg_abs
  have hq_dvd : (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1) := by
    have hmul : g * (D / g) ∣ g * (c * (2 ^ (v₂ - v₁) - 1)) := by
      rw [Nat.mul_div_cancel' hg_dvd_D, Nat.mul_comm]; exact hD_dvd_g
    exact Nat.dvd_of_mul_dvd_mul_left hg_pos hmul
  exact ⟨hlt_D, hidA_N, hidB_Z, hq_dvd⟩

/-- **Universal All-`m` Exact Closed Form, Quotient Divisibility, & Exact Adjacent-Shift
`D = gcd(Σ_A, Σ_B)` Rigidity (`∀ m ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, `∀ 2 ^ v₁ < q < 2 ^ v₂`)**:
1. On EVERY `m`-block `q x + c` system (`TwoShiftBlockSystemPlus`, `c < d₂ * x 0`):
   - `q ^ (A + B) < 2 ^ (v₁ * A + v₂ * B)`,
   - `d₁ * D * (d₂ * x 0 - c) = c * (2 ^ v₂ - 2 ^ v₁) * Σ_A`,
   - `d₂ * D * (d₁ * x 0 + c) = c * (2 ^ v₂ - 2 ^ v₁) * Σ_B`,
   - `(D / Nat.gcd Σ_A Σ_B) ∣ c * (2 ^ (v₂ - v₁) - 1)`,
   - **`d₁ * D ≤ c * (2 ^ (v₂ - v₁) - 1) * blockSigmaADiv q v₁ v₂ a b (m - 1)`**!
2. On EVERY `m`-block `q x - c` system (`TwoShiftBlockSystemMinus`):
   - `2 ^ (v₁ * A + v₂ * B) < q ^ (A + B)`,
   - `d₁ * D * (d₂ * x 0 + c) = c * (2 ^ v₂ - 2 ^ v₁) * Σ_A`,
   - `d₂ * D * (d₁ * x 0 - c) = c * (2 ^ v₂ - 2 ^ v₁) * Σ_B`,
   - `(D / Nat.gcd Σ_A Σ_B) ∣ c * (2 ^ (v₂ - v₁) - 1)`.
3. **Exact All-`m` Adjacent-Shift `D = gcd(Σ_A, Σ_B)` Rigidity (`c = 1, v₂ = v₀ + 1`)**:
   - On `q x + 1`: **`2 ^ (v₀ * A + (v₀ + 1) * B) - q ^ (A + B) = Nat.gcd Σ_A Σ_B`**,
   - On `q x - 1`: **`q ^ (A + B) - 2 ^ (v₀ * A + (v₀ + 1) * B) = Nat.gcd Σ_A Σ_B`**! -/
theorem universal_m_block_closed_form_and_exact_D_eq_gcd :
    (∀ {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ →
      TwoShiftBlockSystemPlus q c v₁ v₂ m x y a b → c < (2 ^ v₂ - q) * x 0 →
      let d₁ := q - 2 ^ v₁
      let d₂ := 2 ^ v₂ - q
      let A := sumSeq a m
      let B := sumSeq b m
      let D := 2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)
      let g := Nat.gcd (blockSigmaA q v₁ v₂ a b m) (blockSigmaB q v₁ v₂ a b m)
      q ^ (A + B) < 2 ^ (v₁ * A + v₂ * B) ∧
      d₁ * D * (d₂ * x 0 - c) = c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m ∧
      d₂ * D * (d₁ * x 0 + c) = c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaB q v₁ v₂ a b m ∧
      (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1) ∧
      d₁ * D ≤ c * (2 ^ (v₂ - v₁) - 1) * blockSigmaADiv q v₁ v₂ a b (m - 1)) ∧
    (∀ {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ →
      TwoShiftBlockSystemMinus q c v₁ v₂ m x y a b →
      let d₁ := q - 2 ^ v₁
      let d₂ := 2 ^ v₂ - q
      let A := sumSeq a m
      let B := sumSeq b m
      let D := q ^ (A + B) - 2 ^ (v₁ * A + v₂ * B)
      let g := Nat.gcd (blockSigmaA q v₁ v₂ a b m) (blockSigmaB q v₁ v₂ a b m)
      2 ^ (v₁ * A + v₂ * B) < q ^ (A + B) ∧
      d₁ * D * (d₂ * x 0 + c) = c * (2 ^ v₂ - 2 ^ v₁) * blockSigmaA q v₁ v₂ a b m ∧
      (d₂ : ℤ) * (D : ℤ) * ((d₁ : ℤ) * (x 0 : ℤ) - (c : ℤ)) =
        (c : ℤ) * ((2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁) * (blockSigmaB q v₁ v₂ a b m : ℤ) ∧
      (D / g) ∣ c * (2 ^ (v₂ - v₁) - 1)) ∧
    (∀ {q v₀ m : ℕ} {x y a b : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ v₀ → 2 ^ v₀ < q → q < 2 ^ (v₀ + 1) →
      TwoShiftBlockSystemPlus q 1 v₀ (v₀ + 1) m x y a b → 1 < (2 ^ (v₀ + 1) - q) * x 0 →
      2 ^ (v₀ * sumSeq a m + (v₀ + 1) * sumSeq b m) - q ^ (sumSeq a m + sumSeq b m) =
        Nat.gcd (blockSigmaA q v₀ (v₀ + 1) a b m) (blockSigmaB q v₀ (v₀ + 1) a b m)) ∧
    (∀ {q v₀ m : ℕ} {x y a b : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ v₀ → 2 ^ v₀ < q → q < 2 ^ (v₀ + 1) →
      TwoShiftBlockSystemMinus q 1 v₀ (v₀ + 1) m x y a b →
      q ^ (sumSeq a m + sumSeq b m) - 2 ^ (v₀ * sumSeq a m + (v₀ + 1) * sumSeq b m) =
        Nat.gcd (blockSigmaA q v₀ (v₀ + 1) a b m) (blockSigmaB q v₀ (v₀ + 1) a b m)) := by
  refine ⟨fun hq hc hv1 hv12 h21 h22 hs hx => m_block_closed_form_plus hq hc hv1 hv12 h21 h22 hs hx,
    fun hq hc hv1 hv12 h21 h22 hs => m_block_closed_form_minus hq hc hv1 hv12 h21 h22 hs, ?_, ?_⟩
  · intro q v₀ m x y a b hqodd hv0 h2v1 h2v2 hsys hx0
    obtain ⟨hlt, _, _, hq_dvd, _⟩ :=
      m_block_closed_form_plus hqodd le_rfl hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 hsys hx0
    have hK : 1 * (2 ^ ((v₀ + 1) - v₀) - 1) = 1 := by
      rw [show (v₀ + 1) - v₀ = 1 by omega]; decide
    rw [hK] at hq_dvd
    have hq1 := Nat.eq_one_of_dvd_one hq_dvd
    have hab : ∀ j < m, 1 ≤ a j ∧ 1 ≤ b j := fun j hj => ⟨(hsys.2.1 j hj).1, (hsys.2.1 j hj).2.1⟩
    have hg_abs := ((universal_m_block_telescoping_sigma_sub_and_gcd_dvd h2v1 h2v2).2.2 m hsys.1 hab).2.2.2
    have hD_cast : (2 : ℤ) ^ (v₀ * sumSeq a m + (v₀ + 1) * sumSeq b m) -
        (q : ℤ) ^ (sumSeq a m + sumSeq b m) =
        ((2 ^ (v₀ * sumSeq a m + (v₀ + 1) * sumSeq b m) - q ^ (sumSeq a m + sumSeq b m) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; rfl
    rw [hD_cast, Int.natAbs_natCast] at hg_abs
    have := Nat.mul_div_cancel' hg_abs
    rw [hq1, mul_one] at this; exact this.symm
  · intro q v₀ m x y a b hqodd hv0 h2v1 h2v2 hsys
    obtain ⟨hlt, _, _, hq_dvd⟩ :=
      m_block_closed_form_minus hqodd le_rfl hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 hsys
    have hK : 1 * (2 ^ ((v₀ + 1) - v₀) - 1) = 1 := by
      rw [show (v₀ + 1) - v₀ = 1 by omega]; decide
    rw [hK] at hq_dvd
    have hq1 := Nat.eq_one_of_dvd_one hq_dvd
    have hab : ∀ j < m, 1 ≤ a j ∧ 1 ≤ b j := fun j hj => ⟨(hsys.2.1 j hj).1, (hsys.2.1 j hj).2.1⟩
    have hg_abs := ((universal_m_block_telescoping_sigma_sub_and_gcd_dvd h2v1 h2v2).2.2 m hsys.1 hab).2.2.2
    have hD_cast : (2 : ℤ) ^ (v₀ * sumSeq a m + (v₀ + 1) * sumSeq b m) -
        (q : ℤ) ^ (sumSeq a m + sumSeq b m) =
        -((q ^ (sumSeq a m + sumSeq b m) - 2 ^ (v₀ * sumSeq a m + (v₀ + 1) * sumSeq b m) : ℕ) : ℤ) := by
      rw [Nat.succ_eq_add_one] at hlt
      rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
    rw [hD_cast, Int.natAbs_neg, Int.natAbs_natCast] at hg_abs
    have := Nat.mul_div_cancel' hg_abs
    rw [hq1, mul_one] at this; exact this.symm

/-! ## §2. Universal Pure-`ℕ` All-`m` Product Upper Envelope & Upper Half-Plane Kill `B ≤ B₀ + m - 1` -/

/-- **Universal Pure-`ℕ` All-`m` Product Upper Envelope & Upper Half-Plane Kill (`∀ m ≥ 1`,
`∀ q ≥ 3` Odd, `∀ c ≥ 1`, `∀ 2 ^ v₁ < q < 2 ^ v₂`, ZERO `ℝ`, ZERO Baker)**:
1. On EVERY nontrivial `m`-block `{v₁, v₂}`-cycle of `q x + c` (`∀ j < m, c < d₂ * x j`):
   **`2 ^ (v₁ * A + v₂ * B) * d₁ ^ m * q ^ B < q ^ (A + B) * ∏_{j < m} (d₁ * q ^ b j + c * (2 ^ (v₂ - v₁) - 1))`**!
2. **Universal All-`m`, All-Odd-`q` Upper Half-Plane Kill (`c = 1`)**:
   Since `2 ^ (v₂ - v₁) - 1 ≤ d₁ * d₂` ALWAYS (`∀ v₁ ≥ 1, 2 ^ v₁ < q < 2 ^ v₂`), unconditionally:
   **`2 ^ (v₁ * A + v₂ * (B - m)) < q ^ (A + B - m)`** (`B ≤ B₀(q, v₁, v₂, A) + m - 1`!)!
3. **Sharp `3x + 1` All-`m` High-Descent (`∀ j < m, 2 ≤ b j`) Compression**:
   **`9 ^ m * 2 ^ (A + 2 * B) < 10 ^ m * 3 ^ (A + B)`**! -/
theorem universal_all_m_product_upper_bound_and_upper_half_plane_kill :
    (∀ {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ →
      TwoShiftBlockSystemPlus q c v₁ v₂ m x y a b →
      (∀ j < m, c < (2 ^ v₂ - q) * x j) →
      let d₁ := q - 2 ^ v₁
      let A := sumSeq a m
      let B := sumSeq b m
      2 ^ (v₁ * A + v₂ * B) * d₁ ^ m * q ^ B <
        q ^ (A + B) * prodSeq (fun j => d₁ * q ^ b j + c * (2 ^ (v₂ - v₁) - 1)) m) ∧
    (∀ {q v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ →
      TwoShiftBlockSystemPlus q 1 v₁ v₂ m x y a b →
      (∀ j < m, 1 < (2 ^ v₂ - q) * x j) →
      let A := sumSeq a m
      let B := sumSeq b m
      m ≤ B ∧ 2 ^ (v₁ * A + v₂ * (B - m)) < q ^ (A + B - m)) ∧
    (∀ {m : ℕ} {x y a b : ℕ → ℕ},
      TwoShiftBlockSystemPlus 3 1 1 2 m x y a b →
      (∀ j < m, 1 < x j) → (∀ j < m, 2 ≤ b j) →
      9 ^ m * 2 ^ (sumSeq a m + 2 * sumSeq b m) < 10 ^ m * 3 ^ (sumSeq a m + sumSeq b m)) := by
  have hprod : ∀ {q c v₁ v₂ m : ℕ} {x y a b : ℕ → ℕ},
      q % 2 = 1 → 1 ≤ c → 1 ≤ v₁ → v₁ < v₂ → 2 ^ v₁ < q → q < 2 ^ v₂ →
      TwoShiftBlockSystemPlus q c v₁ v₂ m x y a b →
      (∀ j < m, c < (2 ^ v₂ - q) * x j) →
      let d₁ := q - 2 ^ v₁
      let A := sumSeq a m
      let B := sumSeq b m
      2 ^ (v₁ * A + v₂ * B) * d₁ ^ m * q ^ B <
        q ^ (A + B) * prodSeq (fun j => d₁ * q ^ b j + c * (2 ^ (v₂ - v₁) - 1)) m := by
    intro q c v₁ v₂ m x y a b hqodd hc hv1 hv12 h2v1 h2v2 hsys hx_gt d₁ A B
    let d₂ := 2 ^ v₂ - q
    have ⟨hm, h1, hasc, hdes, _⟩ := hsys
    have hqpos : 0 < q := by have := Nat.one_le_pow v₁ 2 (by decide); omega
    have hy_gt : ∀ j < m, c < d₂ * y j := by
      intro j hj
      have hdes_j := hdes j hj
      have hxj : (0 : ℤ) < (d₂ : ℤ) * (x ((j + 1) % m) : ℤ) - (c : ℤ) := by
        have hlt := hx_gt ((j + 1) % m) (Nat.mod_lt _ (by omega))
        have : (c : ℤ) < ((d₂ * x ((j + 1) % m) : ℕ) : ℤ) := by exact_mod_cast hlt
        push_cast at this; linarith
      have hR : (0 : ℤ) < (2 : ℤ) ^ (v₂ * b j) * ((d₂ : ℤ) * (x ((j + 1) % m) : ℤ) - (c : ℤ)) :=
        mul_pos (by positivity) hxj
      rw [← hdes_j] at hR
      have hqbj : (0 : ℤ) < (q : ℤ) ^ b j := by
        have : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqpos
        positivity
      have hyj : (0 : ℤ) < (d₂ : ℤ) * (y j : ℤ) - (c : ℤ) := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hqbj) hle; linarith
      have : (c : ℤ) < ((d₂ * y j : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hdes_N : ∀ j < m, q ^ b j * (d₂ * y j - c) = 2 ^ (v₂ * b j) * (d₂ * x ((j + 1) % m) - c) := by
      intro j hj
      have hdes_j := hdes j hj
      have hx_next : c < d₂ * x ((j + 1) % m) := hx_gt ((j + 1) % m) (Nat.mod_lt _ (by omega))
      have hz : ((q ^ b j * (d₂ * y j - c) : ℕ) : ℤ) =
          ((2 ^ (v₂ * b j) * (d₂ * x ((j + 1) % m) - c) : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_sub (le_of_lt (hy_gt j hj)),
          Nat.cast_sub (le_of_lt hx_next), Nat.cast_pow, Nat.cast_ofNat]
        exact hdes_j
      exact_mod_cast hz
    -- Product of ascent equations: q^A * ∏ (d₁ x_j + c) = 2^(v₁ A) * ∏ (d₁ y_j + c)
    have hprod_asc : q ^ A * prodSeq (fun j => d₁ * x j + c) m =
        2 ^ (v₁ * A) * prodSeq (fun j => d₁ * y j + c) m := by
      have h := prodSeq_congr_loc m hasc
      rw [prodSeq_mul_loc, prodSeq_mul_loc, prodSeq_pow_base_loc,
        show prodSeq (fun j => 2 ^ (v₁ * a j)) m = 2 ^ (v₁ * A) by
          have h2 : ∀ n, prodSeq (fun j => 2 ^ (v₁ * a j)) n = 2 ^ (v₁ * sumSeq a n) := by
            intro n; induction n with
            | zero => simp [prodSeq, sumSeq]
            | succ n ih => simp only [prodSeq, sumSeq, ih, Nat.mul_add, pow_add]
          exact h2 m] at h
      exact h
    -- Product of descent equations: q^B * ∏ (d₂ y_j - c) = 2^(v₂ B) * ∏ (d₂ x_j - c)
    have hprod_des : q ^ B * prodSeq (fun j => d₂ * y j - c) m =
        2 ^ (v₂ * B) * prodSeq (fun j => d₂ * x j - c) m := by
      have h := prodSeq_congr_loc m hdes_N
      rw [prodSeq_mul_loc, prodSeq_mul_loc, prodSeq_pow_base_loc,
        show prodSeq (fun j => 2 ^ (v₂ * b j)) m = 2 ^ (v₂ * B) by
          have h2 : ∀ n, prodSeq (fun j => 2 ^ (v₂ * b j)) n = 2 ^ (v₂ * sumSeq b n) := by
            intro n; induction n with
            | zero => simp [prodSeq, sumSeq]
            | succ n ih => simp only [prodSeq, sumSeq, ih, Nat.mul_add, pow_add]
          exact h2 m,
        prodSeq_cyclic_shift_loc hm (fun j => d₂ * x j - c)] at h
      exact h
    -- Combined exact conservation:
    -- 2^(v₁ A + v₂ B) * ∏ ((d₂ x_j - c) * (d₁ y_j + c)) = q^(A + B) * ∏ ((d₁ x_j + c) * (d₂ y_j - c))
    have hcons : 2 ^ (v₁ * A + v₂ * B) *
          prodSeq (fun j => (d₂ * x j - c) * (d₁ * y j + c)) m =
        q ^ (A + B) * prodSeq (fun j => (d₁ * x j + c) * (d₂ * y j - c)) m := by
      rw [prodSeq_mul_loc, prodSeq_mul_loc, pow_add, pow_add]
      calc 2 ^ (v₁ * A) * 2 ^ (v₂ * B) *
            (prodSeq (fun j => d₂ * x j - c) m * prodSeq (fun j => d₁ * y j + c) m)
          = (2 ^ (v₁ * A) * prodSeq (fun j => d₁ * y j + c) m) *
            (2 ^ (v₂ * B) * prodSeq (fun j => d₂ * x j - c) m) := by ring
        _ = (q ^ A * prodSeq (fun j => d₁ * x j + c) m) *
            (q ^ B * prodSeq (fun j => d₂ * y j - c) m) := by rw [← hprod_asc, ← hprod_des]
        _ = q ^ A * q ^ B *
            (prodSeq (fun j => d₁ * x j + c) m * prodSeq (fun j => d₂ * y j - c) m) := by ring
    -- Pointwise strict bound at each block j < m:
    have h2v_fac : d₁ + d₂ = 2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) := by
      have h1z := two_pow_sub_int_cast_2 hv12
      have h2z : ((d₁ + d₂ : ℕ) : ℤ) = (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
        dsimp only [d₁, d₂]; rw [Nat.cast_add, Nat.cast_sub (le_of_lt h2v1),
          Nat.cast_sub (le_of_lt h2v2)]; push_cast; ring
      exact_mod_cast h2z.trans h1z
    have hpt : ∀ j < m,
        ((d₁ * x j + c) * (d₂ * y j - c)) * (d₁ * q ^ b ((j + m - 1) % m)) <
        ((d₂ * x j - c) * (d₁ * y j + c)) *
          (d₁ * q ^ b ((j + m - 1) % m) + c * (2 ^ (v₂ - v₁) - 1)) := by
      intro j hj
      have hdvdj := valley_divisibility_plus hqodd hsys j hj
      have habsj : (((2 ^ v₂ - q : ℕ) : ℤ) * (x j : ℤ) - (c : ℤ)).natAbs = d₂ * x j - c := by
        have hxj_d2 : c < d₂ * x j := hx_gt j hj
        have hcast : ((d₂ * x j - c : ℕ) : ℤ) = ((2 ^ v₂ - q : ℕ) : ℤ) * (x j : ℤ) - (c : ℤ) := by
          rw [Nat.cast_sub (le_of_lt hxj_d2)]; push_cast; rfl
        rw [← hcast, Int.natAbs_natCast]
      rw [habsj] at hdvdj
      have hle_xj : 2 ^ v₁ * q ^ b ((j + m - 1) % m) ≤ d₂ * x j - c :=
        Nat.le_of_dvd (by have := hx_gt j hj; omega) hdvdj
      -- Peak strict inequality: d₁ * (d₂ y_j - c) < d₂ * (d₁ y_j + c)
      have hpeak : d₁ * (d₂ * y j - c) < d₂ * (d₁ * y j + c) := by
        have h1y : d₁ * (d₂ * y j - c) + d₁ * c = d₁ * (d₂ * y j) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt (hy_gt j hj))]
        have hd1_pos : 0 < d₁ := by omega
        have hd2_pos : 0 < d₂ := by omega
        nlinarith
      -- Valley exact inequality: d₂ * (d₁ x_j + c) * q^b_prev ≤ (d₂ x_j - c) * (d₁ * q^b_prev + c * (2^(v₂-v₁)-1))
      have hval : d₂ * (d₁ * x j + c) * q ^ b ((j + m - 1) % m) ≤
          (d₂ * x j - c) * (d₁ * q ^ b ((j + m - 1) % m) + c * (2 ^ (v₂ - v₁) - 1)) := by
        have hid_x : d₂ * (d₁ * x j + c) = d₁ * (d₂ * x j - c) + c * (d₁ + d₂) := by
          have h1x : d₁ * (d₂ * x j - c) + d₁ * c = d₁ * (d₂ * x j) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt (hx_gt j hj))]
          linarith
        rw [hid_x, h2v_fac]
        have h2pow_pos : 0 < 2 ^ v₁ := Nat.pow_pos (by decide)
        -- Multiply both sides by 2 ^ v₁? Even simpler: c * (2^v₁ * k) * q^b_prev ≤ c * k * (d₂ x_j - c)!
        have hstep : c * (2 ^ v₁ * (2 ^ (v₂ - v₁) - 1)) * q ^ b ((j + m - 1) % m) ≤
            (d₂ * x j - c) * (c * (2 ^ (v₂ - v₁) - 1)) := by
          have hre : c * (2 ^ v₁ * (2 ^ (v₂ - v₁) - 1)) * q ^ b ((j + m - 1) % m) =
              (2 ^ v₁ * q ^ b ((j + m - 1) % m)) * (c * (2 ^ (v₂ - v₁) - 1)) := by ring
          rw [hre]
          exact Nat.mul_le_mul_right _ hle_xj
        linarith
      -- Multiply hpeak and hval and cancel d₂ > 0:
      have hd2_pos : 0 < d₂ := by omega
      have hmul1 : d₂ * (((d₁ * x j + c) * (d₂ * y j - c)) * (d₁ * q ^ b ((j + m - 1) % m))) =
          (d₂ * (d₁ * x j + c) * q ^ b ((j + m - 1) % m)) * (d₁ * (d₂ * y j - c)) := by ring
      have hmul2 : d₂ * (((d₂ * x j - c) * (d₁ * y j + c)) *
            (d₁ * q ^ b ((j + m - 1) % m) + c * (2 ^ (v₂ - v₁) - 1))) =
          ((d₂ * x j - c) * (d₁ * q ^ b ((j + m - 1) % m) + c * (2 ^ (v₂ - v₁) - 1))) *
            (d₂ * (d₁ * y j + c)) := by ring
      have hcomb : (d₂ * (d₁ * x j + c) * q ^ b ((j + m - 1) % m)) * (d₁ * (d₂ * y j - c)) <
          ((d₂ * x j - c) * (d₁ * q ^ b ((j + m - 1) % m) + c * (2 ^ (v₂ - v₁) - 1))) *
            (d₂ * (d₁ * y j + c)) := by
        have hposL : 0 < d₂ * (d₁ * x j + c) * q ^ b ((j + m - 1) % m) :=
          Nat.mul_pos (Nat.mul_pos hd2_pos (by omega)) (Nat.pow_pos hqpos)
        have hposR : 0 < d₁ * (d₂ * y j - c) := Nat.mul_pos (by omega) (by have := hy_gt j hj; omega)
        calc (d₂ * (d₁ * x j + c) * q ^ b ((j + m - 1) % m)) * (d₁ * (d₂ * y j - c))
            < (d₂ * (d₁ * x j + c) * q ^ b ((j + m - 1) % m)) * (d₂ * (d₁ * y j + c)) :=
              Nat.mul_lt_mul_of_pos_left hpeak hposL
          _ ≤ ((d₂ * x j - c) * (d₁ * q ^ b ((j + m - 1) % m) + c * (2 ^ (v₂ - v₁) - 1))) *
                (d₂ * (d₁ * y j + c)) :=
              Nat.mul_le_mul_right _ hval
      rw [← hmul1, ← hmul2] at hcomb
      exact Nat.lt_of_mul_lt_mul_left hcomb
    -- Take product over j < m:
    have hPpos : ∀ j < m, 0 < ((d₁ * x j + c) * (d₂ * y j - c)) * (d₁ * q ^ b ((j + m - 1) % m)) := by
      intro j hj
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by have := hy_gt j hj; omega))
        (Nat.mul_pos (by omega) (Nat.pow_pos hqpos))
    have hPlt := prodSeq_lt_of_lt_loc m hm hPpos hpt
    conv at hPlt => lhs; rw [prodSeq_mul_loc]
    conv at hPlt => rhs; rw [prodSeq_mul_loc]
    -- Simplify the prev-shifted products via cyclic shift!
    have hshift_back : ∀ g : ℕ → ℕ, prodSeq (fun j => g ((j + m - 1) % m)) m = prodSeq g m := by
      intro g
      have h := prodSeq_cyclic_shift_loc hm (fun j => g ((j + m - 1) % m))
      rw [← h]
      refine prodSeq_congr_loc m (fun j hj => ?_)
      congr 1
      have h1m : ((j + 1) % m + m - 1) % m = j := by
        by_cases hj1 : j + 1 < m
        · rw [Nat.mod_eq_of_lt hj1, show j + 1 + m - 1 = j + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hjm : j + 1 = m := by omega
          rw [hjm, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      exact h1m
    have hL_fac : prodSeq (fun j => d₁ * q ^ b ((j + m - 1) % m)) m = d₁ ^ m * q ^ B := by
      rw [hshift_back (fun j => d₁ * q ^ b j), prodSeq_mul_loc, prodSeq_const_loc, prodSeq_pow_base_loc]
    have hR_fac : prodSeq (fun j => d₁ * q ^ b ((j + m - 1) % m) + c * (2 ^ (v₂ - v₁) - 1)) m =
        prodSeq (fun j => d₁ * q ^ b j + c * (2 ^ (v₂ - v₁) - 1)) m :=
      hshift_back (fun j => d₁ * q ^ b j + c * (2 ^ (v₂ - v₁) - 1))
    rw [hL_fac, hR_fac] at hPlt
    -- Multiply by q^(A + B) > 0 and substitute hcons!
    have hqAB_pos : 0 < q ^ (A + B) := Nat.pow_pos hqpos
    have hmul_q := Nat.mul_lt_mul_of_pos_left hPlt hqAB_pos
    have hL_eq : q ^ (A + B) * (prodSeq (fun j => (d₁ * x j + c) * (d₂ * y j - c)) m * (d₁ ^ m * q ^ B)) =
        prodSeq (fun j => (d₂ * x j - c) * (d₁ * y j + c)) m * (2 ^ (v₁ * A + v₂ * B) * d₁ ^ m * q ^ B) := by
      calc q ^ (A + B) * (prodSeq (fun j => (d₁ * x j + c) * (d₂ * y j - c)) m * (d₁ ^ m * q ^ B))
          = (q ^ (A + B) * prodSeq (fun j => (d₁ * x j + c) * (d₂ * y j - c)) m) * (d₁ ^ m * q ^ B) := by ring
        _ = (2 ^ (v₁ * A + v₂ * B) * prodSeq (fun j => (d₂ * x j - c) * (d₁ * y j + c)) m) *
              (d₁ ^ m * q ^ B) := by rw [← hcons]
        _ = prodSeq (fun j => (d₂ * x j - c) * (d₁ * y j + c)) m *
              (2 ^ (v₁ * A + v₂ * B) * d₁ ^ m * q ^ B) := by ring
    have hR_eq : q ^ (A + B) * (prodSeq (fun j => (d₂ * x j - c) * (d₁ * y j + c)) m *
          prodSeq (fun j => d₁ * q ^ b j + c * (2 ^ (v₂ - v₁) - 1)) m) =
        prodSeq (fun j => (d₂ * x j - c) * (d₁ * y j + c)) m *
          (q ^ (A + B) * prodSeq (fun j => d₁ * q ^ b j + c * (2 ^ (v₂ - v₁) - 1)) m) := by ring
    rw [hL_eq, hR_eq] at hmul_q
    exact Nat.lt_of_mul_lt_mul_left hmul_q
  refine ⟨hprod, ?_, ?_⟩
  · intro q v₁ v₂ m x y a b hqodd hv1 hv12 h2v1 h2v2 hsys hx_gt A B
    let d₁ := q - 2 ^ v₁
    let d₂ := 2 ^ v₂ - q
    have hB_ge : m ≤ B := sumSeq_ge_len m (fun j hj => (hsys.2.1 j hj).2.1)
    have hmain := hprod hqodd le_rfl hv1 hv12 h2v1 h2v2 hsys hx_gt
    -- Universal 2-line bound: 2^(v₂ - v₁) - 1 ≤ d₁ * d₂
    have hk_le : 2 ^ (v₂ - v₁) - 1 ≤ d₁ * d₂ := by
      have h2v_fac : d₁ + d₂ = 2 ^ v₁ * (2 ^ (v₂ - v₁) - 1) := by
        have h1z := two_pow_sub_int_cast_2 hv12
        have h2z : ((d₁ + d₂ : ℕ) : ℤ) = (2 : ℤ) ^ v₂ - (2 : ℤ) ^ v₁ := by
          dsimp only [d₁, d₂]; rw [Nat.cast_add, Nat.cast_sub (le_of_lt h2v1),
            Nat.cast_sub (le_of_lt h2v2)]; push_cast; ring
        exact_mod_cast h2z.trans h1z
      have h2v1_ge : 2 ≤ 2 ^ v₁ := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ v₁ := Nat.pow_le_pow_right (by decide) hv1
      have hd1_ge : 1 ≤ d₁ := by omega
      have hd2_ge : 1 ≤ d₂ := by omega
      have hprod_ge : d₁ + d₂ ≤ d₁ * d₂ + 1 := by nlinarith
      have h1k : 1 ≤ 2 ^ (v₂ - v₁) - 1 := by
        have : 2 ≤ 2 ^ (v₂ - v₁) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (v₂ - v₁) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      nlinarith
    have hstep_le : ∀ j < m, d₁ * q ^ b j + 1 * (2 ^ (v₂ - v₁) - 1) ≤ (d₁ * 2 ^ v₂) * q ^ (b j - 1) := by
      intro j hj
      have hbj : 1 ≤ b j := (hsys.2.1 j hj).2.1
      have hqb : q ^ b j = q * q ^ (b j - 1) := by
        conv_lhs => rw [show b j = 1 + (b j - 1) by omega]
        rw [pow_add, pow_one]
      have hqpos : 1 ≤ q ^ (b j - 1) := Nat.one_le_pow _ q (by have := Nat.one_le_pow v₁ 2 (by decide); omega)
      have hd1_2 : d₁ * q + (2 ^ (v₂ - v₁) - 1) ≤ d₁ * 2 ^ v₂ := by
        have hsum : d₁ * q + d₁ * d₂ = d₁ * 2 ^ v₂ := by
          rw [← Nat.mul_add, show q + d₂ = 2 ^ v₂ by omega]
        omega
      rw [one_mul, hqb]
      calc d₁ * (q * q ^ (b j - 1)) + (2 ^ (v₂ - v₁) - 1)
          ≤ d₁ * (q * q ^ (b j - 1)) + (2 ^ (v₂ - v₁) - 1) * q ^ (b j - 1) := by
            have : (2 ^ (v₂ - v₁) - 1) * 1 ≤ (2 ^ (v₂ - v₁) - 1) * q ^ (b j - 1) :=
              Nat.mul_le_mul_left _ hqpos
            omega
        _ = (d₁ * q + (2 ^ (v₂ - v₁) - 1)) * q ^ (b j - 1) := by ring
        _ ≤ (d₁ * 2 ^ v₂) * q ^ (b j - 1) := Nat.mul_le_mul_right _ hd1_2
    have hP_le := prodSeq_le_of_le_loc m hstep_le
    have hsum_sub : sumSeq (fun j => b j - 1) m + m = B := by
      have haux : ∀ n, (∀ j < n, 1 ≤ b j) → sumSeq (fun j => b j - 1) n + n = sumSeq b n := by
        intro n; induction n with
        | zero => intro _; simp [sumSeq]
        | succ n ih =>
          intro h; have h1 := ih (fun j hj => h j (by omega)); have h2 := h n (Nat.lt_succ_self n)
          simp only [sumSeq]; omega
      exact haux m (fun j hj => (hsys.2.1 j hj).2.1)
    rw [prodSeq_mul_loc, prodSeq_const_loc, prodSeq_pow_base_loc, mul_pow, ← pow_mul] at hP_le
    have hlt1 : 2 ^ (v₁ * A + v₂ * B) * d₁ ^ m * q ^ B <
        q ^ (A + B) * (d₁ ^ m * 2 ^ (v₂ * m) * q ^ (B - m)) := by
      have hsub : sumSeq (fun j => b j - 1) m = B - m := by omega
      rw [hsub] at hP_le
      exact lt_of_lt_of_le hmain (Nat.mul_le_mul_left _ hP_le)
    -- Rewrite both sides to cancel d₁^m * 2^(v₂ * m) * q^B > 0:
    have h2split : 2 ^ (v₁ * A + v₂ * B) = 2 ^ (v₂ * m) * 2 ^ (v₁ * A + v₂ * (B - m)) := by
      rw [← pow_add]; congr 1
      have : v₂ * m + v₂ * (B - m) = v₂ * B := by rw [← Nat.mul_add, Nat.add_sub_cancel' hB_ge]
      omega
    have hqsplit : q ^ (A + B) * q ^ (B - m) = q ^ B * q ^ (A + B - m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hL : 2 ^ (v₁ * A + v₂ * B) * d₁ ^ m * q ^ B =
        (d₁ ^ m * 2 ^ (v₂ * m) * q ^ B) * 2 ^ (v₁ * A + v₂ * (B - m)) := by
      rw [h2split]; ring
    have hR : q ^ (A + B) * (d₁ ^ m * 2 ^ (v₂ * m) * q ^ (B - m)) =
        (d₁ ^ m * 2 ^ (v₂ * m) * q ^ B) * q ^ (A + B - m) := by
      calc q ^ (A + B) * (d₁ ^ m * 2 ^ (v₂ * m) * q ^ (B - m))
          = (d₁ ^ m * 2 ^ (v₂ * m)) * (q ^ (A + B) * q ^ (B - m)) := by ring
        _ = (d₁ ^ m * 2 ^ (v₂ * m)) * (q ^ B * q ^ (A + B - m)) := by rw [hqsplit]
        _ = (d₁ ^ m * 2 ^ (v₂ * m) * q ^ B) * q ^ (A + B - m) := by ring
    rw [hL, hR] at hlt1
    exact ⟨hB_ge, Nat.lt_of_mul_lt_mul_left hlt1⟩
  · intro m x y a b hsys hx_gt hb_ge2
    have hmain := hprod (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (by decide) le_rfl le_rfl (by decide)
      (by decide) (by decide) hsys (by intro j hj; simpa using hx_gt j hj)
    simp only [show 3 - 2 ^ 1 = 1 by decide, one_pow, mul_one, one_mul,
      show 2 ^ (2 - 1) - 1 = 1 by decide] at hmain
    have hstep : ∀ j < m, 9 * (3 ^ b j + 1) ≤ 10 * 3 ^ b j := by
      intro j hj
      have h9 : 9 ≤ 3 ^ b j := by
        calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ b j := Nat.pow_le_pow_right (by decide) (hb_ge2 j hj)
      omega
    have hP := prodSeq_le_of_le_loc m hstep
    rw [prodSeq_mul_loc, prodSeq_const_loc, prodSeq_mul_loc, prodSeq_const_loc,
      prodSeq_pow_base_loc] at hP
    have h9pos : 0 < 9 ^ m := Nat.pow_pos (by decide)
    have hmul := Nat.mul_lt_mul_of_pos_left hmain h9pos
    have hlt1 : 9 ^ m * (2 ^ (sumSeq a m + 2 * sumSeq b m) * 3 ^ sumSeq b m) <
        3 ^ (sumSeq a m + sumSeq b m) * (10 ^ m * 3 ^ sumSeq b m) := by
      calc 9 ^ m * (2 ^ (sumSeq a m + 2 * sumSeq b m) * 3 ^ sumSeq b m)
          < 9 ^ m * (3 ^ (sumSeq a m + sumSeq b m) * prodSeq (fun j => 3 ^ b j + 1) m) := hmul
        _ = 3 ^ (sumSeq a m + sumSeq b m) * (9 ^ m * prodSeq (fun j => 3 ^ b j + 1) m) := by ring
        _ ≤ 3 ^ (sumSeq a m + sumSeq b m) * (10 ^ m * 3 ^ sumSeq b m) :=
              Nat.mul_le_mul_left _ hP
    have hL : 9 ^ m * (2 ^ (sumSeq a m + 2 * sumSeq b m) * 3 ^ sumSeq b m) =
        3 ^ sumSeq b m * (9 ^ m * 2 ^ (sumSeq a m + 2 * sumSeq b m)) := by ring
    have hR : 3 ^ (sumSeq a m + sumSeq b m) * (10 ^ m * 3 ^ sumSeq b m) =
        3 ^ sumSeq b m * (10 ^ m * 3 ^ (sumSeq a m + sumSeq b m)) := by ring
    rw [hL, hR] at hlt1
    exact Nat.lt_of_mul_lt_mul_left hlt1

/-! ## §3. Universal All-Odd-`q` `2`-Block Critical-Line Collapse (`B = B₀`) & `3x + 1`
`2`-Block Exponential Proximity -/

/-- **Universal All-Odd-`q` `2`-Block Critical-Line Collapse (`∀ q ≥ 3` Odd, Adjacent Shifts
`2 ^ v₀ < q < 2 ^ (v₀ + 1)`, `∀ a₀, b₀, a₁, b₁ ≥ 1`, ZERO Baker)**:
On EVERY nontrivial `2`-block `{v₀, v₀ + 1}`-cycle of `q x + 1` (`TwoShiftBlockSystemPlus q 1 v₀ (v₀ + 1) 2`,
`∀ j < 2, 1 < (2 ^ (v₀ + 1) - q) * x j`):
**`2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) < q ^ (A + B - 1)`**!
That is, the ENTIRE `2`-block upper half-plane `B ≥ B₀(q, v₀, A) + 1` is unconditionally killed across
ALL odd `q ≥ 3`, locking EVERY `2`-block adjacent-shift cycle of `q x + 1` onto the SINGLE critical
line `B = B₀(q, v₀, A)`! -/
theorem universal_all_odd_q_two_block_critical_line_collapse {q v₀ : ℕ} {x y a b : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hv0 : 1 ≤ v₀) (h2v1 : 2 ^ v₀ < q) (h2v2 : q < 2 ^ (v₀ + 1))
    (hsys : TwoShiftBlockSystemPlus q 1 v₀ (v₀ + 1) 2 x y a b)
    (hx_gt : ∀ j < 2, 1 < (2 ^ (v₀ + 1) - q) * x j) :
    let A := sumSeq a 2
    let B := sumSeq b 2
    2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) < q ^ (A + B - 1) := by
  intro A B
  have ha0 : 1 ≤ a 0 := (hsys.2.1 0 (by decide)).1
  have hb0 : 1 ≤ b 0 := (hsys.2.1 0 (by decide)).2.1
  have ha1 : 1 ≤ a 1 := (hsys.2.1 1 (by decide)).1
  have hb1 : 1 ≤ b 1 := (hsys.2.1 1 (by decide)).2.1
  have hA_eq : A = a 0 + a 1 := by simp [A, sumSeq]
  have hB_eq : B = b 0 + b 1 := by simp [B, sumSeq]
  by_cases hq5 : 5 ≤ q
  · -- Universal q ≥ 5 proof (3 lines!): d₁ * d₂ ≥ 3 ⇒ (d₁ * q + 1)^2 < d₁^2 * q * 2^(v₀ + 1)
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    have hmain := universal_all_m_product_upper_bound_and_upper_half_plane_kill.1
      hqodd le_rfl hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 hsys hx_gt
    have hv0_ge2 : 2 ≤ v₀ := by
      by_contra hlt
      have hv1 : v₀ = 1 := by omega
      rw [hv1] at h2v2; norm_num at h2v2; omega
    have hsum_d : d₁ + d₂ = 2 ^ v₀ := by
      have h2 : 2 ^ (v₀ + 1) = 2 ^ v₀ + 2 ^ v₀ := by rw [pow_succ]; ring
      omega
    have h2v0_ge4 : 4 ≤ 2 ^ v₀ := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) hv0_ge2
    have hd1_ge1 : 1 ≤ d₁ := by omega
    have hd2_ge1 : 1 ≤ d₂ := by omega
    have hd12 : 3 ≤ d₁ * d₂ := by nlinarith
    have hsq_lt : (d₁ * q + 1) ^ 2 < d₁ ^ 2 * q * 2 ^ (v₀ + 1) := by
      have h2q : 2 ^ (v₀ + 1) = q + d₂ := by omega
      rw [h2q]
      have h1 : d₁ ^ 2 * q * (q + d₂) = d₁ ^ 2 * q ^ 2 + d₁ * q * (d₁ * d₂) := by ring
      have h2 : (d₁ * q + 1) ^ 2 = d₁ ^ 2 * q ^ 2 + 2 * (d₁ * q) + 1 := by ring
      rw [h1, h2]
      have h3 : 3 * (d₁ * q) ≤ d₁ * q * (d₁ * d₂) := by
        rw [Nat.mul_comm (d₁ * q) (d₁ * d₂)]; exact Nat.mul_le_mul_right _ hd12
      nlinarith
    have hstep_le : ∀ j < 2, d₁ * q ^ b j + 1 * (2 ^ ((v₀ + 1) - v₀) - 1) ≤ (d₁ * q + 1) * q ^ (b j - 1) := by
      intro j hj
      have hbj : 1 ≤ b j := (hsys.2.1 j hj).2.1
      have hqb : q ^ b j = q * q ^ (b j - 1) := by
        conv_lhs => rw [show b j = 1 + (b j - 1) by omega]
        rw [pow_add, pow_one]
      have h1 : 1 ≤ q ^ (b j - 1) := Nat.one_le_pow _ q (by omega)
      rw [show (v₀ + 1) - v₀ = 1 by omega, show 1 * (2 ^ 1 - 1) = 1 by decide, hqb]
      nlinarith
    have hP := prodSeq_le_of_le_loc 2 hstep_le
    have hP2 : prodSeq (fun j => d₁ * q ^ b j + 1 * (2 ^ ((v₀ + 1) - v₀) - 1)) 2 ≤
        (d₁ * q + 1) ^ 2 * q ^ (B - 2) := by
      have hmul_q : q ^ (b 0 - 1) * q ^ (b 1 - 1) = q ^ (B - 2) := by
        rw [← pow_add]; congr 1; omega
      have hR_eq : prodSeq (fun j => (d₁ * q + 1) * q ^ (b j - 1)) 2 =
          (d₁ * q + 1) ^ 2 * q ^ (B - 2) := by
        simp only [prodSeq, one_mul]
        calc (d₁ * q + 1) * q ^ (b 0 - 1) * ((d₁ * q + 1) * q ^ (b 1 - 1))
            = (d₁ * q + 1) ^ 2 * (q ^ (b 0 - 1) * q ^ (b 1 - 1)) := by ring
          _ = (d₁ * q + 1) ^ 2 * q ^ (B - 2) := by rw [hmul_q]
      rw [← hR_eq]; exact hP
    have hlt1 : 2 ^ (v₀ * A + (v₀ + 1) * B) * d₁ ^ 2 * q ^ B <
        q ^ (A + B) * (d₁ ^ 2 * q * 2 ^ (v₀ + 1) * q ^ (B - 2)) := by
      have hlt_sq : (d₁ * q + 1) ^ 2 * q ^ (B - 2) < d₁ ^ 2 * q * 2 ^ (v₀ + 1) * q ^ (B - 2) :=
        Nat.mul_lt_mul_of_pos_right hsq_lt (Nat.pow_pos (by omega))
      exact lt_trans (lt_of_lt_of_le hmain (Nat.mul_le_mul_left _ hP2))
        (Nat.mul_lt_mul_of_pos_left hlt_sq (Nat.pow_pos (by omega)))
    have h2split : 2 ^ (v₀ * A + (v₀ + 1) * B) =
        2 ^ (v₀ + 1) * 2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) := by
      rw [← pow_add]; congr 1
      have : (v₀ + 1) + (v₀ + 1) * (B - 1) = (v₀ + 1) * B := by
        calc (v₀ + 1) + (v₀ + 1) * (B - 1) = (v₀ + 1) * (1 + (B - 1)) := by ring
          _ = (v₀ + 1) * B := by rw [show 1 + (B - 1) = B by omega]
      omega
    have hqsplit : q ^ (A + B) * (q * q ^ (B - 2)) = q ^ B * q ^ (A + B - 1) := by
      rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
    have hL : 2 ^ (v₀ * A + (v₀ + 1) * B) * d₁ ^ 2 * q ^ B =
        (d₁ ^ 2 * 2 ^ (v₀ + 1) * q ^ B) * 2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) := by
      rw [h2split]; ring
    have hR : q ^ (A + B) * (d₁ ^ 2 * q * 2 ^ (v₀ + 1) * q ^ (B - 2)) =
        (d₁ ^ 2 * 2 ^ (v₀ + 1) * q ^ B) * q ^ (A + B - 1) := by
      calc q ^ (A + B) * (d₁ ^ 2 * q * 2 ^ (v₀ + 1) * q ^ (B - 2))
          = (d₁ ^ 2 * 2 ^ (v₀ + 1)) * (q ^ (A + B) * (q * q ^ (B - 2))) := by ring
        _ = (d₁ ^ 2 * 2 ^ (v₀ + 1)) * (q ^ B * q ^ (A + B - 1)) := by rw [hqsplit]
        _ = (d₁ ^ 2 * 2 ^ (v₀ + 1) * q ^ B) * q ^ (A + B - 1) := by ring
    rw [hL, hR] at hlt1
    exact Nat.lt_of_mul_lt_mul_left hlt1
  · -- q = 3, v₀ = 1 proof (Case A: one block ratio ≤ 1; Case B: both blocks > 1 ⇒ b₀, b₁ ≥ 2!)
    have h2v_ge2 : 2 ≤ 2 ^ v₀ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) hv0
    have hq3 : q = 3 := by omega
    have hv1 : v₀ = 1 := by
      by_contra hne
      have hge2 : 2 ≤ v₀ := by omega
      have h4 : 4 ≤ 2 ^ v₀ := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) hge2
      omega
    subst hq3; subst hv1
    by_contra hnot
    have hge : 3 ^ (A + B - 1) ≤ 2 ^ (1 * A + 2 * (B - 1)) := Nat.le_of_not_lt hnot
    -- Helper: if 3^(a_i + b_i) < 2^(a_i + 2 b_i) with a_i ≥ 1, then 2 ≤ b_i
    have hge2_of_gt1 : ∀ {ai bi : ℕ}, 1 ≤ ai → 3 ^ (ai + bi) < 2 ^ (ai + 2 * bi) → 2 ≤ bi := by
      intro ai bi hai hlt
      by_contra hlt2
      have hbi : bi ≤ 1 := by omega
      rcases (by omega : bi = 0 ∨ bi = 1) with rfl | rfl
      · have : 2 ^ ai ≤ 3 ^ ai := Nat.pow_le_pow_left (by decide) ai
        simp only [Nat.add_zero, mul_zero] at hlt; omega
      · have h23 : 2 ^ (ai - 1) ≤ 3 ^ (ai - 1) := Nat.pow_le_pow_left (by decide) (ai - 1)
        have h2a : 2 ^ (ai + 2 * 1) = 8 * 2 ^ (ai - 1) := by
          rw [show ai + 2 * 1 = 3 + (ai - 1) by omega, pow_add]; norm_num
        have h3a : 3 ^ (ai + 1) = 9 * 3 ^ (ai - 1) := by
          rw [show ai + 1 = 2 + (ai - 1) by omega, pow_add]; norm_num
        rw [h2a, h3a] at hlt; omega
    -- Helper for Case A: given a 2-block system with 2^(a 0 + 2 b 0) ≤ 3^(a 0 + b 0), derive False!
    have hcaseA : ∀ {x' y' a' b' : ℕ → ℕ},
        TwoShiftBlockSystemPlus 3 1 1 2 2 x' y' a' b' →
        (∀ j < 2, 1 < (2 ^ 2 - 3) * x' j) →
        sumSeq a' 2 = A → sumSeq b' 2 = B →
        2 ^ (a' 0 + 2 * b' 0) ≤ 3 ^ (a' 0 + b' 0) → False := by
      intro x' y' a' b' hsys' hx' hA' hB' hle0
      have ha'0 : 1 ≤ a' 0 := (hsys'.2.1 0 (by decide)).1
      have ha'1 : 1 ≤ a' 1 := (hsys'.2.1 1 (by decide)).1
      have hb'0 : 1 ≤ b' 0 := (hsys'.2.1 0 (by decide)).2.1
      have hb'1 : 1 ≤ b' 1 := (hsys'.2.1 1 (by decide)).2.1
      have hA'_eq : A = a' 0 + a' 1 := by rw [← hA']; simp [sumSeq]
      have hB'_eq : B = b' 0 + b' 1 := by rw [← hB']; simp [sumSeq]
      obtain ⟨hltD', _, _, _, hs0_le⟩ := universal_m_block_closed_form_and_exact_D_eq_gcd.1
        (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (by decide) le_rfl le_rfl (by decide)
        (by decide) (by decide) hsys' (hx' 0 (by decide))
      rw [hA', hB'] at hltD' hs0_le
      simp only [show 3 - 2 ^ 1 = 1 by decide, one_mul, show 2 ^ (2 - 1) - 1 = 1 by decide,
        show 2 - 1 = 1 by decide] at hs0_le
      -- Block 1 MUST have ratio > 1, forcing 2 ≤ b' 1!
      have hgt1 : 3 ^ (a' 1 + b' 1) < 2 ^ (a' 1 + 2 * b' 1) := by
        by_contra hle1; push Not at hle1
        have hmul := Nat.mul_le_mul hle0 hle1
        rw [← pow_add, ← pow_add] at hmul
        have he1 : a' 0 + 2 * b' 0 + (a' 1 + 2 * b' 1) = 1 * A + 2 * B := by omega
        have he2 : a' 0 + b' 0 + (a' 1 + b' 1) = A + B := by omega
        rw [he1, he2] at hmul; omega
      have hb1_ge2 : 2 ≤ b' 1 := hge2_of_gt1 ha'1 hgt1
      -- Bound s0 = blockSigmaADiv 3 1 2 a' b' 1 < 2 * 3^(A + b' 0):
      have hs0_lt : blockSigmaADiv 3 1 2 a' b' 1 < 2 * 3 ^ (A + b' 0) := by
        simp only [blockSigmaADiv, blockSigmaA, sumSeq, Nat.zero_add, mul_zero, pow_zero, one_mul,
          Nat.add_zero]
        have h1_lt : 3 ^ a' 1 * (3 ^ b' 0 * (3 ^ a' 0 - 2 ^ a' 0)) < 3 ^ (A + b' 0) := by
          have hsub : 3 ^ a' 0 - 2 ^ a' 0 < 3 ^ a' 0 := by
            have : 0 < 2 ^ a' 0 := Nat.pow_pos (by decide)
            have : 2 ^ a' 0 < 3 ^ a' 0 := Nat.pow_lt_pow_left (by decide) (by omega)
            omega
          calc 3 ^ a' 1 * (3 ^ b' 0 * (3 ^ a' 0 - 2 ^ a' 0))
              < 3 ^ a' 1 * (3 ^ b' 0 * 3 ^ a' 0) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hsub (Nat.pow_pos (by decide)))
                  (Nat.pow_pos (by decide))
            _ = 3 ^ (A + b' 0) := by rw [← pow_add, ← pow_add]; congr 1; omega
        have h2_lt : 2 ^ (a' 0 + 2 * b' 0) * (3 ^ a' 1 - 2 ^ a' 1) < 3 ^ (A + b' 0) := by
          have hsub : 3 ^ a' 1 - 2 ^ a' 1 < 3 ^ a' 1 := by
            have : 0 < 2 ^ a' 1 := Nat.pow_pos (by decide)
            have : 2 ^ a' 1 < 3 ^ a' 1 := Nat.pow_lt_pow_left (by decide) (by omega)
            omega
          calc 2 ^ (a' 0 + 2 * b' 0) * (3 ^ a' 1 - 2 ^ a' 1)
              < 2 ^ (a' 0 + 2 * b' 0) * 3 ^ a' 1 :=
                Nat.mul_lt_mul_of_pos_left hsub (Nat.pow_pos (by decide))
            _ ≤ 3 ^ (a' 0 + b' 0) * 3 ^ a' 1 := Nat.mul_le_mul_right _ hle0
            _ = 3 ^ (A + b' 0) := by rw [← pow_add]; congr 1; omega
        omega
      -- Since b' 1 ≥ 2, 3 * (2 * 3^(A + b' 0)) ≤ 2 * 3^(A + B - 1) ⇒ s0 < 3^(A + B - 1) ≤ D!
      have hs0_lt_3 : blockSigmaADiv 3 1 2 a' b' 1 < 3 ^ (A + B - 1) := by
        have h9 : 3 * 3 ^ (A + b' 0) ≤ 3 ^ (A + B - 1) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hD_ge : 3 ^ (A + B - 1) ≤ 2 ^ (A + 2 * B) - 3 ^ (A + B) := by
        have h2s : 2 ^ (A + 2 * B) = 4 * 2 ^ (A + 2 * (B - 1)) := by
          conv_lhs => rw [show A + 2 * B = 2 + (A + 2 * (B - 1)) by omega]
          rw [pow_add]; norm_num
        have h3s : 3 ^ (A + B) = 3 * 3 ^ (A + B - 1) := by
          conv_lhs => rw [show A + B = 1 + (A + B - 1) by omega]
          rw [pow_add, pow_one]
        simp only [one_mul] at hge
        omega
      omega
    -- Split on whether either block has ratio ≤ 1 (Case A) or BOTH have ratio > 1 (Case B)!
    by_cases h0 : 2 ^ (a 0 + 2 * b 0) ≤ 3 ^ (a 0 + b 0)
    · exact hcaseA hsys hx_gt rfl rfl h0
    · by_cases h1 : 2 ^ (a 1 + 2 * b 1) ≤ 3 ^ (a 1 + b 1)
      · have hswap := two_block_swap_system hsys
        have hx_swap : ∀ j < 2, 1 < (2 ^ 2 - 3) * x ((j + 1) % 2) :=
          fun j _ => hx_gt ((j + 1) % 2) (Nat.mod_lt _ (by decide))
        have hA_sw : sumSeq (fun j => a ((j + 1) % 2)) 2 = A := by simp [sumSeq, hA_eq]; omega
        have hB_sw : sumSeq (fun j => b ((j + 1) % 2)) 2 = B := by simp [sumSeq, hB_eq]; omega
        exact hcaseA hswap hx_swap hA_sw hB_sw (by simpa using h1)
      · -- Case B: BOTH blocks have ratio > 1 ⇒ b 0 ≥ 2 AND b 1 ≥ 2 ⇒ 81 * 2^(A+2B) < 100 * 3^(A+B)!
        push Not at h0 h1
        have hb0_ge2 : 2 ≤ b 0 := hge2_of_gt1 ha0 h0
        have hb1_ge2 : 2 ≤ b 1 := hge2_of_gt1 ha1 h1
        have hcomp := universal_all_m_product_upper_bound_and_upper_half_plane_kill.2.2 hsys
          (by intro j hj; simpa using hx_gt j hj)
          (by intro j hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption)
        have h2s : 2 ^ (A + 2 * B) = 4 * 2 ^ (A + 2 * (B - 1)) := by
          conv_lhs => rw [show A + 2 * B = 2 + (A + 2 * (B - 1)) by omega]
          rw [pow_add]; norm_num
        have h3s : 3 ^ (A + B) = 3 * 3 ^ (A + B - 1) := by
          conv_lhs => rw [show A + B = 1 + (A + B - 1) by omega]
          rw [pow_add, pow_one]
        change 9 ^ 2 * 2 ^ (A + 2 * B) < 10 ^ 2 * 3 ^ (A + B) at hcomp
        rw [h2s, h3s] at hcomp
        simp only [one_mul] at hge
        norm_num at hcomp
        omega

/-- **`3x + 1` `2`-Block Critical-Line Exponential Proximity & Unconditional `(1, 1, 1, 2)` Kill**:
1. On EVERY nontrivial `2`-block `{1, 2}`-cycle of `3x + 1`:
   - Whenever `2 ^ (a 0 + 2 * b 0) ≤ 3 ^ (a 0 + b 0)` (WLOG by block swap unless `b 0, b 1 ≥ 2`),
     **`3 ^ b 1 * (2 ^ (A + 2 * B) - 3 ^ (A + B)) < 2 * 3 ^ (A + B)`** (`2^(A+2B)/3^(A+B) < 1 + 2/3^{b₁}`);
   - Whenever `2 ≤ b 0 ∧ 2 ≤ b 1`, **`81 * 2 ^ (A + 2 * B) < 100 * 3 ^ (A + B)`**;
2. Unconditional kill of `(a 0, b 0, a 1, b 1) = (1, 1, 1, 2)` AND `(1, 2, 1, 1)` on `3x + 1`
   via our all-`m` exact `D = gcd(Σ_A, Σ_B)` rigidity (`D = 13 ≠ 1 = Nat.gcd 153 166`)! -/
theorem collatz_two_block_critical_line_exponential_proximity_and_one_one_one_two_kill :
    (∀ {x y a b : ℕ → ℕ},
      TwoShiftBlockSystemPlus 3 1 1 2 2 x y a b → (∀ j < 2, 1 < x j) →
      let A := sumSeq a 2
      let B := sumSeq b 2
      (2 ^ (a 0 + 2 * b 0) ≤ 3 ^ (a 0 + b 0) →
        3 ^ b 1 * (2 ^ (A + 2 * B) - 3 ^ (A + B)) < 2 * 3 ^ (A + B)) ∧
      (2 ≤ b 0 ∧ 2 ≤ b 1 → 81 * 2 ^ (A + 2 * B) < 100 * 3 ^ (A + B))) ∧
    (¬ ∃ (x y a b : ℕ → ℕ),
      TwoShiftBlockSystemPlus 3 1 1 2 2 x y a b ∧ 1 < x 0 ∧
      a 0 = 1 ∧ a 1 = 1 ∧ ((b 0 = 1 ∧ b 1 = 2) ∨ (b 0 = 2 ∧ b 1 = 1))) := by
  constructor
  · intro x y a b hsys hx A B
    have hA_eq : A = a 0 + a 1 := by simp [A, sumSeq]
    have hB_eq : B = b 0 + b 1 := by simp [B, sumSeq]
    constructor
    · intro hle0
      have ha0 : 1 ≤ a 0 := (hsys.2.1 0 (by decide)).1
      have ha1 : 1 ≤ a 1 := (hsys.2.1 1 (by decide)).1
      obtain ⟨_, _, _, _, hs0_le⟩ := universal_m_block_closed_form_and_exact_D_eq_gcd.1
        (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (by decide) le_rfl le_rfl (by decide)
        (by decide) (by decide) hsys (by simpa using hx 0 (by decide))
      simp only [show 3 - 2 ^ 1 = 1 by decide, one_mul, show 2 ^ (2 - 1) - 1 = 1 by decide,
        show 2 - 1 = 1 by decide] at hs0_le
      have hs0_lt : blockSigmaADiv 3 1 2 a b 1 < 2 * 3 ^ (A + b 0) := by
        simp only [blockSigmaADiv, blockSigmaA, sumSeq, Nat.zero_add, mul_zero, pow_zero, one_mul,
          Nat.add_zero]
        have h1_lt : 3 ^ a 1 * (3 ^ b 0 * (3 ^ a 0 - 2 ^ a 0)) < 3 ^ (A + b 0) := by
          have hsub : 3 ^ a 0 - 2 ^ a 0 < 3 ^ a 0 := by
            have : 0 < 2 ^ a 0 := Nat.pow_pos (by decide)
            have : 2 ^ a 0 < 3 ^ a 0 := Nat.pow_lt_pow_left (by decide) (by omega)
            omega
          calc 3 ^ a 1 * (3 ^ b 0 * (3 ^ a 0 - 2 ^ a 0))
              < 3 ^ a 1 * (3 ^ b 0 * 3 ^ a 0) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hsub (Nat.pow_pos (by decide)))
                  (Nat.pow_pos (by decide))
            _ = 3 ^ (A + b 0) := by rw [← pow_add, ← pow_add]; congr 1; omega
        have h2_lt : 2 ^ (a 0 + 2 * b 0) * (3 ^ a 1 - 2 ^ a 1) < 3 ^ (A + b 0) := by
          have hsub : 3 ^ a 1 - 2 ^ a 1 < 3 ^ a 1 := by
            have : 0 < 2 ^ a 1 := Nat.pow_pos (by decide)
            have : 2 ^ a 1 < 3 ^ a 1 := Nat.pow_lt_pow_left (by decide) (by omega)
            omega
          calc 2 ^ (a 0 + 2 * b 0) * (3 ^ a 1 - 2 ^ a 1)
              < 2 ^ (a 0 + 2 * b 0) * 3 ^ a 1 :=
                Nat.mul_lt_mul_of_pos_left hsub (Nat.pow_pos (by decide))
            _ ≤ 3 ^ (a 0 + b 0) * 3 ^ a 1 := Nat.mul_le_mul_right _ hle0
            _ = 3 ^ (A + b 0) := by rw [← pow_add]; congr 1; omega
        omega
      have hD_lt : 2 ^ (A + 2 * B) - 3 ^ (A + B) < 2 * 3 ^ (A + b 0) := lt_of_le_of_lt hs0_le hs0_lt
      calc 3 ^ b 1 * (2 ^ (A + 2 * B) - 3 ^ (A + B))
          < 3 ^ b 1 * (2 * 3 ^ (A + b 0)) := Nat.mul_lt_mul_of_pos_left hD_lt (Nat.pow_pos (by decide))
        _ = 2 * (3 ^ (A + b 0) * 3 ^ b 1) := by ring
        _ = 2 * 3 ^ (A + B) := by rw [← pow_add]; congr 2; omega
    · rintro ⟨hb0, hb1⟩
      have hcomp := universal_all_m_product_upper_bound_and_upper_half_plane_kill.2.2 hsys hx
        (by intro j hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption)
      simpa only [show 9 ^ 2 = 81 by decide, show 10 ^ 2 = 100 by decide] using hcomp
  · rintro ⟨x, y, a, b, hsys, hx0, ha0, ha1, hb⟩
    have hEq := universal_m_block_closed_form_and_exact_D_eq_gcd.2.2.1
      (q := 3) (v₀ := 1) (by decide) le_rfl (by decide) (by decide) hsys (by simpa using hx0)
    simp only [sumSeq, blockSigmaA, blockSigmaB, Nat.zero_add, mul_zero, pow_zero, one_mul,
      Nat.add_zero] at hEq
    rcases hb with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;> rw [ha0, ha1, hb0, hb1] at hEq <;>
      exact absurd hEq (by decide)

/-! ## §4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Mandatory Triple Falsification (`0` Non-Standard Assumptions)**:
1. **`3x + 13` primitive `2`-block `{319, 485, 367, 557, 421}`** (`a = [1, 1], b = [1, 2]`):
   verifies ALL 5 cycle steps, BOTH rotated exact `m = 2` closed-form equations at `x_0 = 319` and
   `x_1 = 367`, `Σ_B - Σ_A = 13 = D`, and `D / Nat.gcd Σ_A Σ_B = 13 = c` (proving our `(1, 1, 1, 2)`
   `3x + 1` kill relies sharply on `c = 1`!),
2. **`3x + 295` primitive `2`-block `{1213, 1967, 1549, 2471, 1927, 1519}`** (`a = [1, 1], b = [1, 3]`,
   `A = 2, B = 4 = B₀ + 1`, `3 ^ 5 = 243 < 256 = 2 ^ 8`): lies STRICTLY IN THE `2`-BLOCK UPPER
   HALF-PLANE `B ≥ B₀ + 1`, proving `c = 1` in `universal_all_odd_q_two_block_critical_line_collapse`
   is SHARP!
3. **`3x - 1` replicated `2`-block `{5, 7, 5, 7}`** (`D = 17 = Nat.gcd 51 34`) & **`3x - 115` primitive
   `2`-block `{251, 319, 421, 287, 373}`** (`a = [2, 1], b = [1, 1]`, `D = 115, Σ_A = 183, Σ_B = 68,
   gcd = 1, D / gcd = 115 = c`),
4. **ALL THREE genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)** +
   `5x + 1 {1, 3}` replicated `2`-block (`D = 399, Σ_A = 855, Σ_B = 1254, gcd = 57, D / gcd = 7 ∣ 2 ^ 3 - 1`)! -/
theorem falsification_all_m_two_block_affine_three_x_minus_one_and_five_x_plus_one_triple :
    -- (1) 3x + 13 primitive 2-block {319, 485, 367, 557, 421} (a = [1, 1], b = [1, 2])
    ((3 * 319 + 13 : ℕ) = 2 ^ 1 * 485 ∧ (3 * 485 + 13 : ℕ) = 2 ^ 2 * 367 ∧
      (3 * 367 + 13 : ℕ) = 2 ^ 1 * 557 ∧ (3 * 557 + 13 : ℕ) = 2 ^ 2 * 421 ∧
      (3 * 421 + 13 : ℕ) = 2 ^ 2 * 319 ∧
      (166 - 153 : ℕ) = 13 ∧ (2 ^ 8 - 3 ^ 5 : ℕ) = 13 ∧ Nat.gcd 153 166 = 1 ∧
      (13 * (319 - 13) : ℕ) = 13 * 2 * 153 ∧ (13 * (319 + 13) : ℕ) = 13 * 2 * 166 ∧
      (13 * (367 - 13) : ℕ) = 13 * 2 * 177 ∧ (13 * (367 + 13) : ℕ) = 13 * 2 * 190) ∧
    -- (2) 3x + 295 primitive 2-block in UPPER HALF-PLANE B = B₀ + 1 (a = [1, 1], b = [1, 3])
    ((3 * 1213 + 295 : ℕ) = 2 ^ 1 * 1967 ∧ (3 * 1967 + 295 : ℕ) = 2 ^ 2 * 1549 ∧
      (3 * 1549 + 295 : ℕ) = 2 ^ 1 * 2471 ∧ (3 * 2471 + 295 : ℕ) = 2 ^ 2 * 1927 ∧
      (3 * 1927 + 295 : ℕ) = 2 ^ 2 * 1519 ∧ (3 * 1519 + 295 : ℕ) = 2 ^ 2 * 1213 ∧
      (3 ^ 5 : ℕ) < 2 ^ 8 ∧ (2 ^ 10 - 3 ^ 6 : ℕ) = 295) ∧
    -- (3) 3x - 1 replicated 2-block {5, 7, 5, 7} & 3x - 115 primitive 2-block {251..373}
    (((3 * 5 - 1 : ℕ) = 2 ^ 1 * 7 ∧ (3 * 7 - 1 : ℕ) = 2 ^ 2 * 5 ∧
        (3 ^ 4 - 2 ^ 6 : ℕ) = 17 ∧ (51 - 34 : ℕ) = 17 ∧ Nat.gcd 51 34 = 17 ∧
        (17 * (5 + 1) : ℕ) = 2 * 51 ∧ (17 * (5 - 1) : ℕ) = 2 * 34) ∧
      ((3 * 251 - 115 : ℕ) = 2 ^ 1 * 319 ∧ (3 * 319 - 115 : ℕ) = 2 ^ 1 * 421 ∧
        (3 * 421 - 115 : ℕ) = 2 ^ 2 * 287 ∧ (3 * 287 - 115 : ℕ) = 2 ^ 1 * 373 ∧
        (3 * 373 - 115 : ℕ) = 2 ^ 2 * 251 ∧
        (3 ^ 5 - 2 ^ 7 : ℕ) = 115 ∧ (183 - 68 : ℕ) = 115 ∧ Nat.gcd 183 68 = 1)) ∧
    -- (4) ALL THREE genuine positive 5x + 1 cycles + {1, 3} replicated 2-block exact quotient
    (((5 * 1 + 1 : ℕ) = 2 ^ 1 * 3 ∧ (5 * 3 + 1 : ℕ) = 2 ^ 4 * 1 ∧
        (2 ^ 10 - 5 ^ 4 : ℕ) = 399 ∧ (1254 - 855 : ℕ) = 399 ∧
        Nat.gcd 855 1254 = 57 ∧ (399 / 57 : ℕ) ∣ (2 ^ (4 - 1) - 1 : ℕ)) ∧
      ((5 * 13 + 1 : ℕ) = 2 ^ 1 * 33 ∧ (5 * 33 + 1 : ℕ) = 2 ^ 1 * 83 ∧
        (5 * 83 + 1 : ℕ) = 2 ^ 5 * 13) ∧
      ((5 * 17 + 1 : ℕ) = 2 ^ 1 * 43 ∧ (5 * 43 + 1 : ℕ) = 2 ^ 3 * 27 ∧
        (5 * 27 + 1 : ℕ) = 2 ^ 3 * 17)) := by
  decide

end UniversalAllMBlockTwoShiftClosedFormAndTwoBlockCollapse

end
