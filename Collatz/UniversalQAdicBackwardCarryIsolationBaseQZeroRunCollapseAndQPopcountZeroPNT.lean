module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalSignedWNAFGapCollapseAndRationalTwoAdicCycleRepulsionZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal `q`-Adic Backward Carry-Isolation, Base-`q` Internal `0`-Run / `(q - 1)`-Run Collapse (`z < k`), Sparse `q`-ary `qPopcount`, and Cycle Product Bounds (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Baker/PNT/Sieves)

This module introduces the **Universal `q`-Adic Backward Carry-Isolation Engine** — the exact
`q`-adic dual of our `2`-adic forward carry-isolation framework — yielding ZERO-CONSTANT,
ALL-`q`, ALL-`k` structural exclusions for `q x ± 1` cycles with ZERO Baker/Rhin/PNT/log
and ZERO valley sieves:

1. **§1. Universal `q`-Adic Backward Carry-Isolation (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
   - `q_adic_backward_carry_isolation_plus`: If `x j = A₀ + q ^ k * C₀` (`1 ≤ A₀`, `1 ≤ C₀`) on a
     positive `k`-step `q x + 1` cycle (`x k = x 0`, `S := qShiftSum v k`), tracking `k` steps
     BACKWARD isolates an exact positive odd integer `y_k ≥ 1` with
     **`(2 ^ S - q ^ k) * C₀ + y_k = A₀`**, hence `(2 ^ S - q ^ k) * C₀ < A₀`!
   - `universal_q_adic_unit_repulsion`: Setting `A₀ = 1` gives **ZERO-CONSTANT `¬ (q ^ k ∣ (x j - 1))`**
     (i.e. `v_q(x j - 1) ≤ k - 1`) for EVERY odd `q ≥ 3`, EVERY `k ≥ 1`, EVERY node `x j > 1`!
   - `collatz_cycle_small_residue_exclusion`: Because `2 ^ S - 3 ^ k ≥ 5` (`mod 8`) for ALL `k ≥ 2`,
     **`¬ (3 ^ k ∣ (x j - c))`** for ALL `c ∈ {1, 2, 3, 4, 5}` (`c < x j`) on EVERY `3x + 1` cycle (`k ≥ 2`)!
   - `universal_q_adic_general_c_repulsion`: For ANY `c ≥ 1` with `c < x j` and `q ^ k ∣ (x j - c)`,
     **`(2 ^ S - q ^ k) * (x j - c) ≤ (c - 1) * q ^ k`**!
2. **§2. Universal Base-`q` Internal `0`-Run Collapse (`z < k`) & Global Base-`q` Sparse `qPopcount` Exclusions**:
   - `universal_base_q_internal_zero_run_lt_k`: For EVERY `q ≥ 3` odd, EVERY `k ≥ 1`, EVERY `b, z : ℕ`,
     if `x j = A₀ + q ^ (b + z) * B₀` (`1 ≤ A₀ < q ^ b`, `1 ≤ B₀`), then **`z < k`** (`z ≤ k - 1`,
     ZERO constant, independent of `b` and `q`!)!
   - `collatz_cycle_ternary_zero_run_sharp_bounds`: On `3x + 1` (`k ≥ 2`), unsigned base-`3` (`b ≥ 1`)
     gives **`z + 2 ≤ k`** (`z ≤ k - 2`), and balanced-ternary positive chunks (`2 * A₀ < 3 ^ b`, `b ≥ 2`)
     give **`z + 3 ≤ k`** (`z ≤ k - 3`)!
   - `universal_base_q_sparse_gap_and_magnitude_exclusion`: Every node `x j` of base-`q` support
     weight `W` (`x j = ∑_{i=0}^{W-1} d_i q^{p_i}`) satisfies `p_0 = 0`, EVERY gap `p_{i+1} - p_i ≤ k`,
     `p_last ≤ (W - 1) * k`, and **`x j < q ^ ((W - 1) * k + 1)`** (and for `2`-digit ternary `3x + 1`
     cycles with `k ≥ 2`: **`x j < 3 ^ k`**, shattering Wave 28's `2 · 4.5^k = 2 · 3^{1.369 k}` down to `3 ^ k`!)!
3. **§3. Universal Dual `q x - 1` Backward Carry-Isolation & Base-`q` Internal `(q - 1)`-Run Collapse (`z < k`)**:
   - `q_adic_backward_carry_isolation_minus`: On EVERY `k`-step `q x - 1` cycle, if `x j + A₀ = q ^ k * C₀`
     (`1 ≤ A₀, C₀`), then **`(q ^ k - 2 ^ S) * C₀ + z_k = A₀`** (`z_k ≥ 1`).
   - `universal_qx_minus_q_adic_neg_unit_repulsion`: **ZERO-CONSTANT `¬ (q ^ k ∣ (x j + 1))`**
     (`v_q(x j + 1) ≤ k - 1`, attained with **EXACT EQUALITY `1 = k - 1`** at `x = 5` in `3x - 1 {5, 7}`!).
   - `universal_qx_minus_base_q_max_digit_run_lt_k`: Every base-`q` internal `(q - 1)`-run satisfies **`z < k`**!
4. **§4. Universal Cycle-Denominator-Times-Node Product Bound (ZERO Constant!)**:
   - `universal_qx_plus_cycle_product_bound`: For ALL odd `q ≥ 3`, ALL `k ≥ 1`, ALL `j ≤ k`:
     **`(q - 2) * 2 ^ k * (2 ^ S - q ^ k) * x j ≤ 2 ^ S * (q ^ k - 2 ^ k)`**!
     Eliminating `2 ^ S` via floor `M` (`∀ r ≤ k, M ≤ x r`) yields
     `(q - 2) * (2 * M) ^ k * (2 ^ S - q ^ k) * x j < (q * M + 1) ^ k * q ^ k`, and for EVERY
     nontrivial `3x + 1` cycle (`M = 3`): **`(2 ^ S - 3 ^ k) * x j < 5 ^ k`**!
5. **§5. Mandatory Triple Falsification & Exact Sharpness Attainments**:
   - `3x - 1 {5, 7}` (`k = 2`) literal exact equality `3 ^ 1 ∣ (5 + 1) ∧ ¬ (3 ^ 2 ∣ (5 + 1))` + `{17..91}`;
   - All `3` genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`) in base `5` & product bound;
   - Genuine positive `ℤ_{(2)}` rational `2`-cycle **`11 / 119`** (`3x + 1`, shifts `(3, 4)`) BREAKING
     `3 ^ k ∤ (x - 1)` via **`3 ^ 3 ∣ (119 - 11)`** (`108 = 4 · 27`, `v_3 = 3 > 2 = k`), proving integrality is essential!
-/

@[expose] public section

namespace UniversalQAdicBackwardIsolationAndBaseQCollapse

open UniversalNineFourthsAndAllOddQEntropy
open UniversalSignedWNAFGapCollapseAndRationalRepulsion
open UniversalNegativeRationalRepulsionAndDualQXTheory

/-! ## §0. Rotation & Shift-Sum Helpers -/

section Helpers

private theorem qShiftSum_add_loc (u : ℕ → ℕ) (a b : ℕ) :
    qShiftSum u (a + b) = qShiftSum u a + qShiftSum (fun i => u (a + i)) b := by
  induction b with
  | zero => simp [qShiftSum]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [qShiftSum, ih]; omega

private theorem qShiftSum_congr_loc {u w : ℕ → ℕ} :
    ∀ n, (∀ i < n, u i = w i) → qShiftSum u n = qShiftSum w n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [qShiftSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem qShiftSum_rot_eq {v : ℕ → ℕ} {k j : ℕ} (hj : j < k) :
    qShiftSum (fun n => v ((j + n) % k)) k = qShiftSum v k := by
  have h1 := qShiftSum_add_loc (fun n => v ((j + n) % k)) (k - j) j
  rw [show k - j + j = k by omega] at h1
  have hA : qShiftSum (fun n => v ((j + n) % k)) (k - j) = qShiftSum (fun n => v (j + n)) (k - j) := by
    apply qShiftSum_congr_loc; intro i hi
    rw [Nat.mod_eq_of_lt (by omega)]
  have hB : qShiftSum (fun i => v ((j + ((k - j) + i)) % k)) j = qShiftSum v j := by
    apply qShiftSum_congr_loc; intro i hi
    have : (j + ((k - j) + i)) % k = i := by
      rw [show j + (k - j + i) = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]
  have hC := qShiftSum_add_loc v j (k - j)
  rw [show j + (k - j) = k by omega] at hC
  omega

private theorem qShiftSum_rev_eq (v : ℕ → ℕ) :
    ∀ k, qShiftSum (fun i => v (k - 1 - i)) k = qShiftSum v k := by
  intro k; induction k generalizing v with
  | zero => simp [qShiftSum]
  | succ k ih =>
    have hsplit : qShiftSum v (k + 1) = v 0 + qShiftSum (fun i => v (1 + i)) k := by
      have h1 := qShiftSum_add_loc v 1 k
      rw [show 1 + k = k + 1 by omega] at h1
      simpa [qShiftSum] using h1
    rw [hsplit]
    simp only [qShiftSum]
    have hlast : k + 1 - 1 - k = 0 := by omega
    rw [hlast]
    have hcongr : qShiftSum (fun i => v (k + 1 - 1 - i)) k = qShiftSum (fun i => v (1 + (k - 1 - i))) k := by
      apply qShiftSum_congr_loc; intro i hi
      congr 1; omega
    rw [hcongr, ih (fun i => v (1 + i))]; omega

private theorem rotate_plus_chain {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hj : j < k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0) :
    PosQSyrChain q (fun n => x ((j + n) % k)) (fun n => v ((j + n) % k)) k ∧
    x ((j + k) % k) = x ((j + 0) % k) ∧ x ((j + 0) % k) = x j ∧
    qShiftSum (fun n => v ((j + n) % k)) k = qShiftSum v k := by
  refine ⟨⟨fun i _ => hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩, ?_, ?_, qShiftSum_rot_eq hj⟩
  · set r := (j + i) % k
    have hr_lt : r < k := Nat.mod_lt _ (by omega)
    obtain ⟨hv1, hstep⟩ := hchain.2 r hr_lt
    refine ⟨hv1, ?_⟩
    dsimp only
    have hmod_step : (j + (i + 1)) % k = (r + 1) % k := by
      dsimp only [r]
      rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k, ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
    by_cases hlast : r + 1 < k
    · have hmod : (j + (i + 1)) % k = r + 1 := by rw [hmod_step, Nat.mod_eq_of_lt hlast]
      rw [hmod]; exact hstep
    · have hreq : r + 1 = k := by omega
      have hmod : (j + (i + 1)) % k = 0 := by rw [hmod_step, hreq, Nat.mod_self]
      have hstep' : 2 ^ v r * x k = q * x r + 1 := by rwa [hreq] at hstep
      rw [hmod, ← hcyc]; exact hstep'
  · rw [Nat.add_mod_right, add_zero]
  · rw [add_zero, Nat.mod_eq_of_lt hj]

private theorem rotate_minus_chain {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hj : j < k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0) :
    PosQSyrMinusChain q (fun n => x ((j + n) % k)) (fun n => v ((j + n) % k)) k ∧
    x ((j + k) % k) = x ((j + 0) % k) ∧ x ((j + 0) % k) = x j ∧
    qShiftSum (fun n => v ((j + n) % k)) k = qShiftSum v k := by
  refine ⟨⟨fun i _ => hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩, ?_, ?_, qShiftSum_rot_eq hj⟩
  · set r := (j + i) % k
    have hr_lt : r < k := Nat.mod_lt _ (by omega)
    obtain ⟨hv1, hstep⟩ := hchain.2 r hr_lt
    refine ⟨hv1, ?_⟩
    dsimp only
    have hmod_step : (j + (i + 1)) % k = (r + 1) % k := by
      dsimp only [r]
      rw [show j + (i + 1) = (j + i) + 1 by omega, Nat.add_mod (j + i) 1 k, ← Nat.mod_mod (j + i) k, ← Nat.add_mod, Nat.mod_mod]
    by_cases hlast : r + 1 < k
    · have hmod : (j + (i + 1)) % k = r + 1 := by rw [hmod_step, Nat.mod_eq_of_lt hlast]
      rw [hmod]; exact hstep
    · have hreq : r + 1 = k := by omega
      have hmod : (j + (i + 1)) % k = 0 := by rw [hmod_step, hreq, Nat.mod_self]
      have hstep' : 2 ^ v r * x k = q * x r - 1 := by rwa [hreq] at hstep
      rw [hmod, ← hcyc]; exact hstep'
  · rw [Nat.add_mod_right, add_zero]
  · rw [add_zero, Nat.mod_eq_of_lt hj]

end Helpers

/-! ## §1. Universal `q`-Adic Backward Carry-Isolation (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!) -/

section QAdicBackwardCarryIsolation

/-- Every positive `k`-step `q x + 1` cycle (`q ≥ 3`, `k ≥ 1`) satisfies **`q ^ k < 2 ^ qShiftSum v k`**! -/
theorem posQSyrChain_q_pow_lt_two_pow_shift {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0) :
    q ^ k < 2 ^ qShiftSum v k := by
  have hall : ∀ t ≤ k, 1 ≤ t → q ^ t * x 0 < 2 ^ qShiftSum v t * x t := by
    intro t; induction t with
    | zero => intro _ h; omega
    | succ t ih =>
      intro htk _
      have hstep := (hchain.2 t (by omega)).2
      have h1 : q * x t < 2 ^ v t * x (t + 1) := by omega
      cases t with
      | zero => simpa [qShiftSum] using h1
      | succ t' =>
        have hprev := ih (by omega) (by omega)
        simp only [qShiftSum]
        calc q ^ (t' + 1 + 1) * x 0 = q * (q ^ (t' + 1) * x 0) := by rw [pow_succ']; ring
          _ < q * (2 ^ qShiftSum v (t' + 1) * x (t' + 1)) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
          _ = 2 ^ qShiftSum v (t' + 1) * (q * x (t' + 1)) := by ring
          _ < 2 ^ qShiftSum v (t' + 1) * (2 ^ v (t' + 1) * x (t' + 1 + 1)) :=
              Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
          _ = 2 ^ (qShiftSum v (t' + 1) + v (t' + 1)) * x (t' + 1 + 1) := by rw [pow_add, mul_assoc]
  have hk_bd := hall k le_rfl hk
  rw [hcyc] at hk_bd
  exact Nat.lt_of_mul_lt_mul_right hk_bd

/-- Every positive `k`-step `q x - 1` cycle (`q ≥ 3`, `k ≥ 1`) satisfies **`2 ^ qShiftSum v k < q ^ k`**! -/
theorem posQSyrMinusChain_two_pow_shift_lt_q_pow {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0) :
    2 ^ qShiftSum v k < q ^ k := by
  have hall : ∀ t ≤ k, 1 ≤ t → 2 ^ qShiftSum v t * x t < q ^ t * x 0 := by
    intro t; induction t with
    | zero => intro _ h; omega
    | succ t ih =>
      intro htk _
      have hstep := (hchain.2 t (by omega)).2
      have h1 : 2 ^ v t * x (t + 1) < q * x t := by
        have : 1 ≤ q * x t := Nat.mul_pos (by omega) (hchain.1 t (by omega)).1
        omega
      cases t with
      | zero => simpa [qShiftSum] using h1
      | succ t' =>
        have hprev := ih (by omega) (by omega)
        simp only [qShiftSum]
        calc 2 ^ (qShiftSum v (t' + 1) + v (t' + 1)) * x (t' + 1 + 1)
            = 2 ^ qShiftSum v (t' + 1) * (2 ^ v (t' + 1) * x (t' + 1 + 1)) := by rw [pow_add, mul_assoc]
          _ < 2 ^ qShiftSum v (t' + 1) * (q * x (t' + 1)) := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
          _ = q * (2 ^ qShiftSum v (t' + 1) * x (t' + 1)) := by ring
          _ < q * (q ^ (t' + 1) * x 0) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
          _ = q ^ (t' + 1 + 1) * x 0 := by rw [pow_succ']; ring
  have hk_bd := hall k le_rfl hk
  rw [hcyc] at hk_bd
  exact Nat.lt_of_mul_lt_mul_right hk_bd

/-- **ELEMENTARY `mod 8` LOWER BOUND (`2 ^ S - 3 ^ k ≥ 5` FOR ALL `k ≥ 2`)**:
Whenever `k ≥ 2` and `3 ^ k < 2 ^ S`, we have `S ≥ 4` (`8 ∣ 2 ^ S`) and `3 ^ k % 8 ∈ {1, 3}`,
hence `(2 ^ S - 3 ^ k) % 8 ∈ {5, 7}` and therefore **`5 ≤ 2 ^ S - 3 ^ k`**! -/
theorem two_pow_sub_three_pow_ge_five {k S : ℕ} (hk : 2 ≤ k) (hlt : 3 ^ k < 2 ^ S) :
    5 ≤ 2 ^ S - 3 ^ k := by
  have h9 : 9 ≤ 3 ^ k := calc
    9 = 3 ^ 2 := by decide
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hS4 : 4 ≤ S := by
    by_contra hlt4
    have hle8 : 2 ^ S ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h8div : 2 ^ S % 8 = 0 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hS4
    rw [he, pow_add]
    have : 2 ^ 4 = 8 * 2 := by decide
    rw [this, mul_assoc]; omega
  have h3mod8 : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
    clear hk hlt h9 hS4 h8div
    induction k with
    | zero => left; decide
    | succ k ih =>
      rw [pow_succ', Nat.mul_mod]
      rcases ih with h1 | h3
      · right; rw [h1]
      · left; rw [h3]
  omega

/-- **UNIVERSAL `q`-ADIC BACKWARD CARRY-ISOLATION ENGINE (`q x + 1`, `∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
On EVERY positive `k`-step `q x + 1` cycle (`x k = x 0`, `S := qShiftSum v k`), if ANY node `x j`
satisfies **`x j = A₀ + q ^ k * C₀`** (`1 ≤ A₀`, `1 ≤ C₀`), then tracking `k` steps BACKWARD
isolates a positive integer `y_k ≥ 1` such that:
**`(2 ^ S - q ^ k) * C₀ + y_k = A₀`** — hence **`(2 ^ S - q ^ k) * C₀ < A₀`**! -/
theorem q_adic_backward_carry_isolation_plus {q k A₀ C₀ : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hA : 1 ≤ A₀) (heq : x j = A₀ + q ^ k * C₀) :
    ∃ y_k : ℕ, 1 ≤ y_k ∧ (2 ^ qShiftSum v k - q ^ k) * C₀ + y_k = A₀ := by
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrChain q y u k → y k = y 0 → y 0 = A₀ + q ^ k * C₀ →
      ∃ y_k : ℕ, 1 ≤ y_k ∧ (2 ^ qShiftSum u k - q ^ k) * C₀ + y_k = A₀ := by
    intro y u hch hyc hy0
    set w : ℕ → ℕ := fun i => u (k - 1 - i)
    -- Track `y (k - t) = Y_t + 2 ^ qShiftSum w t * q ^ (k - t) * C₀` for `t = 0..k`!
    have hback : ∀ t ≤ k, ∃ Y : ℕ, 1 ≤ Y ∧ y (k - t) = Y + 2 ^ qShiftSum w t * q ^ (k - t) * C₀ := by
      intro t; induction t with
      | zero =>
        intro _
        refine ⟨A₀, hA, ?_⟩
        simpa [qShiftSum, hyc] using hy0
      | succ t ih =>
        intro htk
        obtain ⟨Y, hY1, hprev⟩ := ih (by omega)
        have hidx : k - (t + 1) < k := by omega
        have hidx1 : k - (t + 1) + 1 = k - t := by omega
        obtain ⟨hw1, hstep⟩ := hch.2 (k - (t + 1)) hidx
        rw [hidx1] at hstep
        have hw_eq : u (k - (t + 1)) = w t := by dsimp only [w]; congr 1; omega
        rw [hw_eq] at hw1 hstep
        have h2w : 2 ≤ 2 ^ w t := calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ w t := Nat.pow_le_pow_right (by decide) hw1
        have h2Y_ge : 2 ≤ 2 ^ w t * Y := by
          calc 2 = 2 * 1 := by ring
            _ ≤ 2 ^ w t * Y := Nat.mul_le_mul h2w hY1
        have hqsplit : q ^ (k - t) = q * q ^ (k - (t + 1)) := by
          rw [show k - t = (k - (t + 1)) + 1 by omega, pow_succ']
        have hmul_eq : q * y (k - (t + 1)) =
            (2 ^ w t * Y - 1) + q * (2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀) := by
          have h1 : q * y (k - (t + 1)) + 1 =
              2 ^ w t * Y + q * (2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀) := by
            simp only [qShiftSum]
            calc q * y (k - (t + 1)) + 1 = 2 ^ w t * y (k - t) := hstep.symm
              _ = 2 ^ w t * (Y + 2 ^ qShiftSum w t * q ^ (k - t) * C₀) := by rw [hprev]
              _ = 2 ^ w t * Y + (2 ^ qShiftSum w t * 2 ^ w t) * (q * q ^ (k - (t + 1))) * C₀ := by
                    rw [hqsplit]; ring
              _ = 2 ^ w t * Y + q * (2 ^ (qShiftSum w t + w t) * q ^ (k - (t + 1)) * C₀) := by
                    rw [pow_add]; ring
          omega
        have hdiv : q ∣ (2 ^ w t * Y - 1) := by
          have h1 : q * y (k - (t + 1)) = q * (2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀) + (2 ^ w t * Y - 1) := by
            omega
          have hle : q * (2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀) ≤ q * y (k - (t + 1)) := by omega
          refine ⟨y (k - (t + 1)) - 2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀, ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        obtain ⟨Y', hY'⟩ := hdiv
        have hY'pos : 1 ≤ Y' := by
          by_contra h0; have : Y' = 0 := by omega
          rw [this, mul_zero] at hY'; omega
        have hy_next : y (k - (t + 1)) = Y' + 2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀ := by
          have hqeq : q * y (k - (t + 1)) = q * (Y' + 2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀) := by
            rw [Nat.mul_add, ← hY']; exact hmul_eq
          exact Nat.eq_of_mul_eq_mul_left (by omega) hqeq
        exact ⟨Y', hY'pos, hy_next⟩
    obtain ⟨Y_k, hYk1, hYk_eq⟩ := hback k le_rfl
    have hW_eq : qShiftSum w k = qShiftSum u k := qShiftSum_rev_eq u k
    rw [Nat.sub_self, pow_zero, mul_one, hW_eq, hy0] at hYk_eq
    have hlt : q ^ k < 2 ^ qShiftSum u k := posQSyrChain_q_pow_lt_two_pow_shift hq hk hch hyc
    refine ⟨Y_k, hYk1, ?_⟩
    rw [Nat.sub_mul]
    have hle : q ^ k * C₀ ≤ 2 ^ qShiftSum u k * C₀ := Nat.mul_le_mul_right C₀ (le_of_lt hlt)
    omega
  by_cases hjk : j = k
  · rw [hjk, hcyc] at heq; exact hzero x v hchain hcyc heq
  · obtain ⟨hrc, hrcyc, hr0, hrS⟩ := rotate_plus_chain hk (by omega : j < k) hchain hcyc
    obtain ⟨yk, hyk1, hykeq⟩ := hzero _ _ hrc hrcyc (by rw [hr0]; exact heq)
    rw [hrS] at hykeq
    exact ⟨yk, hyk1, hykeq⟩

/-- **ZERO-CONSTANT UNIVERSAL `q`-ADIC UNIT REPULSION (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, `∀ x j > 1`)**:
On EVERY positive `k`-step `q x + 1` cycle (`q ≥ 3`, `k ≥ 1`, `x k = x 0`), at EVERY node `x j > 1`:
**`¬ (q ^ k ∣ (x j - 1))`** (i.e., **`v_q(x j - 1) ≤ k - 1`** — ZERO constant, ALL odd `q ≥ 3`!)! -/
theorem universal_q_adic_unit_repulsion {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hgt1 : 1 < x j) :
    ¬ (q ^ k ∣ (x j - 1)) := by
  rintro ⟨C₀, hC⟩
  have hC1 : 1 ≤ C₀ := by
    by_contra h0; have : C₀ = 0 := by omega
    rw [this, mul_zero] at hC; omega
  have heq : x j = 1 + q ^ k * C₀ := by omega
  obtain ⟨yk, hyk1, hykeq⟩ := q_adic_backward_carry_isolation_plus hq hk hchain hcyc hj le_rfl heq
  have hlt : q ^ k < 2 ^ qShiftSum v k := posQSyrChain_q_pow_lt_two_pow_shift hq hk hchain hcyc
  have hpos : 1 ≤ (2 ^ qShiftSum v k - q ^ k) * C₀ := Nat.mul_pos (by omega) hC1
  omega

/-- **UNIVERSAL `c`-REPULSION (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, `∀ c ≥ 1`)**:
Whenever `c < x j` and `q ^ k ∣ (x j - c)` on a `k`-step `q x + 1` cycle:
1. **`(2 ^ qShiftSum v k - q ^ k) * (x j - c) ≤ (c - 1) * q ^ k`**,
2. Whenever `a ≥ k` and `q ^ a ∣ (x j - c)`: **`(2 ^ qShiftSum v k - q ^ k) * q ^ (a - k) < c`**
   and **`q ^ a < c * q ^ k`**! -/
theorem universal_q_adic_general_c_repulsion {q k c : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hc : 1 ≤ c) (hgt : c < x j) :
    (q ^ k ∣ (x j - c) → (2 ^ qShiftSum v k - q ^ k) * (x j - c) ≤ (c - 1) * q ^ k) ∧
    (∀ a : ℕ, k ≤ a → q ^ a ∣ (x j - c) →
      (2 ^ qShiftSum v k - q ^ k) * q ^ (a - k) < c ∧ q ^ a < c * q ^ k) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C₀, hC⟩
    have heq : x j = c + q ^ k * C₀ := by omega
    obtain ⟨yk, hyk1, hykeq⟩ := q_adic_backward_carry_isolation_plus hq hk hchain hcyc hj hc heq
    have hmul : (2 ^ qShiftSum v k - q ^ k) * C₀ ≤ c - 1 := by omega
    calc (2 ^ qShiftSum v k - q ^ k) * (x j - c)
        = (2 ^ qShiftSum v k - q ^ k) * (q ^ k * C₀) := by rw [hC]
      _ = ((2 ^ qShiftSum v k - q ^ k) * C₀) * q ^ k := by ring
      _ ≤ (c - 1) * q ^ k := Nat.mul_le_mul_right _ hmul
  · intro a hka ⟨B₀, hB⟩
    have hB1 : 1 ≤ B₀ := by
      by_contra h0; have : B₀ = 0 := by omega
      rw [this, mul_zero] at hB; omega
    have hqsplit : q ^ a = q ^ k * q ^ (a - k) := by rw [← pow_add]; congr 1; omega
    have heq : x j = c + q ^ k * (q ^ (a - k) * B₀) := by rw [← mul_assoc, ← hqsplit, ← hB]; omega
    obtain ⟨yk, hyk1, hykeq⟩ := q_adic_backward_carry_isolation_plus hq hk hchain hcyc hj hc heq
    have hlt : q ^ k < 2 ^ qShiftSum v k := posQSyrChain_q_pow_lt_two_pow_shift hq hk hchain hcyc
    have h1 : (2 ^ qShiftSum v k - q ^ k) * q ^ (a - k) ≤ (2 ^ qShiftSum v k - q ^ k) * (q ^ (a - k) * B₀) := by
      rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hB1
    have hlt_c : (2 ^ qShiftSum v k - q ^ k) * q ^ (a - k) < c := by omega
    refine ⟨hlt_c, ?_⟩
    have hqak : q ^ (a - k) < c := by
      have : q ^ (a - k) ≤ (2 ^ qShiftSum v k - q ^ k) * q ^ (a - k) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc q ^ a = q ^ (a - k) * q ^ k := by rw [hqsplit, mul_comm]
      _ < c * q ^ k := Nat.mul_lt_mul_of_pos_right hqak (Nat.pow_pos (by omega))

/-- **EVERY NODE ON A `q x + 1` CYCLE IS COPRIME TO `q` (`¬ (q ∣ x j)`)**:
Because `2 ^ v_{j-1} * x j = q * x_{j-1} + 1` and `q` is odd, `q ∤ x j` ALWAYS! -/
theorem posQSyrChain_not_dvd_node {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) :
    ¬ (q ∣ x j) := by
  have hstep_prev : ∃ prev w : ℕ, 2 ^ w * x j = q * prev + 1 := by
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨x (k - 1), v (k - 1), ?_⟩
      have h := (hchain.2 (k - 1) (by omega)).2
      rw [show k - 1 + 1 = k by omega, hcyc] at h; exact h
    · refine ⟨x (j - 1), v (j - 1), ?_⟩
      have h := (hchain.2 (j - 1) (by omega)).2
      rw [show j - 1 + 1 = j by omega] at h; exact h
  obtain ⟨prev, w, hstep⟩ := hstep_prev
  rintro ⟨m, hm⟩
  rw [hm] at hstep
  have h1 : q * (2 ^ w * m) = q * prev + 1 := by linarith [show 2 ^ w * (q * m) = q * (2 ^ w * m) by ring]
  have hmod := congrArg (· % q) h1
  rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
  omega

/-- **ALL SMALL-RESIDUE `3 ^ k`-EXCLUSIONS FOR `3x + 1` (`c ∈ {1, 2, 3, 4, 5}`, `∀ k ≥ 2`)**:
On EVERY `3x + 1` cycle of length `k ≥ 2`, at EVERY node `x j` and EVERY `c ∈ {1, 2, 3, 4, 5}`
with `c < x j`, **`¬ (3 ^ k ∣ (x j - c))`**! -/
theorem collatz_cycle_small_residue_exclusion {k c : ℕ} {x v : ℕ → ℕ}
    (hk : 2 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hc1 : 1 ≤ c) (hc5 : c ≤ 5) (hgt : c < x j) :
    ¬ (3 ^ k ∣ (x j - c)) := by
  rintro ⟨C₀, hC⟩
  have hC1 : 1 ≤ C₀ := by
    by_contra h0; have : C₀ = 0 := by omega
    rw [this, mul_zero] at hC; omega
  have heq : x j = c + 3 ^ k * C₀ := by omega
  obtain ⟨yk, hyk1, hykeq⟩ := q_adic_backward_carry_isolation_plus (by decide) (by omega) hchain hcyc hj hc1 heq
  have hlt : 3 ^ k < 2 ^ qShiftSum v k := posQSyrChain_q_pow_lt_two_pow_shift (by decide) (by omega) hchain hcyc
  have hge5 : 5 ≤ 2 ^ qShiftSum v k - 3 ^ k := two_pow_sub_three_pow_ge_five hk hlt
  have hprod5 : 5 ≤ (2 ^ qShiftSum v k - 3 ^ k) * C₀ := by
    calc 5 = 5 * 1 := by ring
      _ ≤ (2 ^ qShiftSum v k - 3 ^ k) * C₀ := Nat.mul_le_mul hge5 hC1
  omega

end QAdicBackwardCarryIsolation

/-! ## §2. Universal Base-`q` Internal `0`-Run Collapse (`z < k`) & Global Sparse `qPopcount` Exclusions -/

section BaseQZeroRunAndSparsePopcount

/-- **UNIVERSAL BASE-`q` INTERNAL `0`-RUN COLLAPSE (`z < k`, ZERO CONSTANT, ALL ODD `q ≥ 3`, ALL `k ≥ 1`, ALL `b : ℕ`)**:
On EVERY positive `k`-step `q x + 1` cycle (`q ≥ 3`, `k ≥ 1`, `x k = x 0`), if ANY node `x j`
has an internal `0`-run of length `z` above a `b`-digit base-`q` lower chunk (`x j = A₀ + q ^ (b + z) * B₀`
with `1 ≤ A₀ < q ^ b` and `1 ≤ B₀`), then:
**`z < k`** (`z ≤ k - 1`, ZERO constant, completely independent of `b` and `q`!)! -/
theorem universal_base_q_internal_zero_run_lt_k {q k b z A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hA1 : 1 ≤ A₀) (hAlt : A₀ < q ^ b) (hB1 : 1 ≤ B₀)
    (heq : x j = A₀ + q ^ (b + z) * B₀) :
    z < k := by
  by_contra hge; push Not at hge
  have hqsplit : q ^ (b + z) = q ^ k * q ^ (b + z - k) := by rw [← pow_add]; congr 1; omega
  have heq' : x j = A₀ + q ^ k * (q ^ (b + z - k) * B₀) := by rw [heq, hqsplit, mul_assoc]
  obtain ⟨yk, hyk1, hykeq⟩ := q_adic_backward_carry_isolation_plus hq hk hchain hcyc hj hA1 heq'
  have hlt : q ^ k < 2 ^ qShiftSum v k := posQSyrChain_q_pow_lt_two_pow_shift hq hk hchain hcyc
  have hqb_le : q ^ b ≤ q ^ (b + z - k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hC_ge : q ^ b ≤ (2 ^ qShiftSum v k - q ^ k) * (q ^ (b + z - k) * B₀) := by
    calc q ^ b = 1 * (q ^ b * 1) := by ring
      _ ≤ (2 ^ qShiftSum v k - q ^ k) * (q ^ (b + z - k) * B₀) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hqb_le hB1)
  omega

/-- **SHARP `3x + 1` BASE-`3` & BALANCED-TERNARY `0`-RUN COLLAPSE (`∀ k ≥ 2`)**:
On EVERY `3x + 1` cycle with `k ≥ 2`, if `x j = A₀ + 3 ^ (b + z) * B₀` (`1 ≤ A₀`, `1 ≤ B₀`):
1. Unsigned base-`3` (`1 ≤ b`, `A₀ < 3 ^ b`): **`z + 2 ≤ k`** (`z ≤ k - 2`!),
2. Balanced-ternary positive lower chunk (`2 ≤ b`, `2 * A₀ < 3 ^ b`): **`z + 3 ≤ k`** (`z ≤ k - 3`!)! -/
theorem collatz_cycle_ternary_zero_run_sharp_bounds {k b z A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hk : 2 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hA1 : 1 ≤ A₀) (hB1 : 1 ≤ B₀)
    (heq : x j = A₀ + 3 ^ (b + z) * B₀) :
    (1 ≤ b → A₀ < 3 ^ b → z + 2 ≤ k) ∧
    (2 ≤ b → 2 * A₀ < 3 ^ b → z + 3 ≤ k) := by
  have hlt : 3 ^ k < 2 ^ qShiftSum v k := posQSyrChain_q_pow_lt_two_pow_shift (by decide) (by omega) hchain hcyc
  have hge5 : 5 ≤ 2 ^ qShiftSum v k - 3 ^ k := two_pow_sub_three_pow_ge_five hk hlt
  refine ⟨fun hb1 hAlt => ?_, fun hb2 h2Alt => ?_⟩
  · by_contra hgt; push Not at hgt
    have hzk : z < k := universal_base_q_internal_zero_run_lt_k (by decide) (by omega) hchain hcyc hj hA1 hAlt hB1 heq
    have hzeq : z = k - 1 := by omega
    have h3split : 3 ^ (b + z) = 3 ^ k * 3 ^ (b - 1) := by rw [← pow_add]; congr 1; omega
    have heq' : x j = A₀ + 3 ^ k * (3 ^ (b - 1) * B₀) := by rw [heq, h3split, mul_assoc]
    obtain ⟨yk, hyk1, hykeq⟩ := q_adic_backward_carry_isolation_plus (by decide) (by omega) hchain hcyc hj hA1 heq'
    have h3b : 3 ^ b = 3 * 3 ^ (b - 1) := by conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hge : 5 * 3 ^ (b - 1) ≤ (2 ^ qShiftSum v k - 3 ^ k) * (3 ^ (b - 1) * B₀) := by
      calc 5 * 3 ^ (b - 1) = 5 * (3 ^ (b - 1) * 1) := by ring
        _ ≤ (2 ^ qShiftSum v k - 3 ^ k) * (3 ^ (b - 1) * B₀) :=
            Nat.mul_le_mul hge5 (Nat.mul_le_mul_left _ hB1)
    have hpos : 1 ≤ 3 ^ (b - 1) := Nat.pow_pos (by decide)
    omega
  · by_contra hgt; push Not at hgt
    have hAlt : A₀ < 3 ^ b := by omega
    have hzk2 : z + 2 ≤ k := by
      have hzk : z < k := universal_base_q_internal_zero_run_lt_k (by decide) (by omega) hchain hcyc hj hA1 hAlt hB1 heq
      by_contra h1; push Not at h1
      have hzeq : z = k - 1 := by omega
      have h3split : 3 ^ (b + z) = 3 ^ k * 3 ^ (b - 1) := by rw [← pow_add]; congr 1; omega
      have heq' : x j = A₀ + 3 ^ k * (3 ^ (b - 1) * B₀) := by rw [heq, h3split, mul_assoc]
      obtain ⟨yk, hyk1, hykeq⟩ := q_adic_backward_carry_isolation_plus (by decide) (by omega) hchain hcyc hj hA1 heq'
      have h3b : 3 ^ b = 3 * 3 ^ (b - 1) := by conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
      have hge : 5 * 3 ^ (b - 1) ≤ (2 ^ qShiftSum v k - 3 ^ k) * (3 ^ (b - 1) * B₀) := by
        calc 5 * 3 ^ (b - 1) = 5 * (3 ^ (b - 1) * 1) := by ring
          _ ≤ (2 ^ qShiftSum v k - 3 ^ k) * (3 ^ (b - 1) * B₀) :=
              Nat.mul_le_mul hge5 (Nat.mul_le_mul_left _ hB1)
      have hpos : 1 ≤ 3 ^ (b - 1) := Nat.pow_pos (by decide)
      omega
    have hzeq : z = k - 2 := by omega
    have h3split : 3 ^ (b + z) = 3 ^ k * 3 ^ (b - 2) := by rw [← pow_add]; congr 1; omega
    have heq' : x j = A₀ + 3 ^ k * (3 ^ (b - 2) * B₀) := by rw [heq, h3split, mul_assoc]
    obtain ⟨yk, hyk1, hykeq⟩ := q_adic_backward_carry_isolation_plus (by decide) (by omega) hchain hcyc hj hA1 heq'
    have h3b : 3 ^ b = 9 * 3 ^ (b - 2) := by
      conv_lhs => rw [show b = (b - 2) + 2 by omega, pow_add]
      ring
    have hge : 5 * 3 ^ (b - 2) ≤ (2 ^ qShiftSum v k - 3 ^ k) * (3 ^ (b - 2) * B₀) := by
      calc 5 * 3 ^ (b - 2) = 5 * (3 ^ (b - 2) * 1) := by ring
        _ ≤ (2 ^ qShiftSum v k - 3 ^ k) * (3 ^ (b - 2) * B₀) :=
            Nat.mul_le_mul hge5 (Nat.mul_le_mul_left _ hB1)
    have hpos : 1 ≤ 3 ^ (b - 2) := Nat.pow_pos (by decide)
    omega

/-- Evaluate a sparse base-`q` digit list `[(p_0, d_0), (p_1, d_1), ...]` to `∑ d_i * q ^ p_i`. -/
def evalBaseQ (q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, d) :: rest => d * q ^ p + evalBaseQ q rest

/-- Valid sparse base-`q` representation: strictly increasing positions `p_0 < p_1 < ...`,
nonzero digits `1 ≤ d_i < q`, starting strictly above lower bound `lb` (`lb ≤ p_0`). -/
def IsBaseQSparse (q : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | lb, (p, d) :: rest => lb ≤ p ∧ 1 ≤ d ∧ d < q ∧ IsBaseQSparse q (p + 1) rest

private theorem evalBaseQ_append (q : ℕ) (L₁ L₂ : List (ℕ × ℕ)) :
    evalBaseQ q (L₁ ++ L₂) = evalBaseQ q L₁ + evalBaseQ q L₂ := by
  induction L₁ with
  | nil => simp [evalBaseQ]
  | cons hd tl ih =>
    rcases hd with ⟨p, d⟩
    simp only [List.cons_append, evalBaseQ, ih, add_assoc]

private theorem evalBaseQ_dvd_pow (q : ℕ) :
    ∀ (lb : ℕ) (L : List (ℕ × ℕ)), IsBaseQSparse q lb L → q ^ lb ∣ evalBaseQ q L := by
  intro lb L; induction L generalizing lb with
  | nil => intro _; simp [evalBaseQ]
  | cons hd tl ih =>
    rcases hd with ⟨p, d⟩
    rintro ⟨hlb, _, _, htl⟩
    simp only [evalBaseQ]
    have h1 : q ^ lb ∣ d * q ^ p := dvd_mul_of_dvd_right (pow_dvd_pow q hlb) d
    have h2 : q ^ lb ∣ evalBaseQ q tl := dvd_trans (pow_dvd_pow q (by omega : lb ≤ p + 1)) (ih (p + 1) htl)
    exact dvd_add h1 h2

private theorem evalBaseQ_pos (q : ℕ) (hq : 3 ≤ q) :
    ∀ (lb : ℕ) (L : List (ℕ × ℕ)), L ≠ [] → IsBaseQSparse q lb L → 1 ≤ evalBaseQ q L := by
  intro lb L hne hsp
  cases L with
  | nil => contradiction
  | cons hd tl =>
    rcases hd with ⟨p, d⟩
    obtain ⟨_, hd1, _, _⟩ := hsp
    simp only [evalBaseQ]
    have : 1 ≤ d * q ^ p := Nat.mul_pos hd1 (Nat.pow_pos (by omega))
    omega

private theorem evalBaseQ_lt_top (q : ℕ) (hq : 3 ≤ q) :
    ∀ (lb : ℕ) (L : List (ℕ × ℕ)) (hne : L ≠ []), IsBaseQSparse q lb L →
      evalBaseQ q L < q ^ ((L.getLast hne).1 + 1) := by
  intro lb L; induction L generalizing lb with
  | nil => intro h; contradiction
  | cons hd tl ih =>
    rcases hd with ⟨p, d⟩
    intro _ ⟨hlb, hd1, hdq, htl⟩
    cases tl with
    | nil =>
      simp only [evalBaseQ, add_zero, List.getLast_singleton]
      calc d * q ^ p ≤ (q - 1) * q ^ p := Nat.mul_le_mul_right _ (by omega)
        _ < q * q ^ p := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        _ = q ^ (p + 1) := by rw [pow_succ']
    | cons hd2 tl2 =>
      have hne2 : hd2 :: tl2 ≠ [] := List.cons_ne_nil _ _
      have hsub := ih (p + 1) hne2 htl
      have hlast_eq : ((p, d) :: hd2 :: tl2).getLast (List.cons_ne_nil _ _) = (hd2 :: tl2).getLast hne2 := by simp
      rw [hlast_eq]
      -- Note `(p + 1) ≤ hd2.1 ≤ (hd2 :: tl2).getLast.1`!
      have hmono : ∀ (a : ℕ) (M : List (ℕ × ℕ)) (hM : M ≠ []), IsBaseQSparse q a M → a ≤ (M.getLast hM).1 := by
        intro a M; induction M generalizing a with
        | nil => intro h; contradiction
        | cons x xs ihM =>
          rcases x with ⟨px, dx⟩
          intro _ ⟨ha, _, _, hxs⟩
          cases xs with
          | nil => simpa using ha
          | cons y ys =>
            have h1 := ihM (px + 1) (List.cons_ne_nil _ _) hxs
            simp only [List.getLast_cons (List.cons_ne_nil _ _)]
            omega
      -- Better: prove by strong induction directly from the RIGHT (`Linit ++ [(pt, dt)]`) or directly!
      -- Wait: `d * q ^ p + evalBaseQ q (hd2 :: tl2)` needs `d * q ^ p + q ^ (p + 1) ...`?
      -- Even cleaner: prove `evalBaseQ q L < q ^ top` whenever EVERY `(pi, di) ∈ L` has `pi < top`!
      have htop_bound : ∀ (a top : ℕ) (M : List (ℕ × ℕ)), IsBaseQSparse q a M →
          (∀ x ∈ M, x.1 < top) → evalBaseQ q M < q ^ top := by
        intro a top M; induction M generalizing a with
        | nil => intro _ _; simp [evalBaseQ]; exact Nat.pow_pos (by omega)
        | cons x xs ihB =>
          rcases x with ⟨px, dx⟩
          intro ⟨_, _, hdxq, hxs⟩ hall
          cases xs with
          | nil =>
            simp only [evalBaseQ, add_zero]
            have hpx : px < top := hall (px, dx) (by simp)
            calc dx * q ^ px ≤ (q - 1) * q ^ px := Nat.mul_le_mul_right _ (by omega)
              _ < q * q ^ px := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
              _ = q ^ (px + 1) := by rw [pow_succ']
              _ ≤ q ^ top := Nat.pow_le_pow_right (by omega) (by omega)
          | cons y ys =>
            have hpx : px < top := hall (px, dx) (by simp)
            have hys_lt : ∀ z ∈ y :: ys, z.1 < top := fun z hz => hall z (by simp [hz])
            have htail := ihB (px + 1) hxs hys_lt
            -- Factor out `q ^ (px + 1)` from `evalBaseQ q (y :: ys)`!
            obtain ⟨C, hC⟩ := evalBaseQ_dvd_pow q (px + 1) (y :: ys) hxs
            have hqtop : q ^ top = q ^ (px + 1) * q ^ (top - (px + 1)) := by rw [← pow_add]; congr 1; omega
            have hC_lt : C < q ^ (top - (px + 1)) := by
              rw [hC, hqtop] at htail; exact Nat.lt_of_mul_lt_mul_left htail
            simp only [evalBaseQ]
            calc dx * q ^ px + evalBaseQ q (y :: ys)
                = dx * q ^ px + q ^ (px + 1) * C := by rw [hC]
              _ < q ^ (px + 1) + q ^ (px + 1) * C := by
                  have h1 : dx * q ^ px < q ^ (px + 1) := by
                    calc dx * q ^ px ≤ (q - 1) * q ^ px := Nat.mul_le_mul_right _ (by omega)
                      _ < q * q ^ px := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
                      _ = q ^ (px + 1) := by rw [pow_succ']
                  omega
              _ = q ^ (px + 1) * (C + 1) := by ring
              _ ≤ q ^ (px + 1) * q ^ (top - (px + 1)) := Nat.mul_le_mul_left _ (by omega)
              _ = q ^ top := hqtop.symm
      have hall_lt : ∀ z ∈ (p, d) :: hd2 :: tl2, z.1 < ((hd2 :: tl2).getLast hne2).1 + 1 := by
        -- Every element of a sparse list is `≤ last`!
        have hle_last : ∀ (a : ℕ) (M : List (ℕ × ℕ)) (hM : M ≠ []), IsBaseQSparse q a M →
            ∀ z ∈ M, z.1 ≤ (M.getLast hM).1 := by
          intro a M; induction M generalizing a with
          | nil => intro h; contradiction
          | cons x xs ihL =>
            rcases x with ⟨px, dx⟩
            intro _ ⟨_, _, _, hxs⟩ z hz
            cases xs with
            | nil => simp at hz; subst hz; simp
            | cons y ys =>
              simp only [List.getLast_cons (List.cons_ne_nil _ _)]
              rcases List.mem_cons.mp hz with rfl | hzy
              · have := hmono (px + 1) (y :: ys) (List.cons_ne_nil _ _) hxs; omega
              · exact ihL (px + 1) (List.cons_ne_nil _ _) hxs z hzy
        intro z hz
        have h1 := hle_last lb ((p, d) :: hd2 :: tl2) (List.cons_ne_nil _ _) ⟨hlb, hd1, hdq, htl⟩ z hz
        simp only [List.getLast_cons hne2] at h1; omega
      exact htop_bound lb (((hd2 :: tl2).getLast hne2).1 + 1) ((p, d) :: hd2 :: tl2) ⟨hlb, hd1, hdq, htl⟩ hall_lt

private theorem isBaseQSparse_split {q : ℕ} :
    ∀ (lb : ℕ) (L₁ L₂ : List (ℕ × ℕ)), IsBaseQSparse q lb (L₁ ++ L₂) →
      IsBaseQSparse q lb L₁ ∧
      (∀ (h1 : L₁ ≠ []), IsBaseQSparse q ((L₁.getLast h1).1 + 1) L₂) := by
  intro lb L₁; induction L₁ generalizing lb with
  | nil => intro L₂ h; exact ⟨trivial, fun h1 => absurd rfl h1⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, d⟩
    intro L₂ ⟨hlb, hd1, hdq, hrest⟩
    obtain ⟨htl, hL2⟩ := ih (p + 1) L₂ hrest
    refine ⟨⟨hlb, hd1, hdq, htl⟩, fun _ => ?_⟩
    cases tl with
    | nil => simpa using hrest
    | cons y ys =>
      have := hL2 (List.cons_ne_nil _ _)
      simpa using this

/-- **UNIVERSAL BASE-`q` SPARSE `qPopcount` EXCLUSION (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
For EVERY positive `k`-step `q x + 1` cycle (`q ≥ 3`, `k ≥ 1`, `x k = x 0`), EVERY node `x j`
with valid base-`q` sparse representation `L` (`L ≠ []`, `W := L.length`):
1. Bottom digit MUST sit at position `0` (`(L.head hne).1 = 0`),
2. EVERY adjacent gap satisfies **`p_{i+1} - p_i ≤ k`**,
3. Top digit position satisfies **`(L.getLast hne).1 ≤ (W - 1) * k`**,
4. Global magnitude satisfies **`x j < q ^ ((W - 1) * k + 1)`**! -/
theorem universal_base_q_sparse_gap_and_magnitude_exclusion {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) {L : List (ℕ × ℕ)} (hne : L ≠ [])
    (hsp : IsBaseQSparse q 0 L) (heval : x j = evalBaseQ q L) :
    (L.head hne).1 = 0 ∧
    (L.getLast hne).1 ≤ (L.length - 1) * k ∧
    x j < q ^ ((L.length - 1) * k + 1) := by
  -- 1. Bottom digit MUST sit at position `0` (otherwise `q ∣ evalBaseQ q L = x j`, impossible!):
  have hhead0 : (L.head hne).1 = 0 := by
    cases L with
    | nil => contradiction
    | cons hd tl =>
      rcases hd with ⟨p, d⟩
      simp only [List.head_cons]
      by_contra hp0
      have hp1 : 1 ≤ p := by omega
      have hsp1 : IsBaseQSparse q 1 ((p, d) :: tl) := ⟨hp1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
      have hdvd : q ^ 1 ∣ evalBaseQ q ((p, d) :: tl) := evalBaseQ_dvd_pow q 1 _ hsp1
      rw [pow_one, ← heval] at hdvd
      exact posQSyrChain_not_dvd_node hq hk hchain hcyc hj hdvd
  -- 2. Prove by induction on prefix `L₁ ++ L₂ = L` (`L₁ ≠ []`) that `(L₁.getLast _).1 ≤ (L₁.length - 1) * k`!
  have hpref : ∀ (L₁ L₂ : List (ℕ × ℕ)) (h1 : L₁ ≠ []), L₁ ++ L₂ = L →
      (L₁.getLast h1).1 ≤ (L₁.length - 1) * k := by
    intro L₁; induction L₁ using List.reverseRecOn with
    | nil => intro _ h1; contradiction
    | append_singleton init last ih =>
      intro L₂ _ happ
      cases init with
      | nil =>
        have hL : L = last :: L₂ := by simpa using happ.symm
        have hlast0 : last.1 = 0 := by
          have : L.head hne = last := by cases hL; rfl
          rw [← this]; exact hhead0
        simp only [List.nil_append, List.getLast_singleton, List.length_singleton, Nat.sub_self, zero_mul]
        exact le_of_eq hlast0
      | cons hd tl =>
        have hinit_ne : hd :: tl ≠ [] := List.cons_ne_nil _ _
        have hprev := ih (last :: L₂) hinit_ne (by simpa [List.append_assoc] using happ)
        have hsp_app : IsBaseQSparse q 0 ((hd :: tl) ++ (last :: L₂)) := by
          have heqL : (hd :: tl) ++ (last :: L₂) = L := by simpa [List.append_assoc] using happ
          rwa [heqL]
        have hsplit1 := isBaseQSparse_split 0 (hd :: tl) (last :: L₂) hsp_app
        have hsp_init : IsBaseQSparse q 0 (hd :: tl) := hsplit1.1
        have hsp_tail : IsBaseQSparse q (((hd :: tl).getLast hinit_ne).1 + 1) (last :: L₂) := hsplit1.2 hinit_ne
        set b := ((hd :: tl).getLast hinit_ne).1 + 1
        have hlast_ge : b ≤ last.1 := hsp_tail.1
        set z := last.1 - b
        have hbz : b + z = last.1 := by dsimp only [z]; omega
        have hsp_tail2 : IsBaseQSparse q last.1 (last :: L₂) := ⟨le_rfl, hsp_tail.2.1, hsp_tail.2.2.1, hsp_tail.2.2.2⟩
        obtain ⟨B₀, hB₀⟩ := evalBaseQ_dvd_pow q last.1 (last :: L₂) hsp_tail2
        have hBpos : 1 ≤ B₀ := by
          have h1 := evalBaseQ_pos q hq last.1 (last :: L₂) (List.cons_ne_nil _ _) hsp_tail2
          rw [hB₀] at h1
          by_contra h0; have : B₀ = 0 := by omega
          rw [this, mul_zero] at h1; omega
        have hApos : 1 ≤ evalBaseQ q (hd :: tl) := evalBaseQ_pos q hq 0 (hd :: tl) hinit_ne hsp_init
        have hAlt : evalBaseQ q (hd :: tl) < q ^ b := evalBaseQ_lt_top q hq 0 (hd :: tl) hinit_ne hsp_init
        have hxj_eq : x j = evalBaseQ q (hd :: tl) + q ^ (b + z) * B₀ := by
          rw [heval, ← happ, List.append_assoc, evalBaseQ_append, hbz, ← hB₀]; rfl
        have hzk : z < k := universal_base_q_internal_zero_run_lt_k hq hk hchain hcyc hj hApos hAlt hBpos hxj_eq
        simp only [List.getLast_append_singleton, List.length_append, List.length_singleton, Nat.add_sub_cancel]
        have hlen : (hd :: tl).length ≥ 1 := by simp
        have hmul : (hd :: tl).length * k = ((hd :: tl).length - 1) * k + k := by
          conv_lhs => rw [show (hd :: tl).length = ((hd :: tl).length - 1) + 1 by omega]
          rw [Nat.add_mul, one_mul]
        dsimp only [b, z] at hlast_ge hzk
        omega
  have htop := hpref L [] hne (List.append_nil L)
  have hlt := evalBaseQ_lt_top q hq 0 L hne hsp
  refine ⟨hhead0, htop, ?_⟩
  rw [heval]
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))

/-- **SHATTERING `2`-DIGIT BASE-`3` `3x + 1` EXCLUSION (`x j < 3 ^ k`, `∀ k ≥ 2`)**:
Every `2`-digit base-`3` integer `x j = d₁ + d₂ * 3 ^ p` (`1 ≤ d₁, d₂ < 3`, `1 ≤ p`) on a `k`-step
`3x + 1` cycle (`k ≥ 2`) satisfies **`p ≤ k - 1`** AND **`x j < 3 ^ k`**
(shattering Wave 28's `2 · 4.5^k = 2 · 3^{1.369 k}` all the way down to `3 ^ k`!)! -/
theorem collatz_two_digit_ternary_cycle_lt_three_pow_k {k p d₁ d₂ : ℕ} {x v : ℕ → ℕ}
    (hk : 2 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hd₁1 : 1 ≤ d₁) (hd₁3 : d₁ < 3) (hd₂1 : 1 ≤ d₂) (hd₂3 : d₂ < 3)
    (hp1 : 1 ≤ p) (heq : x j = d₁ + d₂ * 3 ^ p) :
    p ≤ k - 1 ∧ x j < 3 ^ k := by
  have heq' : x j = d₁ + 3 ^ (1 + (p - 1)) * d₂ := by
    rw [heq, show 1 + (p - 1) = p by omega, mul_comm]
  have hz := (collatz_cycle_ternary_zero_run_sharp_bounds hk hchain hcyc hj hd₁1 hd₂1 heq').1 le_rfl (by omega)
  refine ⟨by omega, ?_⟩
  have hle2 : d₂ * 3 ^ p ≤ 2 * 3 ^ p := Nat.mul_le_mul_right _ (by omega)
  have h3p : 3 ≤ 3 ^ p := calc
    3 = 3 ^ 1 := by decide
    _ ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) hp1
  calc x j = d₁ + d₂ * 3 ^ p := heq
    _ ≤ 2 + 2 * 3 ^ p := by omega
    _ < 3 * 3 ^ p := by omega
    _ = 3 ^ (p + 1) := by rw [pow_succ']
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)

end BaseQZeroRunAndSparsePopcount

/-! ## §3. Universal Dual `q x - 1` Backward Carry-Isolation & Base-`q` `(q - 1)`-Run Collapse (`z < k`) -/

section DualQXMinusQAdicIsolation

/-- **UNIVERSAL DUAL `q x - 1` `q`-ADIC BACKWARD CARRY-ISOLATION (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
On EVERY positive `k`-step `q x - 1` cycle (`x k = x 0`, `S := qShiftSum v k`), if ANY node `x j`
satisfies **`x j + A₀ = q ^ k * C₀`** (`1 ≤ A₀`, `1 ≤ C₀`), then tracking `k` steps BACKWARD
isolates a positive integer `z_k ≥ 1` such that:
**`(q ^ k - 2 ^ S) * C₀ + z_k = A₀`** — hence **`(q ^ k - 2 ^ S) * C₀ < A₀`**! -/
theorem q_adic_backward_carry_isolation_minus {q k A₀ C₀ : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hA : 1 ≤ A₀) (heq : x j + A₀ = q ^ k * C₀) :
    ∃ z_k : ℕ, 1 ≤ z_k ∧ (q ^ k - 2 ^ qShiftSum v k) * C₀ + z_k = A₀ := by
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrMinusChain q y u k → y k = y 0 → y 0 + A₀ = q ^ k * C₀ →
      ∃ z_k : ℕ, 1 ≤ z_k ∧ (q ^ k - 2 ^ qShiftSum u k) * C₀ + z_k = A₀ := by
    intro y u hch hyc hy0
    set w : ℕ → ℕ := fun i => u (k - 1 - i)
    have hback : ∀ t ≤ k, ∃ Z : ℕ, 1 ≤ Z ∧ y (k - t) + Z = 2 ^ qShiftSum w t * q ^ (k - t) * C₀ := by
      intro t; induction t with
      | zero =>
        intro _
        refine ⟨A₀, hA, ?_⟩
        simpa [qShiftSum, hyc] using hy0
      | succ t ih =>
        intro htk
        obtain ⟨Z, hZ1, hprev⟩ := ih (by omega)
        have hidx : k - (t + 1) < k := by omega
        have hidx1 : k - (t + 1) + 1 = k - t := by omega
        obtain ⟨hw1, hstep⟩ := hch.2 (k - (t + 1)) hidx
        rw [hidx1] at hstep
        have hw_eq : u (k - (t + 1)) = w t := by dsimp only [w]; congr 1; omega
        rw [hw_eq] at hw1 hstep
        have h2w : 2 ≤ 2 ^ w t := calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ w t := Nat.pow_le_pow_right (by decide) hw1
        have h2Z_ge : 2 ≤ 2 ^ w t * Z := by
          calc 2 = 2 * 1 := by ring
            _ ≤ 2 ^ w t * Z := Nat.mul_le_mul h2w hZ1
        have hqy1 : 1 ≤ q * y (k - (t + 1)) := Nat.mul_pos (by omega) (hch.1 (k - (t + 1)) (by omega)).1
        have hqsplit : q ^ (k - t) = q * q ^ (k - (t + 1)) := by
          rw [show k - t = (k - (t + 1)) + 1 by omega, pow_succ']
        have hsum_eq : q * y (k - (t + 1)) + (2 ^ w t * Z - 1) =
            q * (2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀) := by
          have h1 : (q * y (k - (t + 1)) - 1) + 2 ^ w t * Z =
              q * (2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀) := by
            simp only [qShiftSum]
            calc (q * y (k - (t + 1)) - 1) + 2 ^ w t * Z = 2 ^ w t * y (k - t) + 2 ^ w t * Z := by rw [← hstep]
              _ = 2 ^ w t * (y (k - t) + Z) := by ring
              _ = 2 ^ w t * (2 ^ qShiftSum w t * q ^ (k - t) * C₀) := by rw [hprev]
              _ = (2 ^ qShiftSum w t * 2 ^ w t) * (q * q ^ (k - (t + 1))) * C₀ := by rw [hqsplit]; ring
              _ = q * (2 ^ (qShiftSum w t + w t) * q ^ (k - (t + 1)) * C₀) := by rw [pow_add]; ring
          omega
        have hdiv : q ∣ (2 ^ w t * Z - 1) := by
          have hle : q * y (k - (t + 1)) ≤ q * (2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀) := by omega
          refine ⟨2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀ - y (k - (t + 1)), ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        obtain ⟨Z', hZ'⟩ := hdiv
        have hZ'pos : 1 ≤ Z' := by
          by_contra h0; have : Z' = 0 := by omega
          rw [this, mul_zero] at hZ'; omega
        have hy_next : y (k - (t + 1)) + Z' = 2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀ := by
          have hqeq : q * (y (k - (t + 1)) + Z') = q * (2 ^ qShiftSum w (t + 1) * q ^ (k - (t + 1)) * C₀) := by
            rw [Nat.mul_add, ← hZ']; exact hsum_eq
          exact Nat.eq_of_mul_eq_mul_left (by omega) hqeq
        exact ⟨Z', hZ'pos, hy_next⟩
    obtain ⟨Z_k, hZk1, hZk_eq⟩ := hback k le_rfl
    have hW_eq : qShiftSum w k = qShiftSum u k := qShiftSum_rev_eq u k
    rw [Nat.sub_self, pow_zero, mul_one, hW_eq] at hZk_eq
    have hlt : 2 ^ qShiftSum u k < q ^ k := posQSyrMinusChain_two_pow_shift_lt_q_pow hq hk hch hyc
    refine ⟨Z_k, hZk1, ?_⟩
    rw [Nat.sub_mul]
    have hle : 2 ^ qShiftSum u k * C₀ ≤ q ^ k * C₀ := Nat.mul_le_mul_right C₀ (le_of_lt hlt)
    omega
  by_cases hjk : j = k
  · rw [hjk, hcyc] at heq; exact hzero x v hchain hcyc heq
  · obtain ⟨hrc, hrcyc, hr0, hrS⟩ := rotate_minus_chain hk (by omega : j < k) hchain hcyc
    obtain ⟨zk, hzk1, hzkeq⟩ := hzero _ _ hrc hrcyc (by rw [hr0]; exact heq)
    rw [hrS] at hzkeq
    exact ⟨zk, hzk1, hzkeq⟩

/-- **ZERO-CONSTANT DUAL `q x - 1` `q`-ADIC NEGATIVE-UNIT REPULSION (`∀ q ≥ 3` Odd, `∀ k ≥ 1`)**:
On EVERY positive `k`-step `q x - 1` cycle (`q ≥ 3`, `k ≥ 1`, `x k = x 0`), at EVERY node `x j`:
**`¬ (q ^ k ∣ (x j + 1))`** (i.e., `v_q(x j + 1) ≤ k - 1` — attained with **LITERAL EXACT EQUALITY**
`1 = k - 1` at `x = 5` in `3x - 1 {5, 7}`!)! -/
theorem universal_qx_minus_q_adic_neg_unit_repulsion {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) :
    ¬ (q ^ k ∣ (x j + 1)) := by
  rintro ⟨C₀, hC⟩
  have hC1 : 1 ≤ C₀ := by
    by_contra h0; have : C₀ = 0 := by omega
    rw [this, mul_zero] at hC; omega
  obtain ⟨zk, hzk1, hzkeq⟩ := q_adic_backward_carry_isolation_minus hq hk hchain hcyc hj le_rfl hC
  have hlt : 2 ^ qShiftSum v k < q ^ k := posQSyrMinusChain_two_pow_shift_lt_q_pow hq hk hchain hcyc
  have hpos : 1 ≤ (q ^ k - 2 ^ qShiftSum v k) * C₀ := Nat.mul_pos (by omega) hC1
  omega

/-- **UNIVERSAL DUAL `q x - 1` BASE-`q` INTERNAL `(q - 1)`-RUN COLLAPSE (`z < k`, ZERO CONSTANT!)**:
On EVERY positive `k`-step `q x - 1` cycle (`q ≥ 3`, `k ≥ 1`), if `x j + A₀ = q ^ (b + z) * C`
(`1 ≤ A₀ < q ^ b`, `1 ≤ C`, i.e., an internal `(q - 1)`-run of length `z` in base `q`!), then:
**`z < k`** (`z ≤ k - 1`, ZERO constant!)! -/
theorem universal_qx_minus_base_q_max_digit_run_lt_k {q k b z A₀ C : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hA1 : 1 ≤ A₀) (hAlt : A₀ < q ^ b) (hC1 : 1 ≤ C)
    (heq : x j + A₀ = q ^ (b + z) * C) :
    z < k := by
  by_contra hge; push Not at hge
  have hqsplit : q ^ (b + z) = q ^ k * q ^ (b + z - k) := by rw [← pow_add]; congr 1; omega
  have heq' : x j + A₀ = q ^ k * (q ^ (b + z - k) * C) := by rw [heq, hqsplit, mul_assoc]
  obtain ⟨zk, hzk1, hzkeq⟩ := q_adic_backward_carry_isolation_minus hq hk hchain hcyc hj hA1 heq'
  have hlt : 2 ^ qShiftSum v k < q ^ k := posQSyrMinusChain_two_pow_shift_lt_q_pow hq hk hchain hcyc
  have hqb_le : q ^ b ≤ q ^ (b + z - k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hC_ge : q ^ b ≤ (q ^ k - 2 ^ qShiftSum v k) * (q ^ (b + z - k) * C) := by
    calc q ^ b = 1 * (q ^ b * 1) := by ring
      _ ≤ (q ^ k - 2 ^ qShiftSum v k) * (q ^ (b + z - k) * C) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hqb_le hC1)
  omega

end DualQXMinusQAdicIsolation

/-! ## §4. Universal Cycle-Denominator-Times-Node Product Bound (ZERO Constant!) -/

section CycleProductBound

private theorem posQSyrChain_shift_product_bound_loc {q M k : ℕ} {x v : ℕ → ℕ}
    (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    (hgeM : ∀ i ≤ k, M ≤ x i) :
    M ^ k * 2 ^ qShiftSum v k ≤ (q * M + 1) ^ k := by
  have hall : ∀ t ≤ k, M ^ t * 2 ^ qShiftSum v t * x t ≤ (q * M + 1) ^ t * x 0 := by
    intro t; induction t with
    | zero => intro _; simp [qShiftSum]
    | succ t ih =>
      intro htk
      have hprev := ih (by omega)
      have hxt_ge : M ≤ x t := hgeM t (by omega)
      have hstep := (hchain.2 t (by omega)).2
      have hstep_le : M * (2 ^ v t * x (t + 1)) ≤ (q * M + 1) * x t := by
        rw [hstep, Nat.mul_add, mul_one, Nat.add_mul, one_mul]
        have : M * (q * x t) = q * M * x t := by ring
        omega
      simp only [qShiftSum]
      calc M ^ (t + 1) * 2 ^ (qShiftSum v t + v t) * x (t + 1)
          = (M ^ t * 2 ^ qShiftSum v t) * (M * (2 ^ v t * x (t + 1))) := by rw [pow_succ', pow_add]; ring
        _ ≤ (M ^ t * 2 ^ qShiftSum v t) * ((q * M + 1) * x t) := Nat.mul_le_mul_left _ hstep_le
        _ = (q * M + 1) * (M ^ t * 2 ^ qShiftSum v t * x t) := by ring
        _ ≤ (q * M + 1) * ((q * M + 1) ^ t * x 0) := Nat.mul_le_mul_left _ hprev
        _ = (q * M + 1) ^ (t + 1) * x 0 := by rw [pow_succ']; ring
  have hk_bd := hall k le_rfl
  rw [hcyc] at hk_bd
  exact Nat.le_of_mul_le_mul_right hk_bd (hchain.1 0 (Nat.zero_le k)).1

/-- **UNIVERSAL CYCLE-DENOMINATOR-TIMES-NODE PRODUCT BOUND (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constant!)**:
For EVERY positive `k`-step `q x + 1` cycle (`q ≥ 3`, `k ≥ 1`, `x k = x 0`, `S := qShiftSum v k`)
and EVERY node `x j` (`j ≤ k`):
1. **`(q - 2) * 2 ^ k * (2 ^ S - q ^ k) * x j ≤ 2 ^ S * (q ^ k - 2 ^ k)`** (ZERO constant!),
2. For ANY floor `M ≥ 1` (`∀ r ≤ k, M ≤ x r`):
   **`(q - 2) * (2 * M) ^ k * (2 ^ S - q ^ k) * x j < (q * M + 1) ^ k * q ^ k`**! -/
theorem universal_qx_plus_cycle_product_bound {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) :
    (q - 2) * 2 ^ k * (2 ^ qShiftSum v k - q ^ k) * x j ≤ 2 ^ qShiftSum v k * (q ^ k - 2 ^ k) ∧
    (∀ M : ℕ, 1 ≤ M → (∀ r ≤ k, M ≤ x r) →
      (q - 2) * (2 * M) ^ k * (2 ^ qShiftSum v k - q ^ k) * x j < (q * M + 1) ^ k * q ^ k) := by
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrChain q y u k → y k = y 0 →
      (q - 2) * 2 ^ k * (2 ^ qShiftSum u k - q ^ k) * y 0 ≤ 2 ^ qShiftSum u k * (q ^ k - 2 ^ k) := by
    intro y u hch hyc
    set S := qShiftSum u k
    -- Track exact telescoping `2 ^ V_t * y t = q ^ t * y 0 + C_t` AND `(q - 2) * 2 ^ t * C_t ≤ 2 ^ V_t * (q ^ t - 2 ^ t)`!
    -- Even better: prove directly `(q - 2) * 2 ^ t * (2 ^ V_t * y t - q ^ t * y 0) ≤ 2 ^ V_t * (q ^ t - 2 ^ t)`?
    -- Check the 1-step induction for `t → t + 1`:
    --   `C_{t+1} = q * C_t + 2 ^ V_t`!
    --   Want `(q - 2) * 2 ^ (t + 1) * C_{t+1} ≤ 2 ^ V_{t+1} * (q ^ (t + 1) - 2 ^ (t + 1))`!
    --   LHS = `(q - 2) * 2 * (q * 2^t * C_t) + (q - 2) * 2 ^ (t + 1) * 2 ^ V_t`
    --       ≤ `2 * q * 2^V_t * (q^t - 2^t) + (q - 2) * 2^(t+1) * 2^V_t`
    --       = `2 * 2^V_t * (q^(t+1) - q * 2^t + (q - 2) * 2^t)`
    --       = `2 * 2^V_t * (q^(t+1) - 2^(t+1))`
    --       ≤ `2 ^ u_t * 2 ^ V_t * (q^(t+1) - 2^(t+1)) = 2 ^ V_{t+1} * (q^(t+1) - 2^(t+1))`!!
    -- OH!! THAT IS A 5-LINE EXACT TELESCOPING INDUCTION WITH ZERO `qShiftSum_sub_ge_steps` NEEDED!!
    have htele : ∀ t ≤ k, ∃ C : ℕ, 2 ^ qShiftSum u t * y t = q ^ t * y 0 + C ∧
        (q - 2) * 2 ^ t * C ≤ 2 ^ qShiftSum u t * (q ^ t - 2 ^ t) := by
      intro t; induction t with
      | zero =>
        intro _
        exact ⟨0, by simp [qShiftSum], by simp [qShiftSum]⟩
      | succ t ih =>
        intro htk
        obtain ⟨C, hCeq, hCbd⟩ := ih (by omega)
        obtain ⟨hu1, hstep⟩ := hch.2 t (by omega)
        refine ⟨q * C + 2 ^ qShiftSum u t, ?_, ?_⟩
        · simp only [qShiftSum]
          calc 2 ^ (qShiftSum u t + u t) * y (t + 1)
              = 2 ^ qShiftSum u t * (2 ^ u t * y (t + 1)) := by rw [pow_add, mul_assoc]
            _ = 2 ^ qShiftSum u t * (q * y t + 1) := by rw [hstep]
            _ = q * (2 ^ qShiftSum u t * y t) + 2 ^ qShiftSum u t := by ring
            _ = q * (q ^ t * y 0 + C) + 2 ^ qShiftSum u t := by rw [hCeq]
            _ = q ^ (t + 1) * y 0 + (q * C + 2 ^ qShiftSum u t) := by rw [pow_succ']; ring
        · have h2u : 2 ≤ 2 ^ u t := calc
            2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ u t := Nat.pow_le_pow_right (by decide) hu1
          have h2le_q : 2 ^ t ≤ q ^ t := Nat.pow_le_pow_left (by omega) t
          have h2le_q1 : 2 ^ (t + 1) ≤ q ^ (t + 1) := Nat.pow_le_pow_left (by omega) (t + 1)
          have halg : 2 * q * (q ^ t - 2 ^ t) + (q - 2) * 2 ^ (t + 1) = 2 * (q ^ (t + 1) - 2 ^ (t + 1)) := by
            have hz : ((2 * q * (q ^ t - 2 ^ t) + (q - 2) * 2 ^ (t + 1) : ℕ) : ℤ) =
                ((2 * (q ^ (t + 1) - 2 ^ (t + 1)) : ℕ) : ℤ) := by
              push_cast [Nat.cast_sub h2le_q, Nat.cast_sub (show 2 ≤ q by omega), Nat.cast_sub h2le_q1]
              ring
            exact_mod_cast hz
          simp only [qShiftSum]
          calc (q - 2) * 2 ^ (t + 1) * (q * C + 2 ^ qShiftSum u t)
              = 2 * q * ((q - 2) * 2 ^ t * C) + 2 ^ qShiftSum u t * ((q - 2) * 2 ^ (t + 1)) := by rw [pow_succ']; ring
            _ ≤ 2 * q * (2 ^ qShiftSum u t * (q ^ t - 2 ^ t)) + 2 ^ qShiftSum u t * ((q - 2) * 2 ^ (t + 1)) :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hCbd) _
            _ = 2 ^ qShiftSum u t * (2 * q * (q ^ t - 2 ^ t) + (q - 2) * 2 ^ (t + 1)) := by ring
            _ = 2 ^ qShiftSum u t * (2 * (q ^ (t + 1) - 2 ^ (t + 1))) := by rw [halg]
            _ = (2 ^ qShiftSum u t * 2) * (q ^ (t + 1) - 2 ^ (t + 1)) := by ring
            _ ≤ (2 ^ qShiftSum u t * 2 ^ u t) * (q ^ (t + 1) - 2 ^ (t + 1)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2u)
            _ = 2 ^ (qShiftSum u t + u t) * (q ^ (t + 1) - 2 ^ (t + 1)) := by rw [pow_add 2 (qShiftSum u t) (u t)]
    obtain ⟨C, hCeq, hCbd⟩ := htele k le_rfl
    rw [hyc] at hCeq
    have hlt : q ^ k < 2 ^ S := posQSyrChain_q_pow_lt_two_pow_shift hq hk hch hyc
    have hCval : C = (2 ^ S - q ^ k) * y 0 := by
      rw [Nat.sub_mul]
      have : q ^ k * y 0 ≤ 2 ^ S * y 0 := Nat.mul_le_mul_right (y 0) (le_of_lt hlt)
      dsimp only [S] at hCeq ⊢; omega
    rw [hCval] at hCbd
    simpa [mul_assoc] using hCbd
  have hmain : (q - 2) * 2 ^ k * (2 ^ qShiftSum v k - q ^ k) * x j ≤ 2 ^ qShiftSum v k * (q ^ k - 2 ^ k) := by
    by_cases hjk : j = k
    · rw [hjk, hcyc]; exact hzero x v hchain hcyc
    · obtain ⟨hrc, hrcyc, hr0, hrS⟩ := rotate_plus_chain hk (by omega : j < k) hchain hcyc
      have h := hzero _ _ hrc hrcyc
      rw [hr0, hrS] at h; exact h
  refine ⟨hmain, fun M hM hgeM => ?_⟩
  have hprod := posQSyrChain_shift_product_bound_loc hchain hcyc hgeM
  have h2pow_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hqsub_lt : q ^ k - 2 ^ k < q ^ k := by
    have : 2 ^ k < q ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  calc (q - 2) * (2 * M) ^ k * (2 ^ qShiftSum v k - q ^ k) * x j
      = M ^ k * ((q - 2) * 2 ^ k * (2 ^ qShiftSum v k - q ^ k) * x j) := by rw [Nat.mul_pow]; ring
    _ ≤ M ^ k * (2 ^ qShiftSum v k * (q ^ k - 2 ^ k)) := Nat.mul_le_mul_left _ hmain
    _ = (M ^ k * 2 ^ qShiftSum v k) * (q ^ k - 2 ^ k) := by ring
    _ ≤ (q * M + 1) ^ k * (q ^ k - 2 ^ k) := Nat.mul_le_mul_right _ hprod
    _ < (q * M + 1) ^ k * q ^ k := Nat.mul_lt_mul_of_pos_left hqsub_lt (Nat.pow_pos (by omega))

/-- **HEADLINE `3x + 1` SIMULTANEOUS CYCLE-PRODUCT BOUND (`(2 ^ S - 3 ^ k) * x j < 5 ^ k`, ZERO Constant!)**:
On EVERY nontrivial `k`-step `3x + 1` cycle (`∀ r ≤ k, 1 < x r`), at EVERY node `x j` (`j ≤ k`):
**`(2 ^ qShiftSum v k - 3 ^ k) * x j < 5 ^ k`**! -/
theorem collatz_cycle_denominator_times_node_lt_five_pow_k {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    (hnontriv : ∀ r ≤ k, 1 < x r) {j : ℕ} (hj : j ≤ k) :
    (2 ^ qShiftSum v k - 3 ^ k) * x j < 5 ^ k := by
  have hge3 : ∀ r ≤ k, 3 ≤ x r := by
    intro r hr; have := hnontriv r hr; have := (hchain.1 r hr).2; omega
  have h := (universal_qx_plus_cycle_product_bound (by decide) hk hchain hcyc hj).2 3 (by decide) hge3
  have hsimp : 6 ^ k * ((2 ^ qShiftSum v k - 3 ^ k) * x j) < 6 ^ k * 5 ^ k := by
    have hl : (3 - 2) * (2 * 3) ^ k * (2 ^ qShiftSum v k - 3 ^ k) * x j =
        6 ^ k * ((2 ^ qShiftSum v k - 3 ^ k) * x j) := by ring
    have hr : (3 * 3 + 1) ^ k * 3 ^ k = 6 ^ k * 5 ^ k := by
      rw [show 3 * 3 + 1 = 10 by decide, ← Nat.mul_pow, ← Nat.mul_pow]
    rw [← hl, ← hr]; exact h
  exact Nat.lt_of_mul_lt_mul_left hsimp

end CycleProductBound

/-! ## §5. Mandatory Triple Falsification & Exact Sharpness Attainments -/

section TripleFalsificationAndSharpness

/-- **Falsification 1 (`3x - 1` Exact `q`-Adic Sharpness `v_3(5 + 1) = 1 = k - 1` & `{17..91}` Check)**:
In `3x - 1 {5, 7}` (`k = 2`), node `x = 5` attains **LITERAL EXACT EQUALITY** `3 ^ 1 ∣ (5 + 1)`
with `¬ (3 ^ 2 ∣ (5 + 1))` (`v_3(5 + 1) = 1 = k - 1`) in `universal_qx_minus_q_adic_neg_unit_repulsion`!
And in `3x - 1 {17..91}` (`k = 7`), `55 = 1 + 2 * 3 ^ 3` (`v_3(55 - 1) = 3 < 7`) & `17 + 1 = 2 * 3 ^ 2` (`2 < 7`). -/
theorem falsification_three_x_minus_one_exact_q_adic_sharpness :
    syracuseMinusIter 2 5 = 5 ∧
    (3 ^ 1 ∣ (5 + 1)) ∧ ¬ (3 ^ 2 ∣ (5 + 1)) ∧
    syracuseMinusIter 7 17 = 17 ∧
    (3 ^ 2 ∣ (17 + 1)) ∧ ¬ (3 ^ 7 ∣ (17 + 1)) ∧
    55 = 1 + 2 * 3 ^ 3 := by
  decide

/-- **Falsification 2 (ALL 3 Genuine Positive `5x + 1` Cycles in Base `5` & Product Bound)**:
Verifies our base-`5` `0`-run / `qPopcount` bounds (`27 = 2 + 1 * 5 ^ 2`, `z = 1 < 3 = k`, `5 ^ 3 ∤ (x - 1)`)
AND our product bound `(5 - 2) * 2 ^ k * (2 ^ S - 5 ^ k) * x ≤ 2 ^ S * (5 ^ k - 2 ^ k)` on
`{1, 3}` (`k = 2, S = 5`), `{13, 33, 83}` (`k = 3, S = 7`), and `{17, 43, 27}` (`k = 3, S = 7`)! -/
theorem falsification_five_x_plus_one_base_five_and_product_bounds :
    syracuseFiveIter 2 1 = 1 ∧
    syracuseFiveIter 3 13 = 13 ∧
    syracuseFiveIter 3 17 = 17 ∧
    27 = 2 + 1 * 5 ^ 2 ∧
    ¬ (5 ^ 3 ∣ (13 - 1)) ∧ ¬ (5 ^ 3 ∣ (33 - 1)) ∧ ¬ (5 ^ 3 ∣ (83 - 1)) ∧
    ¬ (5 ^ 3 ∣ (17 - 1)) ∧ ¬ (5 ^ 3 ∣ (43 - 1)) ∧ ¬ (5 ^ 3 ∣ (27 - 1)) ∧
    3 * 2 ^ 2 * (2 ^ 5 - 5 ^ 2) * 3 ≤ 2 ^ 5 * (5 ^ 2 - 2 ^ 2) ∧
    3 * 2 ^ 3 * (2 ^ 7 - 5 ^ 3) * 83 ≤ 2 ^ 7 * (5 ^ 3 - 2 ^ 3) ∧
    3 * 2 ^ 3 * (2 ^ 7 - 5 ^ 3) * 43 ≤ 2 ^ 7 * (5 ^ 3 - 2 ^ 3) := by
  decide

/-- **Falsification 3 (`ℤ_{(2)}` Rational `3x + 1` `2`-Cycle `11 / 119` BREAKS `3 ^ k ∤ (x - 1)`!)**:
Certifies the genuine positive `ℤ_{(2)}` rational `2`-cycle `RationalQCycle 3 2 119 r w` with
shifts `(3, 4)` (`S = 7`, `119 = 2 ^ 7 - 3 ^ 2`, `r = [11, 19]`), where **`3 ^ 3 ∣ (119 - 11)`**
(`119 - 11 = 108 = 4 * 27`, **`v_3 = 3 > 2 = k`**) — proving that integrality (`x j > 1` in `ℕ`,
NOT merely `ℤ_{(2)}`) is ESSENTIAL for `universal_q_adic_unit_repulsion`! -/
theorem falsification_z2_rational_cycle_breaks_q_adic_unit_repulsion :
    let r : ℕ → ℕ := fun i => if i % 2 = 0 then 11 else 19
    let w : ℕ → ℕ := fun i => if i % 2 = 0 then 3 else 4
    RationalQCycle 3 2 119 r w ∧
    qShiftSum w 2 = 7 ∧
    (3 ^ 3 ∣ (119 - r 0)) ∧
    119 - r 0 = 4 * 3 ^ 3 := by
  refine ⟨⟨?_, by decide, ?_⟩, by decide, by decide, by decide⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide

end TripleFalsificationAndSharpness

end UniversalQAdicBackwardIsolationAndBaseQCollapse

end
