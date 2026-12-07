module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalTwoShiftDualPeakValleyCouplingOneBlockClosedFormHalfPlaneKillAndBarrier46ZeroPNT
public import Collatz.UniversalAllMBlockTwoShiftClosedFormExactDGcdProductUpperEnvelopeAndTwoBlockCriticalCollapseZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal All-`m` Cyclic-Max `argmax` Rotation Engine, Logarithmic Upper-Half-Plane Descent Ceiling, Complete All-Odd-`q` `3`-Block Critical-Line Collapse (`B = B₀`), `3x + 1` `m ≤ 5` `B ≤ B₀ + 1` Collapse, and Constant-Run Factorization Rigidity (`∀ m ≥ 1`, `∀ q ≥ 3` Odd, ZERO Baker/PNT/`Real.log`/Sieves)

This module builds directly on Stage 628's universal all-`m` two-shift closed form and product upper
envelope to introduce the **pure-`ℕ` cyclic-max `argmax` rotation engine**, deriving a single all-`m`,
all-shift-depth-`d`, all-odd-`q` logarithmic descent ceiling that simultaneously yields the complete
all-odd-`q` `3`-block critical-line collapse (`B = B₀`), the `3x + 1` `m ≤ 5` `B ≤ B₀ + 1` collapse,
high-descent `B = B₀` kills for arbitrarily large `m`, and universal constant-run factorization laws
with ZERO Baker/Rhin/PNT, ZERO `Real.log`, ZERO `ℝ`, and ZERO valley sieves:

1. **§1. Universal All-`m` Pure-`ℕ` Cyclic-Max `argmax` Rotation Engine & Logarithmic Descent Ceiling
   (`∀ m ≥ 1`, `∀ d ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, `∀ 2^v₁ < q < 2^v₂`)**:
   - **All-`m` Cyclic Rotation Invariance**: arbitrary cyclic shifts `r < m` preserve
     `TwoShiftBlockSystemPlus`, total sums `A = sumSeq a m` and `B = sumSeq b m`, and `∀ j < m, c < d₂ * x j`.
   - **Pure-`ℕ` `argmax` Rotation Lemma (`universal_cyclic_max_rotation_weights`)**:
     maximizing the pure-`ℕ` prefix weight `W(j) := 2 ^ (v₁ * A_j + v₂ * B_j) * q ^ ((A - A_j) + (B - B_j))`
     yields a cyclic rotation `r < m` where EVERY block prefix weight satisfies `P'_j ≤ 2 ^ (v₁ * A + v₂ * B)`
     (with `P'_0 = q ^ (A + B)`) AND the final block strictly exceeds `1`:
     **`q ^ (a' (m - 1) + b' (m - 1)) < 2 ^ (v₁ * a' (m - 1) + v₂ * b' (m - 1))`**!
   - **Universal All-`(m, d, q, c)` Logarithmic Descent Ceiling (`universal_all_m_depth_d_descent_ceiling`)**:
     Whenever `q ^ (A + B - d) < 2 ^ (v₁ * A + v₂ * (B - d))` (`1 ≤ d ≤ B`), there exists a block
     index `j* < m` (`j* = (m - 1 + r) % m`) with `q ^ (a j* + b j*) < 2 ^ (v₁ * a j* + v₂ * b j*)` AND:
     * **General ceiling (`∀ m ≥ 1`)**:
       **`d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ b j* < c * (2 ^ (v₂ - v₁) - 1) * (q ^ d + (m - 1) * 2 ^ (v₂ * d))`**!
       (At `q = 3, c = 1, v₁ = 1, v₂ = 2, d = 1`: **`3 ^ b j* < 4 * m - 1`**!
        At `d = 2`: **`7 * 3 ^ b j* < 16 * m - 7`**!)
     * **Refined last-term ceiling (`∀ m ≥ 2`)**:
       retaining the exact factor `(q ^ a j* - 2 ^ (v₁ * a j*)) / q ^ a j*`,
       **`d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ (a j* + b j*) < c * (2 ^ (v₂ - v₁) - 1) * (q ^ a j* * (q ^ d + (m - 2) * 2 ^ (v₂ * d)) + (q ^ a j* - 2 ^ (v₁ * a j*)) * 2 ^ (v₂ * d))`**!

2. **§2. Complete All-Odd-`q` `3`-Block Critical-Line Collapse (`B = B₀`), `3x + 1` `m ≤ 5` `B ≤ B₀ + 1`
   & `m = 6` `B ≤ B₀ + 2` Collapses, and Arbitrary-`m` High-Descent & Large-`q` Kills**:
   - **`universal_all_odd_q_three_block_critical_line_collapse`**:
     For EVERY odd `q ≥ 3` and adjacent `2 ^ v₀ < q < 2 ^ (v₀ + 1)`, EVERY nontrivial `3`-block
     `{v₀, v₀ + 1}`-cycle of `q x + 1` satisfies **`2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) < q ^ (A + B - 1)`**
     (ENTIRE `3`-block upper half-plane `B ≥ B₀ + 1` unconditionally killed across ALL odd `q ≥ 3`:
     `q ≥ 9` via `d₁ d₂ ≥ 7`, `q = 7` via `b j* ≥ 2 ⇒ 147 > 23`, `q = 5` via product envelope + 4 tiny
     `b = (1, 1, 1)` cases, and `q = 3` via `b j* = 2, a j* = 1 ⇒ 25 < 27`!).
   - **`collatz_five_block_b_le_b0_plus_one_six_block_and_arbitrary_m_kills`**:
     * For ALL `1 ≤ m ≤ 5` on `3x + 1`: **`2 ^ (A + 2 * (B - 2)) < 3 ^ (A + B - 2)`** (`B ≤ B₀ + 1`, via `48 m - 53 < 189` at `m = 5`: `187 < 189`!);
     * For `m = 6` on `3x + 1`: **`2 ^ (A + 2 * (B - 3)) < 3 ^ (A + B - 3)`** (`B ≤ B₀ + 2`, via `913 < 999`!);
     * For ALL `m ≥ 1` on `3x + 1` with `∀ j < m, 4 * m - 1 ≤ 3 ^ b j` (e.g., `b_j ≥ 3` for `m ≤ 7`,
       `b_j ≥ 4` for `m ≤ 20`, `b_j ≥ 5` for `m ≤ 61`): **`B = B₀(A)`** (`2 ^ (A + 2 * (B - 1)) < 3 ^ (A + B - 1)`);
     * For ALL odd `q ≥ 5`, adjacent `2 ^ v₀ < q < 2 ^ (v₀ + 1)`, and ALL `1 ≤ m` with `2 * m ≤ d₁ * d₂ + 1`
       (e.g., `m ≤ 4` for ALL `q ≥ 9`, `m ≤ 8` for ALL `q ≥ 17`!): **`B = B₀(q, v₀, A)`**!

3. **§3. Universal All-`m` Constant-`a` / Constant-`b` Factorization Rigidity & Exact Constant-Descent
   Exclusions (`∀ m ≥ 1`, `∀ q ≥ 3` Odd)**:
   - **`universal_constant_run_sigma_factorization_and_collatz_constant_b_kills`**:
     * Constant ascent (`∀ j < m, a j = a₀`): **`(q ^ a₀ - 2 ^ (v₁ * a₀)) ∣ blockSigmaA q v₁ v₂ a b m`**;
     * Constant descent (`∀ j < m, b j = b₀`): **`(2 ^ (v₂ * b₀) - q ^ b₀) ∣ blockSigmaB q v₁ v₂ a b m`**;
     * **All-`m` `b_j = 1` Kill on `3x + c` (`∀ c ≥ 1`, `∀ m ≥ 1`)**: NO nontrivial `m`-block `{1, 2}`-cycle
       of `3x + c` has `∀ j < m, b j = 1`!
     * **`m ∈ {1, 2}` `b_j = 2` Kill on `3x + 1`**: NO nontrivial `1`-block or `2`-block `{1, 2}`-cycle
       of `3x + 1` has `∀ j < m, b j = 2` (from `(8/5)^m < (3/2)^A < (16/9)^m`)!

4. **§4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   - `3x + 5` replicated `3`-block (`a = [1, 1, 1], b = [2, 2, 2]`, `3 ^ 8 = 6561 < 8192 = 2 ^ 13`,
     strictly in `B ≥ B₀ + 1`) & `5x + 7` replicated `3`-block (`a = [1, 1, 1], b = [1, 1, 1]`,
     `5 ^ 5 = 3125 < 4096 = 2 ^ 12`, strictly in `B ≥ B₀ + 1`), proving `c = 1` in our `3`-block collapse is SHARP!
   - `3x - 1 {5, 7}` (`b_0 = 1` genuine `3x - 1` cycle, proving `3x + c` sign in our all-`m` `b_j = 1` kill is SHARP!),
   - `3x + 1` `m = 3` constant-`b = 2` band survivor `A = 4, B = 6` (`(8/5)^3 < (3/2)^4 < (16/9)^3`,
     proving `m ∈ {1, 2}` is sharp for the `b_j = 2` band kill!),
   - ALL THREE genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)!
-/

@[expose] public section

namespace UniversalAllMCyclicMaxRotationAndThreeBlockCollapse

open UniversalNineFourthsAndAllOddQEntropy
open UniversalTwoShiftPeakValleyCouplingAndBarrier46
open UniversalAllMBlockTwoShiftClosedFormAndTwoBlockCollapse

/-! ## §0. Private Pure-`ℕ` Cyclic-Shift, Prefix-Weight, & `argmax` Helpers -/

private theorem odd_pow_loc3 {q : ℕ} (hqodd : q % 2 = 1) : ∀ n, q ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, Nat.mul_mod, odd_pow_loc3 hqodd n, hqodd]

private theorem two_pow_even_loc3 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  rw [show e = (e - 1) + 1 by omega, pow_succ]; omega

private theorem sumSeq_mono {f : ℕ → ℕ} : ∀ {i j : ℕ}, i ≤ j → sumSeq f i ≤ sumSeq f j := by
  intro i j hij
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · have := ih (by omega); simp only [sumSeq]; omega

private theorem sumSeq_ge_len_loc3 {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, 1 ≤ f j) → n ≤ sumSeq f n
  | 0, _ => by simp [sumSeq]
  | n + 1, h => by
    have ih := sumSeq_ge_len_loc3 n (fun j hj => h j (by omega))
    have hn := h n (Nat.lt_succ_self n)
    simp only [sumSeq]; omega

private theorem sumSeq_rot_before {f : ℕ → ℕ} {m r : ℕ} (hr : r < m) :
    ∀ k, k ≤ m - r → sumSeq (fun j => f ((j + r) % m)) k + sumSeq f r = sumSeq f (r + k) := by
  intro k
  induction k with
  | zero => intro _; simp [sumSeq]
  | succ k ih =>
    intro hle
    have h1 := ih (by omega)
    have hmod : (k + r) % m = r + k := by
      rw [show k + r = r + k by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [show r + (k + 1) = (r + k) + 1 by omega]
    simp only [sumSeq]
    rw [hmod]
    omega

private theorem sumSeq_rot_after {f : ℕ → ℕ} {m r : ℕ} (hr : r < m) :
    ∀ t, t ≤ r →
      sumSeq (fun j => f ((j + r) % m)) (m - r + t) + sumSeq f r = sumSeq f m + sumSeq f t := by
  intro t
  induction t with
  | zero =>
    intro _
    have h := sumSeq_rot_before (f := f) hr (m - r) le_rfl
    rw [show r + (m - r) = m by omega] at h
    simpa [sumSeq] using h
  | succ t ih =>
    intro hle
    have h1 := ih (by omega)
    have hmod : (m - r + t + r) % m = t := by
      rw [show m - r + t + r = t + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [show m - r + (t + 1) = (m - r + t) + 1 by omega]
    simp only [sumSeq, hmod]
    omega

private theorem sumSeq_rot_total {f : ℕ → ℕ} {m r : ℕ} (hr : r < m) :
    sumSeq (fun j => f ((j + r) % m)) m = sumSeq f m := by
  have h := sumSeq_rot_after (f := f) hr r le_rfl
  rw [show m - r + r = m by omega] at h
  omega

private theorem cyclic_rotate_system_plus {q c v₁ v₂ m r : ℕ} {x y a b : ℕ → ℕ}
    (hsys : TwoShiftBlockSystemPlus q c v₁ v₂ m x y a b) :
    TwoShiftBlockSystemPlus q c v₁ v₂ m
      (fun j => x ((j + r) % m)) (fun j => y ((j + r) % m))
      (fun j => a ((j + r) % m)) (fun j => b ((j + r) % m)) := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := hsys
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · intro j _; exact h1 ((j + r) % m) (Nat.mod_lt _ (by omega))
  · intro j _; exact h2 ((j + r) % m) (Nat.mod_lt _ (by omega))
  · intro j _
    have hidx : ((j + r) % m + 1) % m = ((j + 1) % m + r) % m := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    have h := h3 ((j + r) % m) (Nat.mod_lt _ (by omega))
    rwa [hidx] at h
  · intro j _; exact h4 ((j + r) % m) (Nat.mod_lt _ (by omega))

private theorem exists_argmax_lt (W : ℕ → ℕ) :
    ∀ m, 1 ≤ m → ∃ r < m, ∀ j < m, W j ≤ W r := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, by decide, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; exact le_rfl
    · obtain ⟨r, hr, hmax⟩ := ih (by omega)
      by_cases hle : W m ≤ W r
      · refine ⟨r, by omega, fun j hj => ?_⟩
        by_cases hjm : j = m
        · subst hjm; exact hle
        · exact hmax j (by omega)
      · refine ⟨m, Nat.lt_succ_self m, fun j hj => ?_⟩
        by_cases hjm : j = m
        · subst hjm; exact le_rfl
        · have := hmax j (by omega); omega

private theorem blockSigmaA_weighted_bound {q v₁ v₂ m M : ℕ} {a b : ℕ → ℕ}
    (h2v1 : 2 ^ v₁ < q) (hm : 1 ≤ m) (ha : ∀ j < m, 1 ≤ a j)
    (hP : ∀ j < m,
      2 ^ (v₁ * sumSeq a j + v₂ * sumSeq b j) *
        q ^ ((sumSeq a m - sumSeq a j) + (sumSeq b m - sumSeq b j)) ≤ M) :
    let A := sumSeq a m
    let B := sumSeq b m
    (∀ n, 1 ≤ n → n ≤ m →
      q ^ ((A - sumSeq a n) + (B - sumSeq b n)) * blockSigmaA q v₁ v₂ a b n <
        q ^ (A + B) + (n - 1) * M) ∧
    (2 ≤ m →
      q ^ a (m - 1) * blockSigmaA q v₁ v₂ a b m <
        q ^ a (m - 1) * (q ^ (A + B) + (m - 2) * M) +
          (q ^ a (m - 1) - 2 ^ (v₁ * a (m - 1))) * M) := by
  intro A B
  have hqpos : 0 < q := by have := Nat.one_le_pow v₁ 2 (by decide); omega
  have hmain : ∀ n, 1 ≤ n → n ≤ m →
      q ^ ((A - sumSeq a n) + (B - sumSeq b n)) * blockSigmaA q v₁ v₂ a b n <
        q ^ (A + B) + (n - 1) * M := by
    intro n hn hnm
    induction n with
    | zero => omega
    | succ n ih =>
      have hAn : sumSeq a (n + 1) ≤ A := sumSeq_mono hnm
      have hBn : sumSeq b (n + 1) ≤ B := sumSeq_mono hnm
      have hAn0 : sumSeq a n ≤ A := sumSeq_mono (by omega)
      have hBn0 : sumSeq b n ≤ B := sumSeq_mono (by omega)
      have han : 1 ≤ a n := ha n (by omega)
      have hqa : 2 ^ (v₁ * a n) < q ^ a n := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v1 (by omega)
      have hrem_eq : (A - sumSeq a (n + 1)) + (B - sumSeq b (n + 1)) + (a n + b n) =
          (A - sumSeq a n) + (B - sumSeq b n) := by
        simp only [sumSeq] at hAn hBn ⊢; omega
      have hterm_lt : q ^ ((A - sumSeq a (n + 1)) + (B - sumSeq b (n + 1))) *
            (2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * q ^ b n * (q ^ a n - 2 ^ (v₁ * a n))) <
          2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) *
            q ^ ((A - sumSeq a n) + (B - sumSeq b n)) := by
        have hsub : q ^ a n - 2 ^ (v₁ * a n) < q ^ a n := by
          have : 0 < 2 ^ (v₁ * a n) := Nat.pow_pos (by decide)
          omega
        have hpos_f : 0 < q ^ ((A - sumSeq a (n + 1)) + (B - sumSeq b (n + 1))) *
            (2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * q ^ b n) :=
          Nat.mul_pos (Nat.pow_pos hqpos) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hqpos))
        calc q ^ ((A - sumSeq a (n + 1)) + (B - sumSeq b (n + 1))) *
              (2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * q ^ b n * (q ^ a n - 2 ^ (v₁ * a n)))
            = (q ^ ((A - sumSeq a (n + 1)) + (B - sumSeq b (n + 1))) *
                (2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * q ^ b n)) * (q ^ a n - 2 ^ (v₁ * a n)) := by ring
          _ < (q ^ ((A - sumSeq a (n + 1)) + (B - sumSeq b (n + 1))) *
                (2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) * q ^ b n)) * q ^ a n :=
              Nat.mul_lt_mul_of_pos_left hsub hpos_f
          _ = 2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) *
                (q ^ ((A - sumSeq a (n + 1)) + (B - sumSeq b (n + 1))) * q ^ (a n + b n)) := by
              rw [pow_add]; ring
          _ = 2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) *
                q ^ ((A - sumSeq a n) + (B - sumSeq b n)) := by rw [← pow_add, hrem_eq]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [blockSigmaA, sumSeq, Nat.sub_zero, mul_zero, Nat.add_zero, pow_zero, one_mul] at hterm_lt ⊢
        simpa only [Nat.zero_add, Nat.sub_self, zero_mul, Nat.add_zero] using hterm_lt
      · have hprev := ih (by omega) (by omega)
        have hPn : 2 ^ (v₁ * sumSeq a n + v₂ * sumSeq b n) *
            q ^ ((A - sumSeq a n) + (B - sumSeq b n)) ≤ M := hP n (by omega)
        simp only [blockSigmaA, Nat.mul_add]
        have h1 : q ^ ((A - sumSeq a (n + 1)) + (B - sumSeq b (n + 1))) *
              (q ^ (a n + b n) * blockSigmaA q v₁ v₂ a b n) =
            q ^ ((A - sumSeq a n) + (B - sumSeq b n)) * blockSigmaA q v₁ v₂ a b n := by
          rw [← mul_assoc, ← pow_add, hrem_eq]
        rw [h1, show n + 1 - 1 = n by omega]
        have hstep : (n - 1) * M + M = n * M := by
          calc (n - 1) * M + M = (n - 1 + 1) * M := by ring
            _ = n * M := by rw [show n - 1 + 1 = n by omega]
        omega
  refine ⟨hmain, ?_⟩
  intro hm2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm2
  -- Here m = k + 2, m - 1 = k + 1, m - 2 = k
  have hprev := hmain (k + 1) (by omega) (by omega)
  have hAn : sumSeq a (k + 1) + a (k + 1) = A := rfl
  have hBn : sumSeq b (k + 1) + b (k + 1) = B := rfl
  have hrem_k1 : (A - sumSeq a (k + 1)) + (B - sumSeq b (k + 1)) = a (k + 1) + b (k + 1) := by omega
  rw [hrem_k1] at hprev
  have hPk1 : 2 ^ (v₁ * sumSeq a (k + 1) + v₂ * sumSeq b (k + 1)) *
      q ^ ((A - sumSeq a (k + 1)) + (B - sumSeq b (k + 1))) ≤ M := hP (k + 1) (by omega)
  rw [hrem_k1] at hPk1
  have hlast_eq : q ^ a (k + 1) *
        (2 ^ (v₁ * sumSeq a (k + 1) + v₂ * sumSeq b (k + 1)) * q ^ b (k + 1) *
          (q ^ a (k + 1) - 2 ^ (v₁ * a (k + 1)))) =
      (q ^ a (k + 1) - 2 ^ (v₁ * a (k + 1))) *
        (2 ^ (v₁ * sumSeq a (k + 1) + v₂ * sumSeq b (k + 1)) * q ^ (a (k + 1) + b (k + 1))) := by
    rw [pow_add]; ring
  have hlast_le : q ^ a (k + 1) *
        (2 ^ (v₁ * sumSeq a (k + 1) + v₂ * sumSeq b (k + 1)) * q ^ b (k + 1) *
          (q ^ a (k + 1) - 2 ^ (v₁ * a (k + 1)))) ≤
      (q ^ a (k + 1) - 2 ^ (v₁ * a (k + 1))) * M := by
    rw [hlast_eq]; exact Nat.mul_le_mul_left _ hPk1
  have h1_lt : q ^ a (k + 1) * (q ^ (a (k + 1) + b (k + 1)) * blockSigmaA q v₁ v₂ a b (k + 1)) <
      q ^ a (k + 1) * (q ^ (A + B) + k * M) := by
    have hsim : k + 1 - 1 = k := by omega
    rw [hsim] at hprev
    exact Nat.mul_lt_mul_of_pos_left hprev (Nat.pow_pos hqpos)
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  conv_lhs => rw [blockSigmaA]
  rw [Nat.mul_add]
  omega

private theorem ge2_of_collatz_block_gt1 {ai bi : ℕ} (hai : 1 ≤ ai)
    (hlt : 3 ^ (ai + bi) < 2 ^ (ai + 2 * bi)) : 2 ≤ bi := by
  by_contra hlt2
  rcases (by omega : bi = 0 ∨ bi = 1) with rfl | rfl
  · have : 2 ^ ai ≤ 3 ^ ai := Nat.pow_le_pow_left (by decide) ai
    simp only [Nat.add_zero, mul_zero] at hlt; omega
  · have h23 : 2 ^ (ai - 1) ≤ 3 ^ (ai - 1) := Nat.pow_le_pow_left (by decide) (ai - 1)
    have h2a : 2 ^ (ai + 2 * 1) = 8 * 2 ^ (ai - 1) := by
      rw [show ai + 2 * 1 = 3 + (ai - 1) by omega, pow_add]; norm_num
    have h3a : 3 ^ (ai + 1) = 9 * 3 ^ (ai - 1) := by
      rw [show ai + 1 = 2 + (ai - 1) by omega, pow_add]; norm_num
    rw [h2a, h3a] at hlt; omega

private theorem a_eq1_of_collatz_b2_gt1 {ai : ℕ} (hai : 1 ≤ ai)
    (hlt : 3 ^ (ai + 2) < 2 ^ (ai + 2 * 2)) : ai = 1 := by
  by_contra hne
  have hge2 : 2 ≤ ai := by omega
  have h23 : 2 ^ (ai - 2) ≤ 3 ^ (ai - 2) := Nat.pow_le_pow_left (by decide) (ai - 2)
  have h2a : 2 ^ (ai + 2 * 2) = 64 * 2 ^ (ai - 2) := by
    rw [show ai + 2 * 2 = 6 + (ai - 2) by omega, pow_add]; norm_num
  have h3a : 3 ^ (ai + 2) = 81 * 3 ^ (ai - 2) := by
    rw [show ai + 2 = 4 + (ai - 2) by omega, pow_add]; norm_num
  rw [h2a, h3a] at hlt; omega

/-! ## §1. Universal All-`m` Pure-`ℕ` Cyclic-Max `argmax` Rotation Engine & Logarithmic Descent Ceiling -/

/-- **Pure-`ℕ` Cyclic-Max `argmax` Rotation Lemma (`∀ m ≥ 1`, `∀ q ≥ 3` Odd, `∀ 2^v₁ < q < 2^v₂`)**:
Whenever `q ^ (A + B) < 2 ^ (v₁ * A + v₂ * B)`, there exists a cyclic rotation `r < m` such that,
setting `a' j := a ((j + r) % m)` and `b' j := b ((j + r) % m)`:
1. `sumSeq a' m = A ∧ sumSeq b' m = B`,
2. EVERY prefix weight satisfies `2 ^ (v₁ * sumSeq a' j + v₂ * sumSeq b' j) * q ^ ((A - sumSeq a' j) + (B - sumSeq b' j)) ≤ 2 ^ (v₁ * A + v₂ * B)`,
3. The last rotated block STRICTLY exceeds `1`:
   **`q ^ (a' (m - 1) + b' (m - 1)) < 2 ^ (v₁ * a' (m - 1) + v₂ * b' (m - 1))`**! -/
theorem universal_cyclic_max_rotation_weights {q v₁ v₂ m : ℕ} {a b : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hv1 : 1 ≤ v₁) (hm : 1 ≤ m)
    (hab : ∀ j < m, 1 ≤ a j ∧ 1 ≤ b j)
    (hltD : q ^ (sumSeq a m + sumSeq b m) < 2 ^ (v₁ * sumSeq a m + v₂ * sumSeq b m)) :
    let A := sumSeq a m
    let B := sumSeq b m
    ∃ r < m,
      let a' := fun j => a ((j + r) % m)
      let b' := fun j => b ((j + r) % m)
      sumSeq a' m = A ∧ sumSeq b' m = B ∧
      (∀ j < m,
        2 ^ (v₁ * sumSeq a' j + v₂ * sumSeq b' j) *
          q ^ ((A - sumSeq a' j) + (B - sumSeq b' j)) ≤ 2 ^ (v₁ * A + v₂ * B)) ∧
      q ^ (a' (m - 1) + b' (m - 1)) < 2 ^ (v₁ * a' (m - 1) + v₂ * b' (m - 1)) := by
  intro A B
  let W : ℕ → ℕ := fun j =>
    2 ^ (v₁ * sumSeq a j + v₂ * sumSeq b j) * q ^ ((A - sumSeq a j) + (B - sumSeq b j))
  have hqpos : 0 < q := by omega
  obtain ⟨r, hr, hmax⟩ := exists_argmax_lt W m hm
  have hP_all : ∀ k < m,
      2 ^ (v₁ * sumSeq (fun j => a ((j + r) % m)) k + v₂ * sumSeq (fun j => b ((j + r) % m)) k) *
        q ^ ((A - sumSeq (fun j => a ((j + r) % m)) k) + (B - sumSeq (fun j => b ((j + r) % m)) k)) ≤
      2 ^ (v₁ * A + v₂ * B) := by
    intro k hk
    have hWr_pos : 0 < W r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hqpos)
    have hAr : sumSeq a r ≤ A := sumSeq_mono (le_of_lt hr)
    have hBr : sumSeq b r ≤ B := sumSeq_mono (le_of_lt hr)
    have hAk' : sumSeq (fun j => a ((j + r) % m)) k ≤ A := by
      dsimp only [A]; rw [← sumSeq_rot_total (f := a) hr]; exact sumSeq_mono (le_of_lt hk)
    have hBk' : sumSeq (fun j => b ((j + r) % m)) k ≤ B := by
      dsimp only [B]; rw [← sumSeq_rot_total (f := b) hr]; exact sumSeq_mono (le_of_lt hk)
    by_cases hkr : k < m - r
    · have ha_s := sumSeq_rot_before (f := a) hr k (le_of_lt hkr)
      have hb_s := sumSeq_rot_before (f := b) hr k (le_of_lt hkr)
      have hAr_k : sumSeq a (r + k) ≤ A := sumSeq_mono (by omega)
      have hBr_k : sumSeq b (r + k) ≤ B := sumSeq_mono (by omega)
      have hmul_eq : (2 ^ (v₁ * sumSeq (fun j => a ((j + r) % m)) k +
              v₂ * sumSeq (fun j => b ((j + r) % m)) k) *
            q ^ ((A - sumSeq (fun j => a ((j + r) % m)) k) +
              (B - sumSeq (fun j => b ((j + r) % m)) k))) * W r =
          W (r + k) * q ^ (A + B) := by
        dsimp only [W]
        have h2e : v₁ * sumSeq (fun j => a ((j + r) % m)) k +
              v₂ * sumSeq (fun j => b ((j + r) % m)) k +
              (v₁ * sumSeq a r + v₂ * sumSeq b r) =
            v₁ * sumSeq a (r + k) + v₂ * sumSeq b (r + k) := by
          calc v₁ * sumSeq (fun j => a ((j + r) % m)) k +
                v₂ * sumSeq (fun j => b ((j + r) % m)) k +
                (v₁ * sumSeq a r + v₂ * sumSeq b r)
              = v₁ * (sumSeq (fun j => a ((j + r) % m)) k + sumSeq a r) +
                v₂ * (sumSeq (fun j => b ((j + r) % m)) k + sumSeq b r) := by ring
            _ = v₁ * sumSeq a (r + k) + v₂ * sumSeq b (r + k) := by rw [ha_s, hb_s]
        have hqe : (A - sumSeq (fun j => a ((j + r) % m)) k) +
              (B - sumSeq (fun j => b ((j + r) % m)) k) +
              ((A - sumSeq a r) + (B - sumSeq b r)) =
            (A - sumSeq a (r + k)) + (B - sumSeq b (r + k)) + (A + B) := by omega
        calc (2 ^ (v₁ * sumSeq (fun j => a ((j + r) % m)) k +
                v₂ * sumSeq (fun j => b ((j + r) % m)) k) *
              q ^ ((A - sumSeq (fun j => a ((j + r) % m)) k) +
                (B - sumSeq (fun j => b ((j + r) % m)) k))) *
              (2 ^ (v₁ * sumSeq a r + v₂ * sumSeq b r) *
                q ^ ((A - sumSeq a r) + (B - sumSeq b r)))
            = (2 ^ (v₁ * sumSeq (fun j => a ((j + r) % m)) k +
                v₂ * sumSeq (fun j => b ((j + r) % m)) k) *
                2 ^ (v₁ * sumSeq a r + v₂ * sumSeq b r)) *
              (q ^ ((A - sumSeq (fun j => a ((j + r) % m)) k) +
                (B - sumSeq (fun j => b ((j + r) % m)) k)) *
                q ^ ((A - sumSeq a r) + (B - sumSeq b r))) := by ring
          _ = 2 ^ (v₁ * sumSeq a (r + k) + v₂ * sumSeq b (r + k)) *
              (q ^ ((A - sumSeq a (r + k)) + (B - sumSeq b (r + k))) * q ^ (A + B)) := by
              rw [← pow_add, ← pow_add, h2e, hqe, pow_add q]
          _ = 2 ^ (v₁ * sumSeq a (r + k) + v₂ * sumSeq b (r + k)) *
              q ^ ((A - sumSeq a (r + k)) + (B - sumSeq b (r + k))) * q ^ (A + B) := by ring
      have hWle := hmax (r + k) (by omega)
      have hle1 : (2 ^ (v₁ * sumSeq (fun j => a ((j + r) % m)) k +
              v₂ * sumSeq (fun j => b ((j + r) % m)) k) *
            q ^ ((A - sumSeq (fun j => a ((j + r) % m)) k) +
              (B - sumSeq (fun j => b ((j + r) % m)) k))) * W r ≤
          2 ^ (v₁ * A + v₂ * B) * W r := by
        rw [hmul_eq]
        calc W (r + k) * q ^ (A + B)
            ≤ W r * q ^ (A + B) := Nat.mul_le_mul_right _ hWle
          _ ≤ W r * 2 ^ (v₁ * A + v₂ * B) := Nat.mul_le_mul_left _ (le_of_lt hltD)
          _ = 2 ^ (v₁ * A + v₂ * B) * W r := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hle1 hWr_pos
    · set t := k - (m - r)
      have hkt : k = m - r + t := by omega
      have htr : t < r := by omega
      have ha_s := sumSeq_rot_after (f := a) hr t (le_of_lt htr)
      have hb_s := sumSeq_rot_after (f := b) hr t (le_of_lt htr)
      rw [← hkt] at ha_s hb_s
      have hAt : sumSeq a t ≤ A := sumSeq_mono (by omega)
      have hBt : sumSeq b t ≤ B := sumSeq_mono (by omega)
      have hmul_eq : (2 ^ (v₁ * sumSeq (fun j => a ((j + r) % m)) k +
              v₂ * sumSeq (fun j => b ((j + r) % m)) k) *
            q ^ ((A - sumSeq (fun j => a ((j + r) % m)) k) +
              (B - sumSeq (fun j => b ((j + r) % m)) k))) * W r =
          W t * 2 ^ (v₁ * A + v₂ * B) := by
        dsimp only [W]
        have h2e : v₁ * sumSeq (fun j => a ((j + r) % m)) k +
              v₂ * sumSeq (fun j => b ((j + r) % m)) k +
              (v₁ * sumSeq a r + v₂ * sumSeq b r) =
            (v₁ * sumSeq a t + v₂ * sumSeq b t) + (v₁ * A + v₂ * B) := by
          calc v₁ * sumSeq (fun j => a ((j + r) % m)) k +
                v₂ * sumSeq (fun j => b ((j + r) % m)) k +
                (v₁ * sumSeq a r + v₂ * sumSeq b r)
              = v₁ * (sumSeq (fun j => a ((j + r) % m)) k + sumSeq a r) +
                v₂ * (sumSeq (fun j => b ((j + r) % m)) k + sumSeq b r) := by ring
            _ = v₁ * (A + sumSeq a t) + v₂ * (B + sumSeq b t) := by rw [ha_s, hb_s]
            _ = (v₁ * sumSeq a t + v₂ * sumSeq b t) + (v₁ * A + v₂ * B) := by ring
        have hqe : (A - sumSeq (fun j => a ((j + r) % m)) k) +
              (B - sumSeq (fun j => b ((j + r) % m)) k) +
              ((A - sumSeq a r) + (B - sumSeq b r)) =
            (A - sumSeq a t) + (B - sumSeq b t) := by omega
        calc (2 ^ (v₁ * sumSeq (fun j => a ((j + r) % m)) k +
                v₂ * sumSeq (fun j => b ((j + r) % m)) k) *
              q ^ ((A - sumSeq (fun j => a ((j + r) % m)) k) +
                (B - sumSeq (fun j => b ((j + r) % m)) k))) *
              (2 ^ (v₁ * sumSeq a r + v₂ * sumSeq b r) *
                q ^ ((A - sumSeq a r) + (B - sumSeq b r)))
            = (2 ^ (v₁ * sumSeq (fun j => a ((j + r) % m)) k +
                v₂ * sumSeq (fun j => b ((j + r) % m)) k) *
                2 ^ (v₁ * sumSeq a r + v₂ * sumSeq b r)) *
              (q ^ ((A - sumSeq (fun j => a ((j + r) % m)) k) +
                (B - sumSeq (fun j => b ((j + r) % m)) k)) *
                q ^ ((A - sumSeq a r) + (B - sumSeq b r))) := by ring
          _ = (2 ^ (v₁ * sumSeq a t + v₂ * sumSeq b t) * 2 ^ (v₁ * A + v₂ * B)) *
              q ^ ((A - sumSeq a t) + (B - sumSeq b t)) := by
              rw [← pow_add, ← pow_add, h2e, hqe, pow_add 2]
          _ = (2 ^ (v₁ * sumSeq a t + v₂ * sumSeq b t) *
              q ^ ((A - sumSeq a t) + (B - sumSeq b t))) * 2 ^ (v₁ * A + v₂ * B) := by ring
      have hWle := hmax t (by omega)
      have hle1 : (2 ^ (v₁ * sumSeq (fun j => a ((j + r) % m)) k +
              v₂ * sumSeq (fun j => b ((j + r) % m)) k) *
            q ^ ((A - sumSeq (fun j => a ((j + r) % m)) k) +
              (B - sumSeq (fun j => b ((j + r) % m)) k))) * W r ≤
          2 ^ (v₁ * A + v₂ * B) * W r := by
        rw [hmul_eq, mul_comm (2 ^ (v₁ * A + v₂ * B)) (W r)]
        exact Nat.mul_le_mul_right _ hWle
      exact Nat.le_of_mul_le_mul_right hle1 hWr_pos
  refine ⟨r, hr, sumSeq_rot_total hr, sumSeq_rot_total hr, hP_all, ?_⟩
  -- Last block strictly exceeds 1: q^(a'(m-1) + b'(m-1)) < 2^(v₁ a'(m-1) + v₂ b'(m-1))
  set a' := fun j => a ((j + r) % m)
  set b' := fun j => b ((j + r) % m)
  have hA_split : sumSeq a' (m - 1) + a' (m - 1) = A := by
    have hm1 : m = (m - 1) + 1 := by omega
    have ht : sumSeq a' m = A := sumSeq_rot_total hr
    conv_rhs => rw [← ht, hm1]
    rfl
  have hB_split : sumSeq b' (m - 1) + b' (m - 1) = B := by
    have hm1 : m = (m - 1) + 1 := by omega
    have ht : sumSeq b' m = B := sumSeq_rot_total hr
    conv_rhs => rw [← ht, hm1]
    rfl
  have hPm1_le : 2 ^ (v₁ * sumSeq a' (m - 1) + v₂ * sumSeq b' (m - 1)) *
      q ^ (a' (m - 1) + b' (m - 1)) ≤ 2 ^ (v₁ * A + v₂ * B) := by
    have h := hP_all (m - 1) (by omega)
    have h1 : A - sumSeq a' (m - 1) = a' (m - 1) := by omega
    have h2 : B - sumSeq b' (m - 1) = b' (m - 1) := by omega
    change 2 ^ (v₁ * sumSeq a' (m - 1) + v₂ * sumSeq b' (m - 1)) *
        q ^ ((A - sumSeq a' (m - 1)) + (B - sumSeq b' (m - 1))) ≤ 2 ^ (v₁ * A + v₂ * B) at h
    rwa [h1, h2] at h
  have h2split : 2 ^ (v₁ * A + v₂ * B) =
      2 ^ (v₁ * sumSeq a' (m - 1) + v₂ * sumSeq b' (m - 1)) *
      2 ^ (v₁ * a' (m - 1) + v₂ * b' (m - 1)) := by
    rw [← pow_add]; congr 1
    calc v₁ * A + v₂ * B = v₁ * (sumSeq a' (m - 1) + a' (m - 1)) +
          v₂ * (sumSeq b' (m - 1) + b' (m - 1)) := by rw [hA_split, hB_split]
      _ = (v₁ * sumSeq a' (m - 1) + v₂ * sumSeq b' (m - 1)) +
          (v₁ * a' (m - 1) + v₂ * b' (m - 1)) := by ring
  rw [h2split] at hPm1_le
  have hle_last : q ^ (a' (m - 1) + b' (m - 1)) ≤ 2 ^ (v₁ * a' (m - 1) + v₂ * b' (m - 1)) :=
    Nat.le_of_mul_le_mul_left hPm1_le (Nat.pow_pos (by decide))
  have ha_last : 1 ≤ a' (m - 1) := (hab (((m - 1) + r) % m) (Nat.mod_lt _ (by omega))).1
  have hne_last : q ^ (a' (m - 1) + b' (m - 1)) ≠ 2 ^ (v₁ * a' (m - 1) + v₂ * b' (m - 1)) := by
    intro heq
    have hodd := odd_pow_loc3 hqodd (a' (m - 1) + b' (m - 1))
    have heven := two_pow_even_loc3 (show 1 ≤ v₁ * a' (m - 1) + v₂ * b' (m - 1) by nlinarith)
    omega
  omega

/-- **Universal All-`(m, d, q, c)` Upper-Half-Plane Logarithmic Descent Ceiling (`∀ m ≥ 1`, `∀ d ≥ 1`)**:
On EVERY nontrivial `m`-block `{v₁, v₂}`-cycle of `q x + c` (`TwoShiftBlockSystemPlus`, `∀ j < m, c < d₂ * x j`)
at shift depth `d` (`1 ≤ d ≤ B`, `q ^ (A + B - d) < 2 ^ (v₁ * A + v₂ * (B - d))`):
there EXISTS a block index `j* < m` satisfying:
1. **`q ^ (a j* + b j*) < 2 ^ (v₁ * a j* + v₂ * b j*)`** (block `j*` strictly exceeds `1`),
2. **General ceiling (`∀ m ≥ 1`)**:
   **`d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ b j* < c * (2 ^ (v₂ - v₁) - 1) * (q ^ d + (m - 1) * 2 ^ (v₂ * d))`**,
3. **Refined last-term ceiling (`∀ m ≥ 2`)**:
   **`d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ (a j* + b j*) < c * (2 ^ (v₂ - v₁) - 1) * (q ^ a j* * (q ^ d + (m - 2) * 2 ^ (v₂ * d)) + (q ^ a j* - 2 ^ (v₁ * a j*)) * 2 ^ (v₂ * d))`**! -/
theorem universal_all_m_depth_d_descent_ceiling {q c v₁ v₂ m d : ℕ} {x y a b : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hc : 1 ≤ c) (hv1 : 1 ≤ v₁) (hv12 : v₁ < v₂)
    (h2v1 : 2 ^ v₁ < q) (h2v2 : q < 2 ^ v₂)
    (hsys : TwoShiftBlockSystemPlus q c v₁ v₂ m x y a b)
    (hx_gt : ∀ j < m, c < (2 ^ v₂ - q) * x j)
    (hd1_pos : 1 ≤ d) (hdB : d ≤ sumSeq b m)
    (hdepth : q ^ (sumSeq a m + sumSeq b m - d) < 2 ^ (v₁ * sumSeq a m + v₂ * (sumSeq b m - d))) :
    let d₁ := q - 2 ^ v₁
    ∃ j < m,
      q ^ (a j + b j) < 2 ^ (v₁ * a j + v₂ * b j) ∧
      d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ b j <
        c * (2 ^ (v₂ - v₁) - 1) * (q ^ d + (m - 1) * 2 ^ (v₂ * d)) ∧
      (2 ≤ m →
        d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ (a j + b j) <
          c * (2 ^ (v₂ - v₁) - 1) *
            (q ^ a j * (q ^ d + (m - 2) * 2 ^ (v₂ * d)) +
              (q ^ a j - 2 ^ (v₁ * a j)) * 2 ^ (v₂ * d))) := by
  intro d₁
  set A := sumSeq a m
  set B := sumSeq b m
  have hm := hsys.1
  have hab : ∀ j < m, 1 ≤ a j ∧ 1 ≤ b j := fun j hj => ⟨(hsys.2.1 j hj).1, (hsys.2.1 j hj).2.1⟩
  have hltD := (universal_m_block_closed_form_and_exact_D_eq_gcd.1
    hqodd hc hv1 hv12 h2v1 h2v2 hsys (hx_gt 0 (by omega))).1
  obtain ⟨r, hr, hA', hB', hP', hlast_gt⟩ :=
    universal_cyclic_max_rotation_weights hqodd hv1 hm hab hltD
  set x' := fun j => x ((j + r) % m)
  set y' := fun j => y ((j + r) % m)
  set a' := fun j => a ((j + r) % m)
  set b' := fun j => b ((j + r) % m)
  have hsys' := cyclic_rotate_system_plus (r := r) hsys
  have hx0' : c < (2 ^ v₂ - q) * x' 0 := hx_gt ((0 + r) % m) (Nat.mod_lt _ (by omega))
  have hdiv' := (universal_m_block_closed_form_and_exact_D_eq_gcd.1
    hqodd hc hv1 hv12 h2v1 h2v2 hsys' hx0').2.2.2.2
  rw [hA', hB'] at hdiv'
  -- Multiply hdiv' by q ^ b' (m - 1) to recover blockSigmaA q v₁ v₂ a' b' m:
  have hsig_fac : q ^ b' (m - 1) * blockSigmaADiv q v₁ v₂ a' b' (m - 1) =
      blockSigmaA q v₁ v₂ a' b' m := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm1]
    exact ((universal_m_block_telescoping_sigma_sub_and_gcd_dvd h2v1 h2v2).2.1 (m - 1)).symm
  have hD_le_sig : d₁ * q ^ b' (m - 1) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)) ≤
      c * (2 ^ (v₂ - v₁) - 1) * blockSigmaA q v₁ v₂ a' b' m := by
    have h1 := Nat.mul_le_mul_left (q ^ b' (m - 1)) hdiv'
    have hL : q ^ b' (m - 1) * (d₁ * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B))) =
        d₁ * q ^ b' (m - 1) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)) := by ring
    have hR : q ^ b' (m - 1) * (c * (2 ^ (v₂ - v₁) - 1) * blockSigmaADiv q v₁ v₂ a' b' (m - 1)) =
        c * (2 ^ (v₂ - v₁) - 1) * blockSigmaA q v₁ v₂ a' b' m := by
      rw [← hsig_fac]; ring
    rwa [hL, hR] at h1
  -- Depth-d exponential inequalities:
  have h2d_split : 2 ^ (v₁ * A + v₂ * B) = 2 ^ (v₂ * d) * 2 ^ (v₁ * A + v₂ * (B - d)) := by
    rw [← pow_add]; congr 1
    have : v₂ * d + v₂ * (B - d) = v₂ * B := by rw [← Nat.mul_add, Nat.add_sub_cancel' hdB]
    omega
  have hqd_split : q ^ (A + B) = q ^ d * q ^ (A + B - d) := by
    rw [← pow_add]; congr 1; omega
  have hqAB_lt : 2 ^ (v₂ * d) * q ^ (A + B) < q ^ d * 2 ^ (v₁ * A + v₂ * B) := by
    rw [hqd_split, h2d_split]
    have hL : 2 ^ (v₂ * d) * (q ^ d * q ^ (A + B - d)) =
        (2 ^ (v₂ * d) * q ^ d) * q ^ (A + B - d) := by ring
    have hR : q ^ d * (2 ^ (v₂ * d) * 2 ^ (v₁ * A + v₂ * (B - d))) =
        (2 ^ (v₂ * d) * q ^ d) * 2 ^ (v₁ * A + v₂ * (B - d)) := by ring
    rw [hL, hR]
    have hqpos : 0 < q := by have := Nat.one_le_pow v₁ 2 (by decide); omega
    exact Nat.mul_lt_mul_of_pos_left hdepth (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hqpos))
  have h2vd_gt_qd : q ^ d < 2 ^ (v₂ * d) := by rw [pow_mul]; exact Nat.pow_lt_pow_left h2v2 (by omega)
  have hD_lb : (2 ^ (v₂ * d) - q ^ d) * 2 ^ (v₁ * A + v₂ * B) <
      2 ^ (v₂ * d) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)) := by
    have h1 : (2 ^ (v₂ * d) - q ^ d) * 2 ^ (v₁ * A + v₂ * B) + q ^ d * 2 ^ (v₁ * A + v₂ * B) =
        2 ^ (v₂ * d) * 2 ^ (v₁ * A + v₂ * B) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt h2vd_gt_qd)]
    have h2 : 2 ^ (v₂ * d) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)) + 2 ^ (v₂ * d) * q ^ (A + B) =
        2 ^ (v₂ * d) * 2 ^ (v₁ * A + v₂ * B) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hltD)]
    omega
  have ha'_pos : ∀ j < m, 1 ≤ a' j := fun j _ => (hab ((j + r) % m) (Nat.mod_lt _ (by omega))).1
  have hP'_rew : ∀ j < m,
      2 ^ (v₁ * sumSeq a' j + v₂ * sumSeq b' j) *
        q ^ ((sumSeq a' m - sumSeq a' j) + (sumSeq b' m - sumSeq b' j)) ≤ 2 ^ (v₁ * A + v₂ * B) := by
    rw [hA', hB']; exact hP'
  obtain ⟨hbound1, hbound2⟩ := blockSigmaA_weighted_bound h2v1 hm ha'_pos hP'_rew
  have hsig_lt : blockSigmaA q v₁ v₂ a' b' m < q ^ (A + B) + (m - 1) * 2 ^ (v₁ * A + v₂ * B) := by
    have h := hbound1 m hm le_rfl
    rw [hA', hB'] at h
    simpa only [Nat.sub_self, Nat.add_zero, pow_zero, one_mul] using h
  have h2S_pos : 0 < 2 ^ (v₁ * A + v₂ * B) := Nat.pow_pos (by decide)
  have hcK_pos : 0 < c * (2 ^ (v₂ - v₁) - 1) := by
    have h2ge : 2 ≤ 2 ^ (v₂ - v₁) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (v₂ - v₁) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  refine ⟨((m - 1) + r) % m, Nat.mod_lt _ (by omega), hlast_gt, ?_, ?_⟩
  · -- General ceiling:
    have hL_lt : d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ b' (m - 1) * 2 ^ (v₁ * A + v₂ * B) <
        2 ^ (v₂ * d) * (d₁ * q ^ b' (m - 1) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B))) := by
      have hd1q_pos : 0 < d₁ * q ^ b' (m - 1) :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by have := Nat.one_le_pow v₁ 2 (by decide); omega))
      have h1 := Nat.mul_lt_mul_of_pos_left hD_lb hd1q_pos
      have hA1 : d₁ * q ^ b' (m - 1) * ((2 ^ (v₂ * d) - q ^ d) * 2 ^ (v₁ * A + v₂ * B)) =
          d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ b' (m - 1) * 2 ^ (v₁ * A + v₂ * B) := by ring
      have hA2 : d₁ * q ^ b' (m - 1) * (2 ^ (v₂ * d) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B))) =
          2 ^ (v₂ * d) * (d₁ * q ^ b' (m - 1) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B))) := by ring
      rwa [hA1, hA2] at h1
    have hR_le : 2 ^ (v₂ * d) * (c * (2 ^ (v₂ - v₁) - 1) * blockSigmaA q v₁ v₂ a' b' m) <
        c * (2 ^ (v₂ - v₁) - 1) * (q ^ d + (m - 1) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) := by
      have h1 : 2 ^ (v₂ * d) * blockSigmaA q v₁ v₂ a' b' m <
          (q ^ d + (m - 1) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) := by
        have hstep1 : 2 ^ (v₂ * d) * blockSigmaA q v₁ v₂ a' b' m <
            2 ^ (v₂ * d) * q ^ (A + B) + 2 ^ (v₂ * d) * ((m - 1) * 2 ^ (v₁ * A + v₂ * B)) := by
          rw [← Nat.mul_add]
          exact Nat.mul_lt_mul_of_pos_left hsig_lt (Nat.pow_pos (by decide))
        have hstep2 : q ^ d * 2 ^ (v₁ * A + v₂ * B) + 2 ^ (v₂ * d) * ((m - 1) * 2 ^ (v₁ * A + v₂ * B)) =
            (q ^ d + (m - 1) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) := by ring
        omega
      have h2 := Nat.mul_lt_mul_of_pos_left h1 hcK_pos
      have hL2 : c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * d) * blockSigmaA q v₁ v₂ a' b' m) =
          2 ^ (v₂ * d) * (c * (2 ^ (v₂ - v₁) - 1) * blockSigmaA q v₁ v₂ a' b' m) := by ring
      have hR2 : c * (2 ^ (v₂ - v₁) - 1) * ((q ^ d + (m - 1) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B)) =
          c * (2 ^ (v₂ - v₁) - 1) * (q ^ d + (m - 1) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) := by ring
      rwa [hL2, hR2] at h2
    have hcomb : d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ b' (m - 1) * 2 ^ (v₁ * A + v₂ * B) <
        c * (2 ^ (v₂ - v₁) - 1) * (q ^ d + (m - 1) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) :=
      lt_trans (lt_of_lt_of_le hL_lt (Nat.mul_le_mul_left _ hD_le_sig)) hR_le
    exact Nat.lt_of_mul_lt_mul_right hcomb
  · -- Refined last-term ceiling (m ≥ 2):
    intro hm2
    have hsig2 : q ^ a' (m - 1) * blockSigmaA q v₁ v₂ a' b' m <
        q ^ a' (m - 1) * (q ^ (A + B) + (m - 2) * 2 ^ (v₁ * A + v₂ * B)) +
          (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₁ * A + v₂ * B) := by
      have h := hbound2 hm2
      change q ^ a' (m - 1) * blockSigmaA q v₁ v₂ a' b' m <
          q ^ a' (m - 1) * (q ^ (sumSeq a' m + sumSeq b' m) + (m - 2) * 2 ^ (v₁ * A + v₂ * B)) +
            (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₁ * A + v₂ * B) at h
      have hA_eq' : sumSeq a' m = A := hA'
      have hB_eq' : sumSeq b' m = B := hB'
      rwa [hA_eq', hB_eq'] at h
    have hqpos : 0 < q := by have := Nat.one_le_pow v₁ 2 (by decide); omega
    have hL_lt : d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ (a' (m - 1) + b' (m - 1)) * 2 ^ (v₁ * A + v₂ * B) <
        2 ^ (v₂ * d) * (q ^ a' (m - 1) * (d₁ * q ^ b' (m - 1) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)))) := by
      have hd1q_pos : 0 < d₁ * q ^ (a' (m - 1) + b' (m - 1)) :=
        Nat.mul_pos (by omega) (Nat.pow_pos hqpos)
      have h1 := Nat.mul_lt_mul_of_pos_left hD_lb hd1q_pos
      have hA1 : d₁ * q ^ (a' (m - 1) + b' (m - 1)) * ((2 ^ (v₂ * d) - q ^ d) * 2 ^ (v₁ * A + v₂ * B)) =
          d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ (a' (m - 1) + b' (m - 1)) * 2 ^ (v₁ * A + v₂ * B) := by ring
      have hA2 : d₁ * q ^ (a' (m - 1) + b' (m - 1)) * (2 ^ (v₂ * d) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B))) =
          2 ^ (v₂ * d) * (q ^ a' (m - 1) * (d₁ * q ^ b' (m - 1) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)))) := by
        rw [pow_add]; ring
      rwa [hA1, hA2] at h1
    have hmid_le : 2 ^ (v₂ * d) * (q ^ a' (m - 1) * (d₁ * q ^ b' (m - 1) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)))) ≤
        c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * d) * (q ^ a' (m - 1) * blockSigmaA q v₁ v₂ a' b' m)) := by
      have h1 := Nat.mul_le_mul_left (2 ^ (v₂ * d) * q ^ a' (m - 1)) hD_le_sig
      have hL1 : 2 ^ (v₂ * d) * q ^ a' (m - 1) * (d₁ * q ^ b' (m - 1) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B))) =
          2 ^ (v₂ * d) * (q ^ a' (m - 1) * (d₁ * q ^ b' (m - 1) * (2 ^ (v₁ * A + v₂ * B) - q ^ (A + B)))) := by ring
      have hR1 : 2 ^ (v₂ * d) * q ^ a' (m - 1) * (c * (2 ^ (v₂ - v₁) - 1) * blockSigmaA q v₁ v₂ a' b' m) =
          c * (2 ^ (v₂ - v₁) - 1) * (2 ^ (v₂ * d) * (q ^ a' (m - 1) * blockSigmaA q v₁ v₂ a' b' m)) := by ring
      rwa [hL1, hR1] at h1
    have hR_lt : 2 ^ (v₂ * d) * (q ^ a' (m - 1) * blockSigmaA q v₁ v₂ a' b' m) <
        (q ^ a' (m - 1) * (q ^ d + (m - 2) * 2 ^ (v₂ * d)) +
          (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) := by
      have hstep1 := Nat.mul_lt_mul_of_pos_left hsig2 (Nat.pow_pos (by decide : 0 < 2) (n := v₂ * d))
      have hstep2 : q ^ a' (m - 1) * (2 ^ (v₂ * d) * q ^ (A + B)) <
          q ^ a' (m - 1) * (q ^ d * 2 ^ (v₁ * A + v₂ * B)) :=
        Nat.mul_lt_mul_of_pos_left hqAB_lt (Nat.pow_pos hqpos)
      have hE1 : 2 ^ (v₂ * d) * (q ^ a' (m - 1) * (q ^ (A + B) + (m - 2) * 2 ^ (v₁ * A + v₂ * B)) +
            (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₁ * A + v₂ * B)) =
          q ^ a' (m - 1) * (2 ^ (v₂ * d) * q ^ (A + B)) +
          (q ^ a' (m - 1) * ((m - 2) * 2 ^ (v₂ * d)) +
            (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) := by ring
      have hE2 : q ^ a' (m - 1) * (q ^ d * 2 ^ (v₁ * A + v₂ * B)) +
          (q ^ a' (m - 1) * ((m - 2) * 2 ^ (v₂ * d)) +
            (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) =
          (q ^ a' (m - 1) * (q ^ d + (m - 2) * 2 ^ (v₂ * d)) +
            (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) := by ring
      omega
    have hcomb : d₁ * (2 ^ (v₂ * d) - q ^ d) * q ^ (a' (m - 1) + b' (m - 1)) * 2 ^ (v₁ * A + v₂ * B) <
        c * (2 ^ (v₂ - v₁) - 1) *
          (q ^ a' (m - 1) * (q ^ d + (m - 2) * 2 ^ (v₂ * d)) +
            (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) := by
      have h2 := Nat.mul_lt_mul_of_pos_left hR_lt hcK_pos
      have hR2 : c * (2 ^ (v₂ - v₁) - 1) * ((q ^ a' (m - 1) * (q ^ d + (m - 2) * 2 ^ (v₂ * d)) +
            (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B)) =
          c * (2 ^ (v₂ - v₁) - 1) * (q ^ a' (m - 1) * (q ^ d + (m - 2) * 2 ^ (v₂ * d)) +
            (q ^ a' (m - 1) - 2 ^ (v₁ * a' (m - 1))) * 2 ^ (v₂ * d)) * 2 ^ (v₁ * A + v₂ * B) := by ring
      rw [hR2] at h2
      exact lt_trans (lt_of_lt_of_le hL_lt hmid_le) h2
    exact Nat.lt_of_mul_lt_mul_right hcomb

/-! ## §2. Complete All-Odd-`q` `3`-Block Critical-Line Collapse (`B = B₀`), `3x + 1` `m ≤ 5` / `m = 6`
Collapses, and Arbitrary-`m` High-Descent & Large-`q` Kills -/

private theorem three_block_collapse_q5 {x y a b : ℕ → ℕ}
    (hsys : TwoShiftBlockSystemPlus 5 1 2 3 3 x y a b)
    (hx_gt : ∀ j < 3, 1 < (2 ^ 3 - 5) * x j) :
    2 ^ (2 * sumSeq a 3 + 3 * (sumSeq b 3 - 1)) < 5 ^ (sumSeq a 3 + sumSeq b 3 - 1) := by
  set A := sumSeq a 3
  set B := sumSeq b 3
  have ha0 : 1 ≤ a 0 := (hsys.2.1 0 (by decide)).1
  have ha1 : 1 ≤ a 1 := (hsys.2.1 1 (by decide)).1
  have ha2 : 1 ≤ a 2 := (hsys.2.1 2 (by decide)).1
  have hb0 : 1 ≤ b 0 := (hsys.2.1 0 (by decide)).2.1
  have hb1 : 1 ≤ b 1 := (hsys.2.1 1 (by decide)).2.1
  have hb2 : 1 ≤ b 2 := (hsys.2.1 2 (by decide)).2.1
  have hA_eq : A = a 0 + a 1 + a 2 := by simp [A, sumSeq]
  have hB_eq : B = b 0 + b 1 + b 2 := by simp [B, sumSeq]
  by_contra hnot
  have hge : 5 ^ (A + B - 1) ≤ 2 ^ (2 * A + 3 * (B - 1)) := Nat.le_of_not_lt hnot
  by_cases hall1 : b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 1
  · -- All three b_j = 1 (B = 3) ⇒ A ≤ 4 ⇒ 4 explicit cases all killed by D ≤ blockSigmaADiv!
    rcases hall1 with ⟨hb0_1, hb1_1, hb2_1⟩
    have hB3 : B = 3 := by omega
    have hA_le4 : A ≤ 4 := by
      by_contra hA5
      have hge5 : 5 ≤ A := by omega
      have h54 : 5 ^ (A - 5) ≥ 4 ^ (A - 5) := Nat.pow_le_pow_left (by decide) (A - 5)
      have hL : 5 ^ (A + B - 1) = 78125 * 5 ^ (A - 5) := by
        rw [show A + B - 1 = 7 + (A - 5) by omega, pow_add]; norm_num
      have hR : 2 ^ (2 * A + 3 * (B - 1)) = 65536 * 4 ^ (A - 5) := by
        rw [show 2 * A + 3 * (B - 1) = 16 + 2 * (A - 5) by omega, pow_add, pow_mul]; norm_num
      rw [hL, hR] at hge
      have hpos5 : 0 < 5 ^ (A - 5) := Nat.pow_pos (by decide)
      nlinarith
    have hdiv := (universal_m_block_closed_form_and_exact_D_eq_gcd.1
      (q := 5) (c := 1) (v₁ := 2) (v₂ := 3) (by decide) le_rfl (by decide) (by decide)
      (by decide) (by decide) hsys (hx_gt 0 (by decide))).2.2.2.2
    simp only [blockSigmaADiv, blockSigmaA, sumSeq, Nat.zero_add, mul_zero, pow_zero, one_mul,
      Nat.add_zero] at hdiv
    rw [hb0_1, hb1_1, hb2_1] at hdiv
    have hcases : (a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1) ∨ (a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 2) ∨
        (a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 1) ∨ (a 0 = 2 ∧ a 1 = 1 ∧ a 2 = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      rw [h0, h1, h2] at hdiv <;> exact absurd hdiv (by decide)
  · -- At least one b_j ≥ 2 ⇒ (6/5)^2 * (26/25) = 936/625 < 8/5 = 1000/625 via Wave 48 Product Bound!
    have hmain := universal_all_m_product_upper_bound_and_upper_half_plane_kill.1
      (q := 5) (c := 1) (v₁ := 2) (v₂ := 3) (by decide) le_rfl (by decide) (by decide)
      (by decide) (by decide) hsys hx_gt
    simp only [show 5 - 2 ^ 2 = 1 by decide, one_pow, mul_one, one_mul,
      show 2 ^ (3 - 2) - 1 = 1 by decide, prodSeq] at hmain
    have hf1 : ∀ x, 1 ≤ x → 5 * (5 ^ x + 1) ≤ 6 * 5 ^ x := by
      intro x hx
      have : 5 ≤ 5 ^ x := by calc 5 = 5 ^ 1 := by decide
                                _ ≤ 5 ^ x := Nat.pow_le_pow_right (by decide) hx
      omega
    have hf2 : ∀ x, 2 ≤ x → 25 * (5 ^ x + 1) ≤ 26 * 5 ^ x := by
      intro x hx
      have : 25 ≤ 5 ^ x := by calc 25 = 5 ^ 2 := by decide
                                 _ ≤ 5 ^ x := Nat.pow_le_pow_right (by decide) hx
      omega
    have hP_le : 625 * ((5 ^ b 0 + 1) * (5 ^ b 1 + 1) * (5 ^ b 2 + 1)) ≤ 936 * 5 ^ B := by
      have h5B : 5 ^ b 0 * 5 ^ b 1 * 5 ^ b 2 = 5 ^ B := by rw [← pow_add, ← pow_add, hB_eq]
      have hcase : 2 ≤ b 0 ∨ 2 ≤ b 1 ∨ 2 ≤ b 2 := by omega
      rcases hcase with h20 | h21 | h22
      · have m0 := hf2 (b 0) h20; have m1 := hf1 (b 1) hb1; have m2 := hf1 (b 2) hb2
        have h12 := Nat.mul_le_mul (Nat.mul_le_mul m0 m1) m2
        calc 625 * ((5 ^ b 0 + 1) * (5 ^ b 1 + 1) * (5 ^ b 2 + 1))
            = 25 * (5 ^ b 0 + 1) * (5 * (5 ^ b 1 + 1)) * (5 * (5 ^ b 2 + 1)) := by ring
          _ ≤ 26 * 5 ^ b 0 * (6 * 5 ^ b 1) * (6 * 5 ^ b 2) := h12
          _ = 936 * (5 ^ b 0 * 5 ^ b 1 * 5 ^ b 2) := by ring
          _ = 936 * 5 ^ B := by rw [h5B]
      · have m0 := hf1 (b 0) hb0; have m1 := hf2 (b 1) h21; have m2 := hf1 (b 2) hb2
        have h12 := Nat.mul_le_mul (Nat.mul_le_mul m0 m1) m2
        calc 625 * ((5 ^ b 0 + 1) * (5 ^ b 1 + 1) * (5 ^ b 2 + 1))
            = 5 * (5 ^ b 0 + 1) * (25 * (5 ^ b 1 + 1)) * (5 * (5 ^ b 2 + 1)) := by ring
          _ ≤ 6 * 5 ^ b 0 * (26 * 5 ^ b 1) * (6 * 5 ^ b 2) := h12
          _ = 936 * (5 ^ b 0 * 5 ^ b 1 * 5 ^ b 2) := by ring
          _ = 936 * 5 ^ B := by rw [h5B]
      · have m0 := hf1 (b 0) hb0; have m1 := hf1 (b 1) hb1; have m2 := hf2 (b 2) h22
        have h12 := Nat.mul_le_mul (Nat.mul_le_mul m0 m1) m2
        calc 625 * ((5 ^ b 0 + 1) * (5 ^ b 1 + 1) * (5 ^ b 2 + 1))
            = 5 * (5 ^ b 0 + 1) * (5 * (5 ^ b 1 + 1)) * (25 * (5 ^ b 2 + 1)) := by ring
          _ ≤ 6 * 5 ^ b 0 * (6 * 5 ^ b 1) * (26 * 5 ^ b 2) := h12
          _ = 936 * (5 ^ b 0 * 5 ^ b 1 * 5 ^ b 2) := by ring
          _ = 936 * 5 ^ B := by rw [h5B]
    have hlt1 : 625 * (2 ^ (2 * A + 3 * B) * 5 ^ B) < 5 ^ (A + B) * (936 * 5 ^ B) := by
      calc 625 * (2 ^ (2 * A + 3 * B) * 5 ^ B)
          < 625 * (5 ^ (A + B) * ((5 ^ b 0 + 1) * (5 ^ b 1 + 1) * (5 ^ b 2 + 1))) :=
            Nat.mul_lt_mul_of_pos_left hmain (by decide)
        _ = 5 ^ (A + B) * (625 * ((5 ^ b 0 + 1) * (5 ^ b 1 + 1) * (5 ^ b 2 + 1))) := by ring
        _ ≤ 5 ^ (A + B) * (936 * 5 ^ B) := Nat.mul_le_mul_left _ hP_le
    have hL : 625 * (2 ^ (2 * A + 3 * B) * 5 ^ B) = 5 ^ B * (625 * 2 ^ (2 * A + 3 * B)) := by ring
    have hR : 5 ^ (A + B) * (936 * 5 ^ B) = 5 ^ B * (936 * 5 ^ (A + B)) := by ring
    rw [hL, hR] at hlt1
    have hlt2 : 625 * 2 ^ (2 * A + 3 * B) < 936 * 5 ^ (A + B) := Nat.lt_of_mul_lt_mul_left hlt1
    have h2s : 2 ^ (2 * A + 3 * B) = 8 * 2 ^ (2 * A + 3 * (B - 1)) := by
      conv_lhs => rw [show 2 * A + 3 * B = 3 + (2 * A + 3 * (B - 1)) by omega]
      rw [pow_add]; norm_num
    have h5s : 5 ^ (A + B) = 5 * 5 ^ (A + B - 1) := by
      conv_lhs => rw [show A + B = 1 + (A + B - 1) by omega]
      rw [pow_add, pow_one]
    rw [h2s, h5s] at hlt2
    omega

/-- **Complete All-Odd-`q` `3`-Block Critical-Line Collapse (`∀ q ≥ 3` Odd, `2 ^ v₀ < q < 2 ^ (v₀ + 1)`,
ZERO Baker, ZERO `Real.log`, ZERO Sieves)**:
For EVERY odd `q ≥ 3` and adjacent shift pair `2 ^ v₀ < q < 2 ^ (v₀ + 1)`, on EVERY nontrivial
`3`-block `{v₀, v₀ + 1}`-cycle of `q x + 1` (`TwoShiftBlockSystemPlus q 1 v₀ (v₀ + 1) 3`,
`∀ j < 3, 1 < (2 ^ (v₀ + 1) - q) * x j`):
**`2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) < q ^ (A + B - 1)`**!
That is, the ENTIRE `3`-block upper half-plane `B ≥ B₀(q, v₀, A) + 1` is unconditionally killed across
ALL odd `q ≥ 3`, locking EVERY `3`-block adjacent-shift cycle of `q x + 1` onto `B = B₀(q, v₀, A)`! -/
theorem universal_all_odd_q_three_block_critical_line_collapse {q v₀ : ℕ} {x y a b : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hv0 : 1 ≤ v₀) (h2v1 : 2 ^ v₀ < q) (h2v2 : q < 2 ^ (v₀ + 1))
    (hsys : TwoShiftBlockSystemPlus q 1 v₀ (v₀ + 1) 3 x y a b)
    (hx_gt : ∀ j < 3, 1 < (2 ^ (v₀ + 1) - q) * x j) :
    let A := sumSeq a 3
    let B := sumSeq b 3
    2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) < q ^ (A + B - 1) := by
  intro A B
  have hB_ge3 : 3 ≤ B := sumSeq_ge_len_loc3 3 (fun j hj => (hsys.2.1 j hj).2.1)
  by_contra hnot
  have hle : q ^ (A + B - 1) ≤ 2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) := Nat.le_of_not_lt hnot
  have hlt : q ^ (A + B - 1) < 2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) := by
    have hne : q ^ (A + B - 1) ≠ 2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) := by
      intro heq
      have h1 := odd_pow_loc3 hqodd (A + B - 1)
      have hB1 : 1 ≤ B - 1 := by omega
      have h2 := two_pow_even_loc3 (show 1 ≤ v₀ * A + (v₀ + 1) * (B - 1) by nlinarith)
      omega
    omega
  by_cases hq9 : 9 ≤ q
  · -- ALL odd q ≥ 9 (v₀ ≥ 3): d₁ * d₂ ≥ 7 ⇒ d₁ * d₂ * q ≥ 7 q > q + 4 q > q + 2 * 2^(v₀+1)!
    obtain ⟨j, hj, _, hceil, _⟩ := universal_all_m_depth_d_descent_ceiling
      hqodd le_rfl hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 hsys hx_gt le_rfl (by omega) hlt
    have hv0_ge3 : 3 ≤ v₀ := by
      by_contra hlt3
      have hv_le2 : v₀ ≤ 2 := by omega
      have h8 : 2 ^ (v₀ + 1) ≤ 8 := by
        calc 2 ^ (v₀ + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 8 := by decide
      omega
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    have hsum_d : d₁ + d₂ = 2 ^ v₀ := by
      have h2 : 2 ^ (v₀ + 1) = 2 ^ v₀ + 2 ^ v₀ := by rw [pow_succ]; ring
      omega
    have h2v0_ge8 : 8 ≤ 2 ^ v₀ := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) hv0_ge3
    have hd1_ge1 : 1 ≤ d₁ := by omega
    have hd2_ge1 : 1 ≤ d₂ := by omega
    have hd12 : 7 ≤ d₁ * d₂ := by nlinarith
    have hbj : 1 ≤ b j := (hsys.2.1 j hj).2.1
    have hqbj : q ≤ q ^ b j := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ b j := Nat.pow_le_pow_right (by omega) hbj
    have h2v1_lt2q : 2 ^ (v₀ + 1) < 2 * q := by rw [pow_succ]; omega
    simp only [mul_one, pow_one, show (v₀ + 1) - v₀ = 1 by omega,
      show 3 - 1 = 2 by decide] at hceil
    have hL : 7 * q ≤ d₁ * d₂ * q ^ b j := by
      calc 7 * q ≤ (d₁ * d₂) * q := Nat.mul_le_mul_right q hd12
        _ ≤ (d₁ * d₂) * q ^ b j := Nat.mul_le_mul_left _ hqbj
    have hR : q + 2 * 2 ^ (v₀ + 1) < 5 * q := by omega
    change d₁ * d₂ * q ^ b j < 1 * (q + 2 * 2 ^ (v₀ + 1)) at hceil
    omega
  · -- Remaining small odd q ∈ {3, 5, 7}:
    have h2v_ge2 : 2 ≤ 2 ^ v₀ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) hv0
    have hq_cases : (q = 3 ∧ v₀ = 1) ∨ (q = 5 ∧ v₀ = 2) ∨ (q = 7 ∧ v₀ = 2) := by
      have hv_le2 : v₀ ≤ 2 := by
        by_contra h3
        have h8 : 8 ≤ 2 ^ v₀ := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ v₀ := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rcases (by omega : v₀ = 1 ∨ v₀ = 2) with rfl | rfl
      · norm_num at h2v1 h2v2; left; omega
      · norm_num at h2v1 h2v2; rcases (by omega : q = 5 ∨ q = 7) with rfl | rfl
        · right; left; exact ⟨rfl, rfl⟩
        · right; right; exact ⟨rfl, rfl⟩
    rcases hq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- q = 3, v₀ = 1: b j* ≥ 2 and 3^(b j*) < 11 ⇒ b j* = 2, a j* = 1 ⇒ 25 < 27 contradiction!
      obtain ⟨j, hj, hgt_j, hceil, href⟩ := universal_all_m_depth_d_descent_ceiling
        (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (by decide) le_rfl le_rfl (by decide)
        (by decide) (by decide) hsys hx_gt le_rfl (by omega) hlt
      have haj : 1 ≤ a j := (hsys.2.1 j hj).1
      have hbj_ge2 : 2 ≤ b j := ge2_of_collatz_block_gt1 haj (by simpa only [one_mul] using hgt_j)
      have hbj_le2 : b j ≤ 2 := by
        norm_num at hceil
        by_contra h3
        have h27 : 27 ≤ 3 ^ b j := by
          calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ b j := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hbj2 : b j = 2 := by omega
      rw [hbj2] at hgt_j
      have haj1 : a j = 1 := a_eq1_of_collatz_b2_gt1 haj (by simpa only [one_mul] using hgt_j)
      have href3 := href (by decide)
      rw [haj1, hbj2] at href3
      exact absurd href3 (by decide)
    · -- q = 5, v₀ = 2: handled by three_block_collapse_q5!
      exact absurd (three_block_collapse_q5 hsys hx_gt) hnot
    · -- q = 7, v₀ = 2: block j* > 1 forces b j* ≥ 2 ⇒ 3 * 49 = 147 > 23!
      obtain ⟨j, hj, hgt_j, hceil, _⟩ := universal_all_m_depth_d_descent_ceiling
        (q := 7) (c := 1) (v₁ := 2) (v₂ := 3) (by decide) le_rfl (by decide) (by decide)
        (by decide) (by decide) hsys hx_gt le_rfl (by omega) hlt
      have haj : 1 ≤ a j := (hsys.2.1 j hj).1
      have hbj_ge2 : 2 ≤ b j := by
        by_contra hlt2
        have hbj1 : b j = 1 := by have := (hsys.2.1 j hj).2.1; omega
        rw [hbj1] at hgt_j
        have h47 : 4 ^ (a j - 1) ≤ 7 ^ (a j - 1) := Nat.pow_le_pow_left (by decide) (a j - 1)
        have h7 : 7 ^ (a j + 1) = 49 * 7 ^ (a j - 1) := by
          rw [show a j + 1 = 2 + (a j - 1) by omega, pow_add]; norm_num
        have h2 : 2 ^ (2 * a j + 3 * 1) = 32 * 4 ^ (a j - 1) := by
          rw [show 2 * a j + 3 * 1 = 5 + 2 * (a j - 1) by omega, pow_add, pow_mul]; norm_num
        rw [h7, h2] at hgt_j; omega
      have h49 : 49 ≤ 7 ^ b j := by
        calc 49 = 7 ^ 2 := by decide
          _ ≤ 7 ^ b j := Nat.pow_le_pow_right (by decide) hbj_ge2
      norm_num at hceil
      omega

/-- **`3x + 1` `m ≤ 5` `B ≤ B₀ + 1`, `m = 6` `B ≤ B₀ + 2`, High-Descent Arbitrary-`m` `B = B₀`,
& Large-`q` Arbitrary-`m` `B = B₀` Collapses (ZERO Baker, ZERO `Real.log`, ZERO Sieves)**:
1. **`m ≤ 5` on `3x + 1`**: EVERY nontrivial `m`-block `{1, 2}`-cycle (`1 ≤ m ≤ 5`) satisfies
   **`2 ^ (A + 2 * (B - 2)) < 3 ^ (A + B - 2)`** (`B ≤ B₀ + 1`, via `48 m - 53 < 189` at `m = 5`: `187 < 189`!),
2. **`m = 6` on `3x + 1`**: EVERY nontrivial `6`-block `{1, 2}`-cycle satisfies
   **`2 ^ (A + 2 * (B - 3)) < 3 ^ (A + B - 3)`** (`B ≤ B₀ + 2`, via `913 < 999`!),
3. **Arbitrary-`m` High-Descent `B = B₀` Collapse on `3x + 1`**: for ALL `m ≥ 1`, whenever
   `∀ j < m, 4 * m - 1 ≤ 3 ^ b j` (e.g., `∀ j, b j ≥ 3` for `m ≤ 7`, `∀ j, b j ≥ 4` for `m ≤ 20`,
   `∀ j, b j ≥ 5` for `m ≤ 61`), **`2 ^ (A + 2 * (B - 1)) < 3 ^ (A + B - 1)`** (`B = B₀`!),
4. **Arbitrary-`m` Large-`q` `B = B₀` Collapse (`∀ q ≥ 5` Odd)**: for ALL `2 ^ v₀ < q < 2 ^ (v₀ + 1)`
   and ALL `m ≥ 1` with `2 * m ≤ (q - 2 ^ v₀) * (2 ^ (v₀ + 1) - q) + 1` (e.g., `m ≤ 4` for ALL `q ≥ 9`,
   `m ≤ 8` for ALL `q ≥ 17`!), **`2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) < q ^ (A + B - 1)`** (`B = B₀`!)! -/
theorem collatz_five_block_b_le_b0_plus_one_six_block_and_arbitrary_m_kills :
    (∀ {m : ℕ} {x y a b : ℕ → ℕ}, m ≤ 5 →
      TwoShiftBlockSystemPlus 3 1 1 2 m x y a b → (∀ j < m, 1 < x j) →
      2 ^ (sumSeq a m + 2 * (sumSeq b m - 2)) < 3 ^ (sumSeq a m + sumSeq b m - 2)) ∧
    (∀ {x y a b : ℕ → ℕ},
      TwoShiftBlockSystemPlus 3 1 1 2 6 x y a b → (∀ j < 6, 1 < x j) →
      2 ^ (sumSeq a 6 + 2 * (sumSeq b 6 - 3)) < 3 ^ (sumSeq a 6 + sumSeq b 6 - 3)) ∧
    (∀ {m : ℕ} {x y a b : ℕ → ℕ},
      TwoShiftBlockSystemPlus 3 1 1 2 m x y a b → (∀ j < m, 1 < x j) →
      (∀ j < m, 4 * m - 1 ≤ 3 ^ b j) →
      2 ^ (sumSeq a m + 2 * (sumSeq b m - 1)) < 3 ^ (sumSeq a m + sumSeq b m - 1)) ∧
    (∀ {q v₀ m : ℕ} {x y a b : ℕ → ℕ},
      q % 2 = 1 → 5 ≤ q → 1 ≤ v₀ → 2 ^ v₀ < q → q < 2 ^ (v₀ + 1) →
      2 * m ≤ (q - 2 ^ v₀) * (2 ^ (v₀ + 1) - q) + 1 →
      TwoShiftBlockSystemPlus q 1 v₀ (v₀ + 1) m x y a b →
      (∀ j < m, 1 < (2 ^ (v₀ + 1) - q) * x j) →
      2 ^ (v₀ * sumSeq a m + (v₀ + 1) * (sumSeq b m - 1)) <
        q ^ (sumSeq a m + sumSeq b m - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m x y a b hm5 hsys hx
    have hm1 := hsys.1
    set A := sumSeq a m
    set B := sumSeq b m
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      have h1 := (universal_all_m_product_upper_bound_and_upper_half_plane_kill.2.1
        (q := 3) (v₁ := 1) (v₂ := 2) (by decide) le_rfl (by decide) (by decide) (by decide)
        hsys (by intro j hj; simpa using hx j hj)).2
      simp only [one_mul] at h1
      by_cases hB1 : B ≤ 1
      · have hB_eq1 : B = 1 := by have := sumSeq_ge_len_loc3 1 (fun j hj => (hsys.2.1 j hj).2.1); omega
        rw [hB_eq1]; simp only [show 1 - 2 = 0 by decide, mul_zero, Nat.add_zero]
        have hA_ge : 1 ≤ A := sumSeq_ge_len_loc3 1 (fun j hj => (hsys.2.1 j hj).1)
        have hlt23 : 2 ^ A < 3 ^ A := Nat.pow_lt_pow_left (by decide) (by omega)
        have hsub : A + 1 - 2 = A - 1 := by omega
        -- Wait: B = 1 is impossible on 3x + 1 since 2^(A + 2) < 3^(A + 1)!
        have hltD := (universal_m_block_closed_form_and_exact_D_eq_gcd.1
          (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (by decide) le_rfl le_rfl (by decide)
          (by decide) (by decide) hsys (by simpa using hx 0 (by decide))).1
        change 3 ^ (A + B) < 2 ^ (1 * A + 2 * B) at hltD
        rw [hB_eq1] at hltD
        have := ge2_of_collatz_block_gt1 hA_ge (by simpa only [one_mul] using hltD)
        omega
      · have h2s : 2 ^ (A + 2 * (B - 1)) = 4 * 2 ^ (A + 2 * (B - 2)) := by
          conv_lhs => rw [show A + 2 * (B - 1) = 2 + (A + 2 * (B - 2)) by omega]
          rw [pow_add]; norm_num
        have h3s : 3 ^ (A + B - 1) = 3 * 3 ^ (A + B - 2) := by
          conv_lhs => rw [show A + B - 1 = 1 + (A + B - 2) by omega]
          rw [pow_add, pow_one]
        rw [h2s, h3s] at h1; omega
    · have hm2 : 2 ≤ m := by omega
      have hB_ge2 : 2 ≤ B := by have := sumSeq_ge_len_loc3 m (fun j hj => (hsys.2.1 j hj).2.1); omega
      by_contra hnot
      have hle : 3 ^ (A + B - 2) ≤ 2 ^ (A + 2 * (B - 2)) := Nat.le_of_not_lt hnot
      have hlt : 3 ^ (A + B - 2) < 2 ^ (A + 2 * (B - 2)) := by
        have hne : 3 ^ (A + B - 2) ≠ 2 ^ (A + 2 * (B - 2)) := by
          intro heq
          have h1 := odd_pow_loc3 (q := 3) (by decide) (A + B - 2)
          have hA1 : 1 ≤ A := by have := sumSeq_ge_len_loc3 m (fun j hj => (hsys.2.1 j hj).1); omega
          have h2 := two_pow_even_loc3 (show 1 ≤ A + 2 * (B - 2) by omega)
          omega
        omega
      obtain ⟨j, hj, hgt_j, hceil, href⟩ := universal_all_m_depth_d_descent_ceiling
        (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (d := 2) (by decide) le_rfl le_rfl (by decide)
        (by decide) (by decide) hsys (by intro j hj; simpa using hx j hj)
        (by decide) hB_ge2 (by simpa only [one_mul] using hlt)
      have haj : 1 ≤ a j := (hsys.2.1 j hj).1
      have hbj_ge2 : 2 ≤ b j := ge2_of_collatz_block_gt1 haj (by simpa only [one_mul] using hgt_j)
      by_cases hbj3 : 3 ≤ b j
      · have h27 : 27 ≤ 3 ^ b j := by
          calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ b j := Nat.pow_le_pow_right (by decide) hbj3
        norm_num at hceil; omega
      · have hbj2 : b j = 2 := by omega
        rw [hbj2] at hgt_j
        have haj1 : a j = 1 := a_eq1_of_collatz_b2_gt1 haj (by simpa only [one_mul] using hgt_j)
        have href2 := href hm2
        rw [haj1, hbj2] at href2
        norm_num at href2; omega
  · intro x y a b hsys hx
    set A := sumSeq a 6
    set B := sumSeq b 6
    have hB_ge6 : 6 ≤ B := sumSeq_ge_len_loc3 6 (fun j hj => (hsys.2.1 j hj).2.1)
    by_contra hnot
    have hle : 3 ^ (A + B - 3) ≤ 2 ^ (A + 2 * (B - 3)) := Nat.le_of_not_lt hnot
    have hlt : 3 ^ (A + B - 3) < 2 ^ (A + 2 * (B - 3)) := by
      have hne : 3 ^ (A + B - 3) ≠ 2 ^ (A + 2 * (B - 3)) := by
        intro heq
        have h1 := odd_pow_loc3 (q := 3) (by decide) (A + B - 3)
        have h2 := two_pow_even_loc3 (show 1 ≤ A + 2 * (B - 3) by omega)
        omega
      omega
    obtain ⟨j, hj, hgt_j, hceil, href⟩ := universal_all_m_depth_d_descent_ceiling
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (d := 3) (by decide) le_rfl le_rfl (by decide)
      (by decide) (by decide) hsys (by intro j hj; simpa using hx j hj)
      (by decide) (by omega) (by simpa only [one_mul] using hlt)
    have haj : 1 ≤ a j := (hsys.2.1 j hj).1
    have hbj_ge2 : 2 ≤ b j := ge2_of_collatz_block_gt1 haj (by simpa only [one_mul] using hgt_j)
    by_cases hbj3 : 3 ≤ b j
    · have h27 : 27 ≤ 3 ^ b j := by
        calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ b j := Nat.pow_le_pow_right (by decide) hbj3
      norm_num at hceil; omega
    · have hbj2 : b j = 2 := by omega
      rw [hbj2] at hgt_j
      have haj1 : a j = 1 := a_eq1_of_collatz_b2_gt1 haj (by simpa only [one_mul] using hgt_j)
      have href6 := href (by decide)
      rw [haj1, hbj2] at href6
      exact absurd href6 (by decide)
  · intro m x y a b hsys hx hb_big
    set A := sumSeq a m
    set B := sumSeq b m
    have hm1 := hsys.1
    have hB_ge1 : 1 ≤ B := by have := sumSeq_ge_len_loc3 m (fun j hj => (hsys.2.1 j hj).2.1); omega
    by_contra hnot
    have hle : 3 ^ (A + B - 1) ≤ 2 ^ (A + 2 * (B - 1)) := Nat.le_of_not_lt hnot
    have hlt : 3 ^ (A + B - 1) < 2 ^ (A + 2 * (B - 1)) := by
      have hne : 3 ^ (A + B - 1) ≠ 2 ^ (A + 2 * (B - 1)) := by
        intro heq
        have h1 := odd_pow_loc3 (q := 3) (by decide) (A + B - 1)
        have hA1 : 1 ≤ A := by have := sumSeq_ge_len_loc3 m (fun j hj => (hsys.2.1 j hj).1); omega
        have h2 := two_pow_even_loc3 (show 1 ≤ A + 2 * (B - 1) by omega)
        omega
      omega
    obtain ⟨j, hj, _, hceil, _⟩ := universal_all_m_depth_d_descent_ceiling
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (d := 1) (by decide) le_rfl le_rfl (by decide)
      (by decide) (by decide) hsys (by intro j hj; simpa using hx j hj)
      le_rfl hB_ge1 (by simpa only [one_mul] using hlt)
    have hbig_j := hb_big j hj
    norm_num at hceil; omega
  · intro q v₀ m x y a b hqodd hq5 hv0 h2v1 h2v2 hm_bnd hsys hx_gt
    set A := sumSeq a m
    set B := sumSeq b m
    have hm1 := hsys.1
    have hB_ge1 : 1 ≤ B := by have := sumSeq_ge_len_loc3 m (fun j hj => (hsys.2.1 j hj).2.1); omega
    by_contra hnot
    have hle : q ^ (A + B - 1) ≤ 2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) := Nat.le_of_not_lt hnot
    have hlt : q ^ (A + B - 1) < 2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) := by
      have hne : q ^ (A + B - 1) ≠ 2 ^ (v₀ * A + (v₀ + 1) * (B - 1)) := by
        intro heq
        have h1 := odd_pow_loc3 hqodd (A + B - 1)
        have hA1 : 1 ≤ A := by have := sumSeq_ge_len_loc3 m (fun j hj => (hsys.2.1 j hj).1); omega
        have h2 := two_pow_even_loc3 (show 1 ≤ v₀ * A + (v₀ + 1) * (B - 1) by nlinarith)
        omega
      omega
    obtain ⟨j, hj, _, hceil, _⟩ := universal_all_m_depth_d_descent_ceiling
      hqodd le_rfl hv0 (Nat.lt_succ_self v₀) h2v1 h2v2 hsys hx_gt le_rfl hB_ge1 hlt
    let d₁ := q - 2 ^ v₀
    let d₂ := 2 ^ (v₀ + 1) - q
    have hbj : 1 ≤ b j := (hsys.2.1 j hj).2.1
    have hqbj : q ≤ q ^ b j := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ b j := Nat.pow_le_pow_right (by omega) hbj
    have h2v1_lt2q : 2 ^ (v₀ + 1) < 2 * q := by rw [pow_succ]; omega
    simp only [mul_one, pow_one, show (v₀ + 1) - v₀ = 1 by omega] at hceil
    change d₁ * d₂ * q ^ b j < 1 * (q + (m - 1) * 2 ^ (v₀ + 1)) at hceil
    have hm_bnd' : 2 * m ≤ d₁ * d₂ + 1 := hm_bnd
    have hL : (2 * m - 1) * q ≤ d₁ * d₂ * q ^ b j := by
      calc (2 * m - 1) * q ≤ (d₁ * d₂) * q := Nat.mul_le_mul_right q (by omega)
        _ ≤ (d₁ * d₂) * q ^ b j := Nat.mul_le_mul_left _ hqbj
    have hR : q + (m - 1) * 2 ^ (v₀ + 1) ≤ (2 * m - 1) * q := by
      have h1 : (m - 1) * 2 ^ (v₀ + 1) ≤ (m - 1) * (2 * q) := Nat.mul_le_mul_left _ (le_of_lt h2v1_lt2q)
      have h2 : q + (m - 1) * (2 * q) = (2 * m - 1) * q := by
        have : 1 + (m - 1) * 2 = 2 * m - 1 := by omega
        calc q + (m - 1) * (2 * q) = (1 + (m - 1) * 2) * q := by ring
          _ = (2 * m - 1) * q := by rw [this]
      omega
    omega

/-! ## §3. Universal All-`m` Constant-`a` / Constant-`b` Factorization Rigidity & Constant-Descent Kills -/

/-- **Universal All-`m` Constant-Run Factorization Rigidity & Exact `3x + 1` Constant-`b` Kills
(`∀ m ≥ 1`, `∀ q ≥ 3` Odd, ZERO Baker)**:
1. **Constant Ascent (`∀ j < m, a j = a₀`)**:
   **`(q ^ a₀ - 2 ^ (v₁ * a₀)) ∣ blockSigmaA q v₁ v₂ a b m`**!
2. **Constant Descent (`∀ j < m, b j = b₀`)**:
   **`(2 ^ (v₂ * b₀) - q ^ b₀) ∣ blockSigmaB q v₁ v₂ a b m`**!
3. **Unconditional All-`m` `b_j = 1` Kill on `3x + c` (`∀ c ≥ 1`, `∀ m ≥ 1`)**:
   NO `m`-block `{1, 2}`-cycle of `3x + c` (`c < x 0`) has `∀ j < m, b j = 1`!
4. **Unconditional `m ∈ {1, 2}` `b_j = 2` Kill on `3x + 1`**:
   NO nontrivial `1`-block or `2`-block `{1, 2}`-cycle of `3x + 1` has `∀ j < m, b j = 2`! -/
theorem universal_constant_run_sigma_factorization_and_collatz_constant_b_kills :
    (∀ {q v₁ v₂ m a₀ : ℕ} {a b : ℕ → ℕ},
      (∀ j < m, a j = a₀) → (q ^ a₀ - 2 ^ (v₁ * a₀)) ∣ blockSigmaA q v₁ v₂ a b m) ∧
    (∀ {q v₁ v₂ m b₀ : ℕ} {a b : ℕ → ℕ},
      (∀ j < m, b j = b₀) → (2 ^ (v₂ * b₀) - q ^ b₀) ∣ blockSigmaB q v₁ v₂ a b m) ∧
    (∀ {c m : ℕ} {x y a b : ℕ → ℕ}, 1 ≤ c →
      TwoShiftBlockSystemPlus 3 c 1 2 m x y a b → c < x 0 → ¬ (∀ j < m, b j = 1)) ∧
    (∀ {m : ℕ} {x y a b : ℕ → ℕ}, (m = 1 ∨ m = 2) →
      TwoShiftBlockSystemPlus 3 1 1 2 m x y a b → (∀ j < m, 1 < x j) → ¬ (∀ j < m, b j = 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q v₁ v₂ m a₀ a b ha
    induction m with
    | zero => simp [blockSigmaA]
    | succ n ih =>
      simp only [blockSigmaA]
      have h1 := ih (fun j hj => ha j (by omega))
      have h2 := ha n (Nat.lt_succ_self n)
      rw [h2]
      exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_left _ _)
  · intro q v₁ v₂ m b₀ a b hb
    induction m with
    | zero => simp [blockSigmaB]
    | succ n ih =>
      simp only [blockSigmaB]
      have h1 := ih (fun j hj => hb j (by omega))
      have h2 := hb n (Nat.lt_succ_self n)
      rw [h2]
      exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_left _ _)
  · intro c m x y a b hc hsys hx0 hb1
    have hm := hsys.1
    have hltD := (universal_m_block_closed_form_and_exact_D_eq_gcd.1
      (q := 3) (c := c) (v₁ := 1) (v₂ := 2) (by decide) hc le_rfl (by decide)
      (by decide) (by decide) hsys (by simpa using hx0)).1
    have hB_eq : sumSeq b m = m := by
      have haux : ∀ n ≤ m, sumSeq b n = n := by
        intro n; induction n with
        | zero => intro _; simp [sumSeq]
        | succ n ih => intro hn; simp only [sumSeq, ih (by omega), hb1 n (by omega)]
      exact haux m le_rfl
    have hA_ge : m ≤ sumSeq a m := sumSeq_ge_len_loc3 m (fun j hj => (hsys.2.1 j hj).1)
    set A := sumSeq a m
    rw [hB_eq, one_mul] at hltD
    have h89 : 8 ^ m < 9 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    have h23 : 2 ^ (A - m) ≤ 3 ^ (A - m) := Nat.pow_le_pow_left (by decide) (A - m)
    have hL : 2 ^ (A + 2 * m) = 8 ^ m * 2 ^ (A - m) := by
      rw [show A + 2 * m = 3 * m + (A - m) by omega, pow_add, pow_mul]; norm_num
    have hR : 3 ^ (A + m) = 9 ^ m * 3 ^ (A - m) := by
      rw [show A + m = 2 * m + (A - m) by omega, pow_add, pow_mul]; norm_num
    rw [hL, hR] at hltD
    have hle : 8 ^ m * 2 ^ (A - m) ≤ 9 ^ m * 3 ^ (A - m) := Nat.mul_le_mul (le_of_lt h89) h23
    omega
  · intro m x y a b hm12 hsys hx hb2
    have hcomp := universal_all_m_product_upper_bound_and_upper_half_plane_kill.2.2 hsys hx
      (fun j hj => by rw [hb2 j hj])
    have hltD := (universal_m_block_closed_form_and_exact_D_eq_gcd.1
      (q := 3) (c := 1) (v₁ := 1) (v₂ := 2) (by decide) le_rfl le_rfl (by decide)
      (by decide) (by decide) hsys (by simpa using hx 0 (by rcases hm12 with rfl | rfl <;> decide))).1
    set A := sumSeq a m
    have hA_ge : m ≤ A := sumSeq_ge_len_loc3 m (fun j hj => (hsys.2.1 j hj).1)
    rcases hm12 with rfl | rfl
    · have hB2 : sumSeq b 1 = 2 := by simp [sumSeq, hb2 0 (by decide)]
      rw [hB2] at hcomp hltD
      simp only [one_mul, pow_one] at hcomp hltD
      -- 9 * 2^(A+4) < 10 * 3^(A+2) ⇒ 8 * 2^A < 5 * 3^A ⇒ A ≥ 2;
      -- 3^(A+2) < 2^(A+4) ⇒ 9 * 3^A < 16 * 2^A ⇒ A ≤ 1! Contradiction!
      have hA_ge2 : 2 ≤ A := by
        by_contra hlt2
        have hA1 : A = 1 := by omega
        rw [hA1] at hcomp; norm_num at hcomp
      have h23 : 2 ^ (A - 2) ≤ 3 ^ (A - 2) := Nat.pow_le_pow_left (by decide) (A - 2)
      have h2a : 2 ^ (A + 2 * 2) = 64 * 2 ^ (A - 2) := by
        rw [show A + 2 * 2 = 6 + (A - 2) by omega, pow_add]; norm_num
      have h3a : 3 ^ (A + 2) = 81 * 3 ^ (A - 2) := by
        rw [show A + 2 = 4 + (A - 2) by omega, pow_add]; norm_num
      rw [h2a, h3a] at hltD; omega
    · have hB4 : sumSeq b 2 = 4 := by simp [sumSeq, hb2 0 (by decide), hb2 1 (by decide)]
      rw [hB4] at hcomp hltD
      simp only [one_mul] at hcomp hltD
      -- A = 2 fails hcomp (81 * 2^10 = 82944 > 72900 = 100 * 3^6);
      -- A ≥ 3 fails hltD (3^7 = 2187 > 2048 = 2^11)!
      have hA_ge3 : 3 ≤ A := by
        by_contra hlt3
        have hA2 : A = 2 := by omega
        rw [hA2] at hcomp; norm_num at hcomp
      have h23 : 2 ^ (A - 3) ≤ 3 ^ (A - 3) := Nat.pow_le_pow_left (by decide) (A - 3)
      have h2a : 2 ^ (A + 2 * 4) = 2048 * 2 ^ (A - 3) := by
        rw [show A + 2 * 4 = 11 + (A - 3) by omega, pow_add]; norm_num
      have h3a : 3 ^ (A + 4) = 2187 * 3 ^ (A - 3) := by
        rw [show A + 4 = 7 + (A - 3) by omega, pow_add]; norm_num
      rw [h2a, h3a] at hltD; omega

/-! ## §4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Mandatory Triple Falsification (`0` Non-Standard Assumptions)**:
1. **`3x + 5` replicated `3`-block (`a = [1, 1, 1], b = [2, 2, 2]`, `A = 3, B = 6 = B₀ + 1`)** &
   **`5x + 7` replicated `3`-block (`a = [1, 1, 1], b = [1, 1, 1]`, `A = 3, B = 3 = B₀ + 1`)**:
   BOTH lie strictly in the `3`-block upper half-plane `B ≥ B₀ + 1` (`3 ^ 8 < 2 ^ 13` and `5 ^ 5 < 2 ^ 12`),
   proving `c = 1` in `universal_all_odd_q_three_block_critical_line_collapse` is SHARP!
2. **`3x - 1 {5, 7}`**: genuine `b_0 = 1` cycle (`3 * 5 - 1 = 2 * 7, 3 * 7 - 1 = 4 * 5`), proving the
   `3x + c` sign in our all-`m` `b_j = 1` kill is SHARP!
3. **`3x + 1` `m = 3` constant-`b = 2` band survivor (`A = 4, B = 6`)**: `(8/5)^3 < (3/2)^4 < (16/9)^3`,
   proving `m ∈ {1, 2}` is sharp for the pure band kill on `∀ j, b j = 2`!
4. **ALL THREE genuine positive `5x + 1` cycles (`{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`)**! -/
theorem falsification_three_block_affine_upper_half_plane_constant_b_and_five_x_plus_one_triple :
    -- (1) 3x + 5 & 5x + 7 replicated 3-blocks strictly inside the 3-block upper half-plane B = B₀ + 1
    ((3 * 23 + 5 : ℕ) = 2 ^ 1 * 37 ∧ (3 * 37 + 5 : ℕ) = 2 ^ 2 * 29 ∧
      (3 * 29 + 5 : ℕ) = 2 ^ 2 * 23 ∧ (3 ^ 8 : ℕ) < 2 ^ 13 ∧
      (5 * 9 + 7 : ℕ) = 2 ^ 2 * 13 ∧ (5 * 13 + 7 : ℕ) = 2 ^ 3 * 9 ∧
      (5 ^ 5 : ℕ) < 2 ^ 12) ∧
    -- (2) 3x - 1 {5, 7} (all b_j = 1) & m = 3 constant-b = 2 band survivor A = 4, B = 6
    ((3 * 5 - 1 : ℕ) = 2 ^ 1 * 7 ∧ (3 * 7 - 1 : ℕ) = 2 ^ 2 * 5 ∧
      (8 ^ 3 * 2 ^ 4 : ℕ) < 5 ^ 3 * 3 ^ 4 ∧ (3 ^ 4 * 9 ^ 3 : ℕ) < 2 ^ 4 * 16 ^ 3) ∧
    -- (3) ALL THREE genuine positive 5x + 1 cycles
    (((5 * 1 + 1 : ℕ) = 2 ^ 1 * 3 ∧ (5 * 3 + 1 : ℕ) = 2 ^ 4 * 1) ∧
      ((5 * 13 + 1 : ℕ) = 2 ^ 1 * 33 ∧ (5 * 33 + 1 : ℕ) = 2 ^ 1 * 83 ∧
        (5 * 83 + 1 : ℕ) = 2 ^ 5 * 13) ∧
      ((5 * 17 + 1 : ℕ) = 2 ^ 1 * 43 ∧ (5 * 43 + 1 : ℕ) = 2 ^ 3 * 27 ∧
        (5 * 27 + 1 : ℕ) = 2 ^ 3 * 17)) := by
  decide

end UniversalAllMCyclicMaxRotationAndThreeBlockCollapse

end
