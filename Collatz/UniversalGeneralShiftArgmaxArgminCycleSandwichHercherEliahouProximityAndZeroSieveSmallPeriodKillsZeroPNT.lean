module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal General-Shift `argmax`/`argmin` Cycle-Weight Sandwich, Zero-Baker Two-Sided Hercher–Eliahou Minimum/Maximum Exponential Proximity, Upper-Strip Kills, and Zero-Sieve Small-Period `3x + 1` Exclusions (`∀ k ≥ 1`, `∀ v : ℕ → ℕ`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, BOTH `q x + c` & `q x - c`, ZERO Baker/PNT/`Real.log`/Sieves)

This module generalizes our pure-`ℕ` cyclic-max `argmax` rotation engine from two-shift `{v₁, v₂}` blocks
to **ARBITRARY `k`-step shift sequences `v : ℕ → ℕ`** (`∀ i < k, 1 ≤ v i`) across ALL odd multipliers
`q ≥ 3`, ALL affine shifts `c ≥ 1`, and BOTH signs `q x + c` and `q x - c`, with ZERO `ℝ`, ZERO
`Real.log`, ZERO Baker/Rhin/PNT, and ZERO valley sieves:

1. **§1. Universal General-Shift Dual `argmax`/`argmin` Cycle-Element Sandwich & Shift-Boundary Rigidity
   (`∀ k ≥ 1`, `∀ v : ℕ → ℕ`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, BOTH `q x + c` & `q x - c`)**:
   - Maximizing and minimizing the pure-`ℕ` prefix weight `W(i) := 2 ^ (qShiftSum v i) * q ^ (k - i)`
     over `i < k` (where `q * cycNum q v k = ∑_{i < k} W(i)`) yields:
   - **On EVERY `k`-step `q x + c` cycle (`CyclePlusChain q c x v k`, `x k = x 0`, `S := qShiftSum v k`)**:
     * **`argmax` rotation (`∃ r < k`)**:
       **`q * (2 ^ S - q ^ k) * x r ≤ c * (q ^ k + (k - 1) * 2 ^ S)`** (STRICT `<` for `2 ≤ k`!) AND
       entering shift **`q < 2 ^ v ((r + k - 1) % k)`** unconditionally!
     * **`argmin` rotation (`∃ r < k`)**:
       **`c * k * q ^ k ≤ q * (2 ^ S - q ^ k) * x r`** (STRICT `<` for `2 ≤ k`!) AND
       exiting shift **`q < 2 ^ v r`** unconditionally!
   - **On EVERY `k`-step `q x - c` cycle (`CycleMinusChain q c x v k`, `x k = x 0`, `S := qShiftSum v k`)**:
     * **`argmax` rotation (`∃ r < k`)**:
       **`q * (q ^ k - 2 ^ S) * x r ≤ c * k * q ^ k`** (STRICT `<` for `2 ≤ k`!) AND
       exiting shift **`2 ^ v r < q`** unconditionally!
     * **`argmin` rotation (`∃ r < k`)**:
       **`c * (q ^ k + (k - 1) * 2 ^ S) ≤ q * (q ^ k - 2 ^ S) * x r`** (STRICT `<` for `2 ≤ k`!) AND
       entering shift **`2 ^ v ((r + k - 1) % k) < q`** unconditionally!

2. **§2. Universal Pure-`ℕ` Two-Sided Hercher–Eliahou Minimum/Maximum Exponential Proximity &
   Depth-`d` Upper/Lower-Strip Kills (`∀ k ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, ZERO `Real.log`)**:
   - **Two-Sided Pure-`ℕ` Exponential Band (`∀ i < k, M ≤ x i ∧ x i ≤ U`) on `q x + c`**:
     * Lower bound from `x_max ≤ U`: **`(q * U + c * k) * q ^ k ≤ q * U * 2 ^ S`** (STRICT `<` for `2 ≤ k`),
     * Upper bound from `M ≤ x_min`: **`(q * M - c * (k - 1)) * 2 ^ S ≤ (q * M + c) * q ^ k`** (STRICT `<` for `2 ≤ k`),
       encoding `1 + c k / (q U) ≤ 2^S / q^k ≤ 1 + c k / (q M - c (k - 1))` in 100% pure `ℕ`!
   - **Depth-`d` Upper-Strip Kill (`q x + c`, `q ^ k < 2 ^ (S - d)`)**:
     **`q * (2 ^ d - 1) * M < c * (1 + (k - 1) * 2 ^ d)`** (at `d = 1`: **`q * M < c * (2 * k - 1)`**,
     unconditionally killing EVERY cycle above `2 * q ^ k < 2 ^ S` whenever `c * (2 * k - 1) ≤ q * M`!)!
   - **Dual `q x - c` Two-Sided Band & Depth-`d` Lower-Strip Kill (`2 ^ (S + d) < q ^ k`)**:
     * `(q * M - c * k) * q ^ k ≤ q * M * 2 ^ S` (STRICT `<` for `2 ≤ k`),
     * `(q * U + c * (k - 1)) * 2 ^ S ≤ (q * U - c) * q ^ k` (STRICT `<` for `2 ≤ k`),
     * Lower-strip kill (`2 ^ (S + d) < q ^ k`): **`q * (2 ^ d - 1) * M < c * k * 2 ^ d`**!

3. **§3. Instant Zero-Sieve Small-Period `3x + 1` Cycle Exclusion (`k ∈ {1, 2, 3, 4, 6, 7}`,
   ZERO Shift-Vector Enumeration, ZERO `2 ^ 71`, ZERO Baker!) & Exact `k = 5` `S = 8` Lock**:
   - **4-Line `7 ≤ x i` Lift**: Every element of any nontrivial `3x + 1` cycle (`∀ i < k, 1 < x i`)
     satisfies **`7 ≤ x i`** (since `3 → 5 → 1` leaves the cycle!).
   - **Zero-Enumeration Small-Period Kills**: Substituting `M = 7` into `(22 - k) * 2 ^ S < 22 * 3 ^ k`
     immediately proves **NO nontrivial `3x + 1` cycle exists for `k ∈ {1, 2, 3, 4, 6, 7}`**, AND
     forces **`S = 8` (`D = 13`)** on any hypothetical `k = 5` nontrivial cycle!

4. **§4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   - `3x + 1 {1}` (`k = 1, S = 2`): attains LITERAL EQUALITY on BOTH sides of the two-sided band!
   - `3x - 1 {5, 7}` (`k = 2`) & `3x - 1 {17, 25, 37, 55, 41, 61, 91}` (`k = 7`): satisfy the dual
     `q x - c` band AND falsify `3x + 1`'s `k ∈ {2, 7}` kills!
   - ALL THREE genuine positive `5x + 1` cycles (`{1, 3}` [`k = 2`], `{13, 33, 83}` [`k = 3`],
     `{17, 43, 27}` [`k = 3`]): satisfy the exact two-sided `5x + 1` band AND falsify `3x + 1`'s `k ∈ {2, 3}` kills!
   - Affine falsifiers `3x + 5 {23, 37, 29}` (`k = 3`) & `3x + 13 {319, 485, 367, 557, 421}` (`k = 5, S = 8, D = 13`,
     attaining the exact `k = 5, S = 8` slot!)!
-/

@[expose] public section

namespace UniversalGeneralShiftArgmaxArgminCycleSandwich

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalCycleNumeratorRigidityAndDecoding

/-! ## §0. Private Pure-`ℕ` Shift-Sum Rotation, `argmax`/`argmin`, & `cycNum` Weight Helpers -/

private theorem odd_pow_loc50 {q : ℕ} (hqodd : q % 2 = 1) : ∀ n, q ^ n % 2 = 1
  | 0 => rfl
  | n + 1 => by rw [pow_succ, Nat.mul_mod, odd_pow_loc50 hqodd n, hqodd]

private theorem two_pow_even_loc50 {e : ℕ} (he : 1 ≤ e) : 2 ^ e % 2 = 0 := by
  rw [show e = (e - 1) + 1 by omega, pow_succ]; omega

private theorem qShiftSum_mono {v : ℕ → ℕ} : ∀ {i j : ℕ}, i ≤ j → qShiftSum v i ≤ qShiftSum v j := by
  intro i j hij
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · have := ih (by omega); simp only [qShiftSum]; omega

private theorem qShiftSum_rot_before {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    ∀ n, n ≤ k - r → qShiftSum (rotSeq v k r) n + qShiftSum v r = qShiftSum v (r + n) := by
  intro n
  induction n with
  | zero => intro _; simp [qShiftSum]
  | succ n ih =>
    intro hle
    have h1 := ih (by omega)
    have hmod : (r + n) % k = r + n := Nat.mod_eq_of_lt (by omega)
    rw [show r + (n + 1) = (r + n) + 1 by omega]
    simp only [qShiftSum, rotSeq]
    rw [hmod]; omega

private theorem qShiftSum_rot_after {v : ℕ → ℕ} {k r : ℕ} (hr : r < k) :
    ∀ t, t ≤ r →
      qShiftSum (rotSeq v k r) (k - r + t) + qShiftSum v r = qShiftSum v k + qShiftSum v t := by
  intro t
  induction t with
  | zero =>
    intro _
    have h := qShiftSum_rot_before (v := v) hr (k - r) le_rfl
    rw [show r + (k - r) = k by omega] at h
    simpa [qShiftSum] using h
  | succ t ih =>
    intro hle
    have h1 := ih (by omega)
    have hmod : (r + (k - r + t)) % k = t := by
      rw [show r + (k - r + t) = t + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [show k - r + (t + 1) = (k - r + t) + 1 by omega]
    simp only [qShiftSum, rotSeq, hmod]; omega

private theorem exists_argmax_lt_50 (W : ℕ → ℕ) :
    ∀ k, 1 ≤ k → ∃ r < k, ∀ i < k, W i ≤ W r := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, by decide, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    · obtain ⟨r, hr, hmax⟩ := ih (by omega)
      by_cases hle : W k ≤ W r
      · refine ⟨r, by omega, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact hle
        · exact hmax i (by omega)
      · refine ⟨k, Nat.lt_succ_self k, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact le_rfl
        · have := hmax i (by omega); omega

private theorem exists_argmin_lt_50 (W : ℕ → ℕ) :
    ∀ k, 1 ≤ k → ∃ r < k, ∀ i < k, W r ≤ W i := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, by decide, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    · obtain ⟨r, hr, hmin⟩ := ih (by omega)
      by_cases hle : W r ≤ W k
      · refine ⟨r, by omega, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact hle
        · exact hmin i (by omega)
      · refine ⟨k, Nat.lt_succ_self k, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; exact le_rfl
        · have := hmin i (by omega); omega

private theorem cycNum_weight_upper {q k M : ℕ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hW : ∀ i < k, 2 ^ qShiftSum v i * q ^ (k - i) ≤ M) :
    (∀ n, 1 ≤ n → n ≤ k → q ^ (k - n + 1) * cycNum q v n ≤ q ^ k + (n - 1) * M) ∧
    ((∀ i, 0 < i → i < k → 2 ^ qShiftSum v i * q ^ (k - i) < M) →
      2 ≤ k → q * cycNum q v k < q ^ k + (k - 1) * M) := by
  have hle : ∀ n, 1 ≤ n → n ≤ k → q ^ (k - n + 1) * cycNum q v n ≤ q ^ k + (n - 1) * M := by
    intro n hn hnk
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp only [cycNum, qShiftSum, pow_zero, mul_zero, Nat.zero_add, mul_one, Nat.sub_self,
          zero_mul, Nat.add_zero, show k - 1 + 1 = k by omega]
        exact le_rfl
      · have hprev := ih (by omega) (by omega)
        have hWn := hW n (by omega)
        have hexp1 : k - (n + 1) + 1 + 1 = k - n + 1 := by omega
        have hexp2 : k - (n + 1) + 1 = k - n := by omega
        have hrec : q ^ (k - (n + 1) + 1) * cycNum q v (n + 1) =
            q ^ (k - n + 1) * cycNum q v n + 2 ^ qShiftSum v n * q ^ (k - n) := by
          simp only [cycNum, Nat.mul_add]
          rw [← mul_assoc, ← pow_succ, hexp1, hexp2, mul_comm (q ^ (k - n)) (2 ^ qShiftSum v n)]
        rw [hrec, show n + 1 - 1 = n by omega]
        have hstep : (n - 1) * M + M = n * M := by
          calc (n - 1) * M + M = (n - 1 + 1) * M := by ring
            _ = n * M := by rw [show n - 1 + 1 = n by omega]
        omega
  refine ⟨hle, ?_⟩
  intro hstrict hk2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  -- k = m + 2, so n = m + 1 ≥ 1
  have hprev := hle (m + 1) (by omega) (by omega)
  have hlast := hstrict (m + 1) (by omega) (by omega)
  have hrec : q * cycNum q v (m + 2) =
      q ^ 2 * cycNum q v (m + 1) + 2 ^ qShiftSum v (m + 1) * q := by
    simp only [cycNum, Nat.mul_add]; ring
  rw [hrec]
  simp only [show m + 2 - (m + 1) + 1 = 2 by omega, show m + 1 - 1 = m by omega] at hprev
  simp only [show m + 2 - (m + 1) = 1 by omega, pow_one] at hlast
  have hstep : m * M + M = (m + 2 - 1) * M := by
    calc m * M + M = (m + 1) * M := by ring
      _ = (m + 2 - 1) * M := by rw [show m + 2 - 1 = m + 1 by omega]
  omega

private theorem cycNum_weight_lower {q k L : ℕ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hW : ∀ i < k, L ≤ 2 ^ qShiftSum v i * q ^ (k - i)) :
    (∀ n, 1 ≤ n → n ≤ k → q ^ k + (n - 1) * L ≤ q ^ (k - n + 1) * cycNum q v n) ∧
    ((∀ i, 0 < i → i < k → L < 2 ^ qShiftSum v i * q ^ (k - i)) →
      2 ≤ k → q ^ k + (k - 1) * L < q * cycNum q v k) := by
  have hge : ∀ n, 1 ≤ n → n ≤ k → q ^ k + (n - 1) * L ≤ q ^ (k - n + 1) * cycNum q v n := by
    intro n hn hnk
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp only [cycNum, qShiftSum, pow_zero, mul_zero, Nat.zero_add, mul_one, Nat.sub_self,
          zero_mul, Nat.add_zero, show k - 1 + 1 = k by omega]
        exact le_rfl
      · have hprev := ih (by omega) (by omega)
        have hWn := hW n (by omega)
        have hexp1 : k - (n + 1) + 1 + 1 = k - n + 1 := by omega
        have hexp2 : k - (n + 1) + 1 = k - n := by omega
        have hrec : q ^ (k - (n + 1) + 1) * cycNum q v (n + 1) =
            q ^ (k - n + 1) * cycNum q v n + 2 ^ qShiftSum v n * q ^ (k - n) := by
          simp only [cycNum, Nat.mul_add]
          rw [← mul_assoc, ← pow_succ, hexp1, hexp2, mul_comm (q ^ (k - n)) (2 ^ qShiftSum v n)]
        rw [hrec, show n + 1 - 1 = n by omega]
        have hstep : (n - 1) * L + L = n * L := by
          calc (n - 1) * L + L = (n - 1 + 1) * L := by ring
            _ = n * L := by rw [show n - 1 + 1 = n by omega]
        omega
  refine ⟨hge, ?_⟩
  intro hstrict hk2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  have hprev := hge (m + 1) (by omega) (by omega)
  have hlast := hstrict (m + 1) (by omega) (by omega)
  have hrec : q * cycNum q v (m + 2) =
      q ^ 2 * cycNum q v (m + 1) + 2 ^ qShiftSum v (m + 1) * q := by
    simp only [cycNum, Nat.mul_add]; ring
  rw [hrec]
  simp only [show m + 2 - (m + 1) + 1 = 2 by omega, show m + 1 - 1 = m by omega] at hprev
  simp only [show m + 2 - (m + 1) = 1 by omega, pow_one] at hlast
  have hstep : m * L + L = (m + 2 - 1) * L := by
    calc m * L + L = (m + 1) * L := by ring
      _ = (m + 2 - 1) * L := by rw [show m + 2 - 1 = m + 1 by omega]
  omega

private theorem rot_weight_mul_identity {q k r i : ℕ} {v : ℕ → ℕ}
    (hr : r < k) (hi : i < k) :
    let W : ℕ → ℕ := fun j => 2 ^ qShiftSum v j * q ^ (k - j)
    let v' : ℕ → ℕ := rotSeq v k r
    (i < k - r → (2 ^ qShiftSum v' i * q ^ (k - i)) * W r = W (r + i) * q ^ k) ∧
    (k - r ≤ i → (2 ^ qShiftSum v' i * q ^ (k - i)) * W r = W (i - (k - r)) * 2 ^ qShiftSum v k) := by
  intro W v'
  constructor
  · intro hir
    have hs := qShiftSum_rot_before (v := v) hr i (le_of_lt hir)
    dsimp only [W, v']
    have hqe : (k - i) + (k - r) = (k - (r + i)) + k := by omega
    calc (2 ^ qShiftSum (rotSeq v k r) i * q ^ (k - i)) *
          (2 ^ qShiftSum v r * q ^ (k - r))
        = (2 ^ qShiftSum (rotSeq v k r) i * 2 ^ qShiftSum v r) *
          (q ^ (k - i) * q ^ (k - r)) := by ring
      _ = 2 ^ qShiftSum v (r + i) * (q ^ (k - (r + i)) * q ^ k) := by
          rw [← pow_add, ← pow_add, hs, hqe, pow_add q]
      _ = 2 ^ qShiftSum v (r + i) * q ^ (k - (r + i)) * q ^ k := by ring
  · intro hir
    set t := i - (k - r)
    have hit : i = k - r + t := by omega
    have htr : t < r := by omega
    have hs := qShiftSum_rot_after (v := v) hr t (le_of_lt htr)
    rw [← hit] at hs
    dsimp only [W, v']
    have hqe : (k - i) + (k - r) = k - t := by omega
    calc (2 ^ qShiftSum (rotSeq v k r) i * q ^ (k - i)) *
          (2 ^ qShiftSum v r * q ^ (k - r))
        = (2 ^ qShiftSum (rotSeq v k r) i * 2 ^ qShiftSum v r) *
          (q ^ (k - i) * q ^ (k - r)) := by ring
      _ = (2 ^ qShiftSum v k * 2 ^ qShiftSum v t) * q ^ (k - t) := by
          rw [← pow_add, ← pow_add, hs, hqe, pow_add 2]
      _ = 2 ^ qShiftSum v t * q ^ (k - t) * 2 ^ qShiftSum v k := by ring

private theorem weight_ne_two_pow_of_odd {q k i S : ℕ} (hqodd : q % 2 = 1) (hq3 : 3 ≤ q)
    (hi : i < k) (a : ℕ) : 2 ^ a * q ^ (k - i) ≠ 2 ^ S := by
  intro heq
  have hqdvd : q ∣ 2 ^ S := by
    rw [← heq]
    have h1 : 1 ≤ k - i := by omega
    rw [show k - i = (k - i - 1) + 1 by omega, pow_succ]
    exact ⟨2 ^ a * q ^ (k - i - 1), by ring⟩
  have hcop : Nat.Coprime q 2 := by
    rw [Nat.Coprime]
    have hd2 : Nat.gcd q 2 ∣ 2 := Nat.gcd_dvd_right q 2
    have hle : Nat.gcd q 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_right q (by decide)
    by_contra hne
    have hg2 : Nat.gcd q 2 = 2 := by omega
    have h2q : 2 ∣ q := by rw [← hg2]; exact Nat.gcd_dvd_left q 2
    omega
  have hq1 : q = 1 := Nat.eq_one_of_dvd_one (by
    have := Nat.dvd_gcd dvd_rfl hqdvd
    rwa [(hcop.pow_right S).gcd_eq_one] at this)
  omega

private theorem weight_ne_q_pow_of_pos_shift {q k e i : ℕ} (hqodd : q % 2 = 1) (he : 1 ≤ e) :
    2 ^ e * q ^ (k - i) ≠ q ^ k := by
  intro heq
  have h1 : (2 ^ e * q ^ (k - i)) % 2 = 0 := by
    rw [Nat.mul_mod, two_pow_even_loc50 he, zero_mul, Nat.zero_mod]
  have h2 : q ^ k % 2 = 1 := odd_pow_loc50 hqodd k
  omega

/-! ## §1. Universal General-Shift Dual `argmax`/`argmin` Cycle-Element Sandwich & Shift-Boundary Rigidity -/

private theorem general_shift_plus_sandwich {q c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    q ^ k < 2 ^ S ∧
    (∃ r < k,
      q * (2 ^ S - q ^ k) * x r ≤ c * (q ^ k + (k - 1) * 2 ^ S) ∧
      (2 ≤ k → q * (2 ^ S - q ^ k) * x r < c * (q ^ k + (k - 1) * 2 ^ S)) ∧
      q < 2 ^ v ((r + k - 1) % k)) ∧
    (∃ r < k,
      c * k * q ^ k ≤ q * (2 ^ S - q ^ k) * x r ∧
      (2 ≤ k → c * k * q ^ k < q * (2 ^ S - q ^ k) * x r) ∧
      q < 2 ^ v r) := by
  intro S
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.1 hc hk hch hcyc
  have hltD : q ^ k < 2 ^ S := hfund0.1
  let W : ℕ → ℕ := fun j => 2 ^ qShiftSum v j * q ^ (k - j)
  have hWpos : ∀ j, 0 < W j := fun j => Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  refine ⟨hltD, ?_, ?_⟩
  · -- argmax rotation r_max:
    obtain ⟨r, hr, hmax⟩ := exists_argmax_lt_50 W k hk
    set v' := rotSeq v k r
    have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
    have hW'_le : ∀ i < k, 2 ^ qShiftSum v' i * q ^ (k - i) ≤ 2 ^ S := by
      intro i hi
      obtain ⟨h1, h2⟩ := rot_weight_mul_identity (q := q) (v := v) hr hi
      by_cases hir : i < k - r
      · have hm := h1 hir
        have hle := Nat.mul_le_mul (hmax (r + i) (by omega)) (le_of_lt hltD)
        have hle' : (2 ^ qShiftSum v' i * q ^ (k - i)) * W r ≤ 2 ^ S * W r := by
          rw [hm, mul_comm (2 ^ S) (W r)]; exact hle
        exact Nat.le_of_mul_le_mul_right hle' (hWpos r)
      · have hm := h2 (by omega)
        have hle := Nat.mul_le_mul_right (2 ^ S) (hmax (i - (k - r)) (by omega))
        have hle' : (2 ^ qShiftSum v' i * q ^ (k - i)) * W r ≤ 2 ^ S * W r := by
          rw [hm, mul_comm (2 ^ S) (W r)]; exact hle
        exact Nat.le_of_mul_le_mul_right hle' (hWpos r)
    have hW'_strict : ∀ i, 0 < i → i < k → 2 ^ qShiftSum v' i * q ^ (k - i) < 2 ^ S := by
      intro i _ hi
      have hle := hW'_le i hi
      have hne := weight_ne_two_pow_of_odd hqodd hq3 hi (qShiftSum v' i) (S := S)
      omega
    obtain ⟨hup_le, hup_lt⟩ := cycNum_weight_upper hk hW'_le
    have hcyc_le : q * cycNum q v' k ≤ q ^ k + (k - 1) * 2 ^ S := by
      have h := hup_le k hk le_rfl
      simpa only [Nat.sub_self, Nat.zero_add, pow_one] using h
    have hmul_eq : q * (2 ^ S - q ^ k) * x r = c * (q * cycNum q v' k) := by
      calc q * (2 ^ S - q ^ k) * x r = q * ((2 ^ S - q ^ k) * x r) := by ring
        _ = q * (c * cycNum q v' k) := by rw [hfund']
        _ = c * (q * cycNum q v' k) := by ring
    -- Entering shift q < 2 ^ v ((r + k - 1) % k):
    have hshift_in : q < 2 ^ v ((r + k - 1) % k) := by
      by_cases hr0 : r = 0
      · subst hr0
        have hidx : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hidx]
        have hWlast : W (k - 1) ≤ W 0 := hmax (k - 1) (by omega)
        have hW0 : W 0 = q ^ k := by simp [W, qShiftSum]
        rw [hW0] at hWlast
        have hlt_last : W (k - 1) < 2 ^ S := lt_of_le_of_lt hWlast hltD
        have hS_split : qShiftSum v (k - 1) + v (k - 1) = S := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_rhs => dsimp only [S]; rw [hk1, qShiftSum]
        have hrel : W (k - 1) * 2 ^ v (k - 1) = 2 ^ S * q := by
          dsimp only [W]
          rw [show k - (k - 1) = 1 by omega, pow_one]
          calc 2 ^ qShiftSum v (k - 1) * q * 2 ^ v (k - 1)
              = (2 ^ qShiftSum v (k - 1) * 2 ^ v (k - 1)) * q := by ring
            _ = 2 ^ S * q := by rw [← pow_add, hS_split]
        have hlt_mul : W (k - 1) * q < W (k - 1) * 2 ^ v (k - 1) := by
          rw [hrel]; exact Nat.mul_lt_mul_of_pos_right hlt_last (by omega)
        exact Nat.lt_of_mul_lt_mul_left hlt_mul
      · have hidx : (r + k - 1) % k = r - 1 := by
          rw [show r + k - 1 = (r - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hidx]
        have hWprev : W (r - 1) ≤ W r := hmax (r - 1) (by omega)
        have hS_split : qShiftSum v (r - 1) + v (r - 1) = qShiftSum v r := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_rhs => rw [hr1, qShiftSum]
        have hrel : W (r - 1) * 2 ^ v (r - 1) = W r * q := by
          dsimp only [W]
          have hq1 : k - (r - 1) = (k - r) + 1 := by omega
          rw [hq1, pow_succ]
          calc 2 ^ qShiftSum v (r - 1) * (q ^ (k - r) * q) * 2 ^ v (r - 1)
              = (2 ^ qShiftSum v (r - 1) * 2 ^ v (r - 1)) * q ^ (k - r) * q := by ring
            _ = 2 ^ qShiftSum v r * q ^ (k - r) * q := by rw [← pow_add, hS_split]
        have hle_mul : W (r - 1) * q ≤ W (r - 1) * 2 ^ v (r - 1) := by
          rw [hrel]; exact Nat.mul_le_mul_right q hWprev
        have hle_q : q ≤ 2 ^ v (r - 1) := Nat.le_of_mul_le_mul_left hle_mul (hWpos (r - 1))
        have hne : q ≠ 2 ^ v (r - 1) := by
          have hvr : 1 ≤ v (r - 1) := (hch.2 (r - 1) (by omega)).1
          have := two_pow_even_loc50 hvr; omega
        omega
    refine ⟨r, hr, ?_, ?_, hshift_in⟩
    · rw [hmul_eq]; exact Nat.mul_le_mul_left c hcyc_le
    · intro hk2; rw [hmul_eq]; exact Nat.mul_lt_mul_of_pos_left (hup_lt hW'_strict hk2) (by omega)
  · -- argmin rotation r_min:
    obtain ⟨r, hr, hmin⟩ := exists_argmin_lt_50 W k hk
    set v' := rotSeq v k r
    have hfund' : (2 ^ S - q ^ k) * x r = c * cycNum q v' k := hfund0.2 r hr
    have hW'_ge : ∀ i < k, q ^ k ≤ 2 ^ qShiftSum v' i * q ^ (k - i) := by
      intro i hi
      obtain ⟨h1, h2⟩ := rot_weight_mul_identity (q := q) (v := v) hr hi
      by_cases hir : i < k - r
      · have hm := h1 hir
        have hge : q ^ k * W r ≤ (2 ^ qShiftSum v' i * q ^ (k - i)) * W r := by
          rw [hm, mul_comm (q ^ k) (W r)]
          exact Nat.mul_le_mul_right _ (hmin (r + i) (by omega))
        exact Nat.le_of_mul_le_mul_right hge (hWpos r)
      · have hm := h2 (by omega)
        have hge : q ^ k * W r ≤ (2 ^ qShiftSum v' i * q ^ (k - i)) * W r := by
          rw [hm, mul_comm (q ^ k) (W r)]
          exact Nat.mul_le_mul (hmin (i - (k - r)) (by omega)) (le_of_lt hltD)
        exact Nat.le_of_mul_le_mul_right hge (hWpos r)
    have hW'_strict : ∀ i, 0 < i → i < k → q ^ k < 2 ^ qShiftSum v' i * q ^ (k - i) := by
      intro i hi0 hi
      have hge := hW'_ge i hi
      have hs_pos : 1 ≤ qShiftSum v' i := by
        have h1 : 1 ≤ v' 0 := by
          dsimp only [v', rotSeq]; rw [Nat.add_zero, Nat.mod_eq_of_lt hr]; exact (hch.2 r hr).1
        have h2 : qShiftSum v' 1 ≤ qShiftSum v' i := qShiftSum_mono hi0
        simp only [qShiftSum, Nat.zero_add] at h2; omega
      have hne := weight_ne_q_pow_of_pos_shift (k := k) (i := i) hqodd hs_pos
      omega
    obtain ⟨hlo_le, hlo_lt⟩ := cycNum_weight_lower hk hW'_ge
    have hcyc_ge : k * q ^ k ≤ q * cycNum q v' k := by
      have h := hlo_le k hk le_rfl
      simp only [Nat.sub_self, Nat.zero_add, pow_one] at h
      have hsum : q ^ k + (k - 1) * q ^ k = k * q ^ k := by
        calc q ^ k + (k - 1) * q ^ k = (1 + (k - 1)) * q ^ k := by ring
          _ = k * q ^ k := by rw [show 1 + (k - 1) = k by omega]
      linarith
    have hmul_eq : q * (2 ^ S - q ^ k) * x r = c * (q * cycNum q v' k) := by
      calc q * (2 ^ S - q ^ k) * x r = q * ((2 ^ S - q ^ k) * x r) := by ring
        _ = q * (c * cycNum q v' k) := by rw [hfund']
        _ = c * (q * cycNum q v' k) := by ring
    -- Exiting shift q < 2 ^ v r:
    have hshift_out : q < 2 ^ v r := by
      by_cases hrl : r + 1 < k
      · have hWnext : W r ≤ W (r + 1) := hmin (r + 1) hrl
        have hrel : W r * 2 ^ v r = W (r + 1) * q := by
          dsimp only [W]
          have hq1 : k - r = (k - (r + 1)) + 1 := by omega
          rw [hq1, pow_succ, qShiftSum, pow_add]; ring
        have hle_mul : W r * q ≤ W r * 2 ^ v r := by
          rw [hrel]; exact Nat.mul_le_mul_right q hWnext
        have hle_q : q ≤ 2 ^ v r := Nat.le_of_mul_le_mul_left hle_mul (hWpos r)
        have hne : q ≠ 2 ^ v r := by
          have hvr : 1 ≤ v r := (hch.2 r hr).1
          have := two_pow_even_loc50 hvr; omega
        omega
      · have hrk : r = k - 1 := by omega
        have hWr : W r ≤ W 0 := hmin 0 (by omega)
        have hW0 : W 0 = q ^ k := by simp [W, qShiftSum]
        rw [hW0] at hWr
        have hlt_r : W r < 2 ^ S := lt_of_le_of_lt hWr hltD
        have hS_split : qShiftSum v r + v r = S := by
          have hk1 : k = r + 1 := by omega
          conv_rhs => dsimp only [S]; rw [hk1, qShiftSum]
        have hrel : W r * 2 ^ v r = 2 ^ S * q := by
          dsimp only [W]
          rw [show k - r = 1 by omega, pow_one]
          calc 2 ^ qShiftSum v r * q * 2 ^ v r
              = (2 ^ qShiftSum v r * 2 ^ v r) * q := by ring
            _ = 2 ^ S * q := by rw [← pow_add, hS_split]
        have hlt_mul : W r * q < W r * 2 ^ v r := by
          rw [hrel]; exact Nat.mul_lt_mul_of_pos_right hlt_r (by omega)
        exact Nat.lt_of_mul_lt_mul_left hlt_mul
    refine ⟨r, hr, ?_, ?_, hshift_out⟩
    · rw [hmul_eq, mul_assoc]; exact Nat.mul_le_mul_left c hcyc_ge
    · intro hk2
      rw [hmul_eq, mul_assoc]
      have h1 := hlo_lt hW'_strict hk2
      have hsum : q ^ k + (k - 1) * q ^ k = k * q ^ k := by
        calc q ^ k + (k - 1) * q ^ k = (1 + (k - 1)) * q ^ k := by ring
          _ = k * q ^ k := by rw [show 1 + (k - 1) = k by omega]
      rw [hsum] at h1
      exact Nat.mul_lt_mul_of_pos_left h1 (by omega)

private theorem general_shift_minus_sandwich {q c k : ℕ} {x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hch : CycleMinusChain q c x v k) (hcyc : x k = x 0) :
    let S := qShiftSum v k
    2 ^ S < q ^ k ∧
    (∃ r < k,
      q * (q ^ k - 2 ^ S) * x r ≤ c * k * q ^ k ∧
      (2 ≤ k → q * (q ^ k - 2 ^ S) * x r < c * k * q ^ k) ∧
      2 ^ v r < q) ∧
    (∃ r < k,
      c * (q ^ k + (k - 1) * 2 ^ S) ≤ q * (q ^ k - 2 ^ S) * x r ∧
      (2 ≤ k → c * (q ^ k + (k - 1) * 2 ^ S) < q * (q ^ k - 2 ^ S) * x r) ∧
      2 ^ v ((r + k - 1) % k) < q) := by
  intro S
  have hfund0 := exact_fundamental_cycle_equation_plus_and_minus.2 hc hk hch hcyc
  have hltD : 2 ^ S < q ^ k := hfund0.1
  let W : ℕ → ℕ := fun j => 2 ^ qShiftSum v j * q ^ (k - j)
  have hWpos : ∀ j, 0 < W j := fun j => Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  refine ⟨hltD, ?_, ?_⟩
  · -- argmax rotation r_max: W'(i) ≤ q^k for ALL i < k!
    obtain ⟨r, hr, hmax⟩ := exists_argmax_lt_50 W k hk
    set v' := rotSeq v k r
    have hfund' : (q ^ k - 2 ^ S) * x r = c * cycNum q v' k := hfund0.2 r hr
    have hW'_le : ∀ i < k, 2 ^ qShiftSum v' i * q ^ (k - i) ≤ q ^ k := by
      intro i hi
      obtain ⟨h1, h2⟩ := rot_weight_mul_identity (q := q) (v := v) hr hi
      by_cases hir : i < k - r
      · have hm := h1 hir
        have hle : (2 ^ qShiftSum v' i * q ^ (k - i)) * W r ≤ q ^ k * W r := by
          rw [hm, mul_comm (q ^ k) (W r)]
          exact Nat.mul_le_mul_right _ (hmax (r + i) (by omega))
        exact Nat.le_of_mul_le_mul_right hle (hWpos r)
      · have hm := h2 (by omega)
        have hle : (2 ^ qShiftSum v' i * q ^ (k - i)) * W r ≤ q ^ k * W r := by
          rw [hm, mul_comm (q ^ k) (W r)]
          exact Nat.mul_le_mul (hmax (i - (k - r)) (by omega)) (le_of_lt hltD)
        exact Nat.le_of_mul_le_mul_right hle (hWpos r)
    have hW'_strict : ∀ i, 0 < i → i < k → 2 ^ qShiftSum v' i * q ^ (k - i) < q ^ k := by
      intro i hi0 hi
      have hle := hW'_le i hi
      have hs_pos : 1 ≤ qShiftSum v' i := by
        have h1 : 1 ≤ v' 0 := by
          dsimp only [v', rotSeq]; rw [Nat.add_zero, Nat.mod_eq_of_lt hr]; exact (hch.2 r hr).1
        have h2 : qShiftSum v' 1 ≤ qShiftSum v' i := qShiftSum_mono hi0
        simp only [qShiftSum, Nat.zero_add] at h2; omega
      have hne := weight_ne_q_pow_of_pos_shift (k := k) (i := i) hqodd hs_pos
      omega
    obtain ⟨hup_le, hup_lt⟩ := cycNum_weight_upper hk hW'_le
    have hcyc_le : q * cycNum q v' k ≤ k * q ^ k := by
      have h := hup_le k hk le_rfl
      simp only [Nat.sub_self, Nat.zero_add, pow_one] at h
      have hsum : q ^ k + (k - 1) * q ^ k = k * q ^ k := by
        calc q ^ k + (k - 1) * q ^ k = (1 + (k - 1)) * q ^ k := by ring
          _ = k * q ^ k := by rw [show 1 + (k - 1) = k by omega]
      linarith
    have hmul_eq : q * (q ^ k - 2 ^ S) * x r = c * (q * cycNum q v' k) := by
      calc q * (q ^ k - 2 ^ S) * x r = q * ((q ^ k - 2 ^ S) * x r) := by ring
        _ = q * (c * cycNum q v' k) := by rw [hfund']
        _ = c * (q * cycNum q v' k) := by ring
    -- Exiting shift 2 ^ v r < q:
    have hshift_out : 2 ^ v r < q := by
      by_cases hrl : r + 1 < k
      · have hWnext : W (r + 1) ≤ W r := hmax (r + 1) hrl
        have hrel : W r * 2 ^ v r = W (r + 1) * q := by
          dsimp only [W]
          have hq1 : k - r = (k - (r + 1)) + 1 := by omega
          rw [hq1, pow_succ, qShiftSum, pow_add]; ring
        have hle_mul : W r * 2 ^ v r ≤ W r * q := by
          rw [hrel]; exact Nat.mul_le_mul_right q hWnext
        have hle_q : 2 ^ v r ≤ q := Nat.le_of_mul_le_mul_left hle_mul (hWpos r)
        have hne : 2 ^ v r ≠ q := by
          have hvr : 1 ≤ v r := (hch.2 r hr).1
          have := two_pow_even_loc50 hvr; omega
        omega
      · have hrk : r = k - 1 := by omega
        have hW0 : W 0 ≤ W r := hmax 0 (by omega)
        have hW0_eq : W 0 = q ^ k := by simp [W, qShiftSum]
        rw [hW0_eq] at hW0
        have hlt_r : 2 ^ S < W r := lt_of_lt_of_le hltD hW0
        have hS_split : qShiftSum v r + v r = S := by
          have hk1 : k = r + 1 := by omega
          conv_rhs => dsimp only [S]; rw [hk1, qShiftSum]
        have hrel : W r * 2 ^ v r = 2 ^ S * q := by
          dsimp only [W]
          rw [show k - r = 1 by omega, pow_one]
          calc 2 ^ qShiftSum v r * q * 2 ^ v r
              = (2 ^ qShiftSum v r * 2 ^ v r) * q := by ring
            _ = 2 ^ S * q := by rw [← pow_add, hS_split]
        have hlt_mul : W r * 2 ^ v r < W r * q := by
          rw [hrel]; exact Nat.mul_lt_mul_of_pos_right hlt_r (by omega)
        exact Nat.lt_of_mul_lt_mul_left hlt_mul
    refine ⟨r, hr, ?_, ?_, hshift_out⟩
    · rw [hmul_eq, mul_assoc]; exact Nat.mul_le_mul_left c hcyc_le
    · intro hk2
      rw [hmul_eq, mul_assoc]
      have h1 := hup_lt hW'_strict hk2
      have hsum : q ^ k + (k - 1) * q ^ k = k * q ^ k := by
        calc q ^ k + (k - 1) * q ^ k = (1 + (k - 1)) * q ^ k := by ring
          _ = k * q ^ k := by rw [show 1 + (k - 1) = k by omega]
      rw [hsum] at h1
      exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
  · -- argmin rotation r_min: W''(i) ≥ 2^S for ALL i < k!
    obtain ⟨r, hr, hmin⟩ := exists_argmin_lt_50 W k hk
    set v' := rotSeq v k r
    have hfund' : (q ^ k - 2 ^ S) * x r = c * cycNum q v' k := hfund0.2 r hr
    have hW'_ge : ∀ i < k, 2 ^ S ≤ 2 ^ qShiftSum v' i * q ^ (k - i) := by
      intro i hi
      obtain ⟨h1, h2⟩ := rot_weight_mul_identity (q := q) (v := v) hr hi
      by_cases hir : i < k - r
      · have hm := h1 hir
        have hge : 2 ^ S * W r ≤ (2 ^ qShiftSum v' i * q ^ (k - i)) * W r := by
          rw [hm, mul_comm (2 ^ S) (W r)]
          exact Nat.mul_le_mul (hmin (r + i) (by omega)) (le_of_lt hltD)
        exact Nat.le_of_mul_le_mul_right hge (hWpos r)
      · have hm := h2 (by omega)
        have hge : 2 ^ S * W r ≤ (2 ^ qShiftSum v' i * q ^ (k - i)) * W r := by
          rw [hm, mul_comm (2 ^ S) (W r)]
          exact Nat.mul_le_mul_right _ (hmin (i - (k - r)) (by omega))
        exact Nat.le_of_mul_le_mul_right hge (hWpos r)
    have hW'_strict : ∀ i, 0 < i → i < k → 2 ^ S < 2 ^ qShiftSum v' i * q ^ (k - i) := by
      intro i _ hi
      have hge := hW'_ge i hi
      have hne := weight_ne_two_pow_of_odd hqodd hq3 hi (qShiftSum v' i) (S := S)
      omega
    obtain ⟨hlo_le, hlo_lt⟩ := cycNum_weight_lower hk hW'_ge
    have hcyc_ge : q ^ k + (k - 1) * 2 ^ S ≤ q * cycNum q v' k := by
      have h := hlo_le k hk le_rfl
      simpa only [Nat.sub_self, Nat.zero_add, pow_one] using h
    have hmul_eq : q * (q ^ k - 2 ^ S) * x r = c * (q * cycNum q v' k) := by
      calc q * (q ^ k - 2 ^ S) * x r = q * ((q ^ k - 2 ^ S) * x r) := by ring
        _ = q * (c * cycNum q v' k) := by rw [hfund']
        _ = c * (q * cycNum q v' k) := by ring
    -- Entering shift 2 ^ v ((r + k - 1) % k) < q:
    have hshift_in : 2 ^ v ((r + k - 1) % k) < q := by
      by_cases hr0 : r = 0
      · subst hr0
        have hidx : (0 + k - 1) % k = k - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hidx]
        have hWlast : W 0 ≤ W (k - 1) := hmin (k - 1) (by omega)
        have hW0 : W 0 = q ^ k := by simp [W, qShiftSum]
        rw [hW0] at hWlast
        have hlt_last : 2 ^ S < W (k - 1) := lt_of_lt_of_le hltD hWlast
        have hS_split : qShiftSum v (k - 1) + v (k - 1) = S := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_rhs => dsimp only [S]; rw [hk1, qShiftSum]
        have hrel : W (k - 1) * 2 ^ v (k - 1) = 2 ^ S * q := by
          dsimp only [W]
          rw [show k - (k - 1) = 1 by omega, pow_one]
          calc 2 ^ qShiftSum v (k - 1) * q * 2 ^ v (k - 1)
              = (2 ^ qShiftSum v (k - 1) * 2 ^ v (k - 1)) * q := by ring
            _ = 2 ^ S * q := by rw [← pow_add, hS_split]
        have hlt_mul : W (k - 1) * 2 ^ v (k - 1) < W (k - 1) * q := by
          rw [hrel]; exact Nat.mul_lt_mul_of_pos_right hlt_last (by omega)
        exact Nat.lt_of_mul_lt_mul_left hlt_mul
      · have hidx : (r + k - 1) % k = r - 1 := by
          rw [show r + k - 1 = (r - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hidx]
        have hWprev : W r ≤ W (r - 1) := hmin (r - 1) (by omega)
        have hS_split : qShiftSum v (r - 1) + v (r - 1) = qShiftSum v r := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_rhs => rw [hr1, qShiftSum]
        have hrel : W (r - 1) * 2 ^ v (r - 1) = W r * q := by
          dsimp only [W]
          have hq1 : k - (r - 1) = (k - r) + 1 := by omega
          rw [hq1, pow_succ]
          calc 2 ^ qShiftSum v (r - 1) * (q ^ (k - r) * q) * 2 ^ v (r - 1)
              = (2 ^ qShiftSum v (r - 1) * 2 ^ v (r - 1)) * q ^ (k - r) * q := by ring
            _ = 2 ^ qShiftSum v r * q ^ (k - r) * q := by rw [← pow_add, hS_split]
        have hle_mul : W (r - 1) * 2 ^ v (r - 1) ≤ W (r - 1) * q := by
          rw [hrel]; exact Nat.mul_le_mul_right q hWprev
        have hle_q : 2 ^ v (r - 1) ≤ q := Nat.le_of_mul_le_mul_left hle_mul (hWpos (r - 1))
        have hne : 2 ^ v (r - 1) ≠ q := by
          have hvr : 1 ≤ v (r - 1) := (hch.2 (r - 1) (by omega)).1
          have := two_pow_even_loc50 hvr; omega
        omega
    refine ⟨r, hr, ?_, ?_, hshift_in⟩
    · rw [hmul_eq]; exact Nat.mul_le_mul_left c hcyc_ge
    · intro hk2; rw [hmul_eq]; exact Nat.mul_lt_mul_of_pos_left (hlo_lt hW'_strict hk2) (by omega)

/-- **Universal General-Shift Dual `argmax`/`argmin` Cycle-Element Sandwich & Shift-Boundary Rigidity
(`∀ k ≥ 1`, `∀ v : ℕ → ℕ`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, BOTH `q x + c` & `q x - c`, ZERO Baker/Sieves)**:
1. **On EVERY `k`-step `q x + c` cycle**:
   - `∃ r < k` (`argmax` weight): `q * (2 ^ S - q ^ k) * x r ≤ c * (q ^ k + (k - 1) * 2 ^ S)` (strict for `2 ≤ k`)
     AND entering shift `q < 2 ^ v ((r + k - 1) % k)`;
   - `∃ r < k` (`argmin` weight): `c * k * q ^ k ≤ q * (2 ^ S - q ^ k) * x r` (strict for `2 ≤ k`)
     AND exiting shift `q < 2 ^ v r`.
2. **On EVERY `k`-step `q x - c` cycle**:
   - `∃ r < k` (`argmax` weight): `q * (q ^ k - 2 ^ S) * x r ≤ c * k * q ^ k` (strict for `2 ≤ k`)
     AND exiting shift `2 ^ v r < q`;
   - `∃ r < k` (`argmin` weight): `c * (q ^ k + (k - 1) * 2 ^ S) ≤ q * (q ^ k - 2 ^ S) * x r` (strict for `2 ≤ k`)
     AND entering shift `2 ^ v ((r + k - 1) % k) < q`. -/
theorem universal_general_shift_argmax_argmin_cycle_sandwich :
    (∀ {q c k : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 3 ≤ q → 1 ≤ c → 1 ≤ k →
      CyclePlusChain q c x v k → x k = x 0 →
      let S := qShiftSum v k
      q ^ k < 2 ^ S ∧
      (∃ r < k,
        q * (2 ^ S - q ^ k) * x r ≤ c * (q ^ k + (k - 1) * 2 ^ S) ∧
        (2 ≤ k → q * (2 ^ S - q ^ k) * x r < c * (q ^ k + (k - 1) * 2 ^ S)) ∧
        q < 2 ^ v ((r + k - 1) % k)) ∧
      (∃ r < k,
        c * k * q ^ k ≤ q * (2 ^ S - q ^ k) * x r ∧
        (2 ≤ k → c * k * q ^ k < q * (2 ^ S - q ^ k) * x r) ∧
        q < 2 ^ v r)) ∧
    (∀ {q c k : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 3 ≤ q → 1 ≤ c → 1 ≤ k →
      CycleMinusChain q c x v k → x k = x 0 →
      let S := qShiftSum v k
      2 ^ S < q ^ k ∧
      (∃ r < k,
        q * (q ^ k - 2 ^ S) * x r ≤ c * k * q ^ k ∧
        (2 ≤ k → q * (q ^ k - 2 ^ S) * x r < c * k * q ^ k) ∧
        2 ^ v r < q) ∧
      (∃ r < k,
        c * (q ^ k + (k - 1) * 2 ^ S) ≤ q * (q ^ k - 2 ^ S) * x r ∧
        (2 ≤ k → c * (q ^ k + (k - 1) * 2 ^ S) < q * (q ^ k - 2 ^ S) * x r) ∧
        2 ^ v ((r + k - 1) % k) < q)) :=
  ⟨fun hq hq3 hc hk hch hcyc => general_shift_plus_sandwich hq hq3 hc hk hch hcyc,
    fun hq hq3 hc hk hch hcyc => general_shift_minus_sandwich hq hq3 hc hk hch hcyc⟩

/-! ## §2. Universal Pure-`ℕ` Two-Sided Hercher–Eliahou Minimum/Maximum Proximity & Strip Kills -/

/-- **Universal Pure-`ℕ` Two-Sided Hercher–Eliahou Minimum/Maximum Exponential Proximity & Depth-`d`
Upper/Lower-Strip Kills (`∀ k ≥ 1`, `∀ q ≥ 3` Odd, `∀ c ≥ 1`, ZERO `ℝ`, ZERO `Real.log`, ZERO Baker)**:
1. **`q x + c` (`∀ i < k, M ≤ x i ∧ x i ≤ U`)**:
   - **Lower exponential proximity**: `(q * U + c * k) * q ^ k ≤ q * U * 2 ^ S` (strict `<` for `2 ≤ k`),
   - **Upper exponential proximity**: `(q * M - c * (k - 1)) * 2 ^ S ≤ (q * M + c) * q ^ k` (strict `<` for `2 ≤ k`),
   - **Depth-`d` Upper-Strip Kill (`q ^ k < 2 ^ (S - d)`)**:
     **`q * (2 ^ d - 1) * M < c * (1 + (k - 1) * 2 ^ d)`** (at `d = 1`: `q * M < c * (2 * k - 1)`!).
2. **`q x - c` (`∀ i < k, M ≤ x i ∧ x i ≤ U`)**:
   - **Lower exponential proximity**: `(q * M - c * k) * q ^ k ≤ q * M * 2 ^ S` (strict `<` for `2 ≤ k`),
   - **Upper exponential proximity**: `(q * U + c * (k - 1)) * 2 ^ S ≤ (q * U - c) * q ^ k` (strict `<` for `2 ≤ k`),
   - **Depth-`d` Lower-Strip Kill (`2 ^ (S + d) < q ^ k`)**:
     **`q * (2 ^ d - 1) * M < c * k * 2 ^ d`**! -/
theorem universal_min_max_exponential_proximity_and_strip_kills :
    (∀ {q c k M U : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 3 ≤ q → 1 ≤ c → 1 ≤ k →
      CyclePlusChain q c x v k → x k = x 0 →
      (∀ i < k, M ≤ x i) → (∀ i < k, x i ≤ U) →
      let S := qShiftSum v k
      (q * U + c * k) * q ^ k ≤ q * U * 2 ^ S ∧
      (2 ≤ k → (q * U + c * k) * q ^ k < q * U * 2 ^ S) ∧
      (q * M - c * (k - 1)) * 2 ^ S ≤ (q * M + c) * q ^ k ∧
      (2 ≤ k → c * (k - 1) ≤ q * M → (q * M - c * (k - 1)) * 2 ^ S < (q * M + c) * q ^ k) ∧
      (∀ d, 1 ≤ d → d ≤ S → q ^ k < 2 ^ (S - d) →
        q * (2 ^ d - 1) * M < c * (1 + (k - 1) * 2 ^ d))) ∧
    (∀ {q c k M U : ℕ} {x v : ℕ → ℕ},
      q % 2 = 1 → 3 ≤ q → 1 ≤ c → 1 ≤ k →
      CycleMinusChain q c x v k → x k = x 0 →
      (∀ i < k, M ≤ x i) → (∀ i < k, x i ≤ U) →
      let S := qShiftSum v k
      (q * M - c * k) * q ^ k ≤ q * M * 2 ^ S ∧
      (2 ≤ k → c * k ≤ q * M → (q * M - c * k) * q ^ k < q * M * 2 ^ S) ∧
      (q * U + c * (k - 1)) * 2 ^ S ≤ (q * U - c) * q ^ k ∧
      (2 ≤ k → c ≤ q * U → (q * U + c * (k - 1)) * 2 ^ S < (q * U - c) * q ^ k) ∧
      (∀ d, 1 ≤ d → 2 ^ (S + d) < q ^ k → q * (2 ^ d - 1) * M < c * k * 2 ^ d)) := by
  constructor
  · intro q c k M U x v hqodd hq3 hc hk hch hcyc hM hU S
    obtain ⟨hltD, ⟨r₁, hr₁, hup_le, hup_lt, _⟩, ⟨r₂, hr₂, hlo_le, hlo_lt, _⟩⟩ :=
      universal_general_shift_argmax_argmin_cycle_sandwich.1 hqodd hq3 hc hk hch hcyc
    have hD_add : (2 ^ S - q ^ k) + q ^ k = 2 ^ S := Nat.sub_add_cancel (le_of_lt hltD)
    have hlo_U : c * k * q ^ k ≤ q * (2 ^ S - q ^ k) * U :=
      le_trans hlo_le (Nat.mul_le_mul_left _ (hU r₂ hr₂))
    have hup_M : q * (2 ^ S - q ^ k) * M ≤ c * (q ^ k + (k - 1) * 2 ^ S) :=
      le_trans (Nat.mul_le_mul_left _ (hM r₁ hr₁)) hup_le
    have hU_eq : q * (2 ^ S - q ^ k) * U + q * U * q ^ k = q * U * 2 ^ S := by
      calc q * (2 ^ S - q ^ k) * U + q * U * q ^ k
          = q * U * ((2 ^ S - q ^ k) + q ^ k) := by ring
        _ = q * U * 2 ^ S := by rw [hD_add]
    have hM_eq : q * (2 ^ S - q ^ k) * M + q * M * q ^ k = q * M * 2 ^ S := by
      calc q * (2 ^ S - q ^ k) * M + q * M * q ^ k
          = q * M * ((2 ^ S - q ^ k) + q ^ k) := by ring
        _ = q * M * 2 ^ S := by rw [hD_add]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : (q * U + c * k) * q ^ k = c * k * q ^ k + q * U * q ^ k := by ring
      omega
    · intro hk2
      have hlo_U' : c * k * q ^ k < q * (2 ^ S - q ^ k) * U :=
        lt_of_lt_of_le (hlo_lt hk2) (Nat.mul_le_mul_left _ (hU r₂ hr₂))
      have : (q * U + c * k) * q ^ k = c * k * q ^ k + q * U * q ^ k := by ring
      omega
    · by_cases hck : c * (k - 1) ≤ q * M
      · have hsub : (q * M - c * (k - 1)) * 2 ^ S + c * (k - 1) * 2 ^ S = q * M * 2 ^ S := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hck]
        have hR : c * (q ^ k + (k - 1) * 2 ^ S) + q * M * q ^ k =
            (q * M + c) * q ^ k + c * (k - 1) * 2 ^ S := by ring
        omega
      · have h0 : q * M - c * (k - 1) = 0 := by omega
        rw [h0, zero_mul]; exact Nat.zero_le _
    · intro hk2 hck
      have hup_M' : q * (2 ^ S - q ^ k) * M < c * (q ^ k + (k - 1) * 2 ^ S) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (hM r₁ hr₁)) (hup_lt hk2)
      have hsub : (q * M - c * (k - 1)) * 2 ^ S + c * (k - 1) * 2 ^ S = q * M * 2 ^ S := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hck]
      have hR : c * (q ^ k + (k - 1) * 2 ^ S) + q * M * q ^ k =
          (q * M + c) * q ^ k + c * (k - 1) * 2 ^ S := by ring
      omega
    · intro d hd1 hdS hdep
      have h2S_split : 2 ^ S = 2 ^ d * 2 ^ (S - d) := by
        rw [← pow_add, show d + (S - d) = S by omega]
      have hq_lt : 2 ^ d * q ^ k < 2 ^ S := by
        rw [h2S_split]; exact Nat.mul_lt_mul_of_pos_left hdep (Nat.pow_pos (by decide))
      have h2d_ge2 : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
      have hD_lb : (2 ^ d - 1) * 2 ^ S < 2 ^ d * (2 ^ S - q ^ k) := by
        have h1 : (2 ^ d - 1) * 2 ^ S + 2 ^ S = 2 ^ d * 2 ^ S := by
          calc (2 ^ d - 1) * 2 ^ S + 2 ^ S = ((2 ^ d - 1) + 1) * 2 ^ S := by ring
            _ = 2 ^ d * 2 ^ S := by rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega]
        have h2 : 2 ^ d * (2 ^ S - q ^ k) + 2 ^ d * q ^ k = 2 ^ d * 2 ^ S := by
          rw [← Nat.mul_add, hD_add]
        omega
      have hL : q * (2 ^ d - 1) * M * 2 ^ S ≤ 2 ^ d * (q * (2 ^ S - q ^ k) * M) := by
        have hstep : (2 ^ d - 1) * 2 ^ S * (q * M) ≤ 2 ^ d * (2 ^ S - q ^ k) * (q * M) :=
          Nat.mul_le_mul_right _ (le_of_lt hD_lb)
        have hA : (2 ^ d - 1) * 2 ^ S * (q * M) = q * (2 ^ d - 1) * M * 2 ^ S := by ring
        have hB : 2 ^ d * (2 ^ S - q ^ k) * (q * M) = 2 ^ d * (q * (2 ^ S - q ^ k) * M) := by ring
        rwa [hA, hB] at hstep
      have hR : 2 ^ d * (c * (q ^ k + (k - 1) * 2 ^ S)) <
          c * (1 + (k - 1) * 2 ^ d) * 2 ^ S := by
        have h1 : 2 ^ d * (q ^ k + (k - 1) * 2 ^ S) < (1 + (k - 1) * 2 ^ d) * 2 ^ S := by
          have hE1 : 2 ^ d * (q ^ k + (k - 1) * 2 ^ S) = 2 ^ d * q ^ k + (k - 1) * 2 ^ d * 2 ^ S := by ring
          have hE2 : (1 + (k - 1) * 2 ^ d) * 2 ^ S = 2 ^ S + (k - 1) * 2 ^ d * 2 ^ S := by ring
          omega
        have h2 := Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < c)
        have hE3 : c * (2 ^ d * (q ^ k + (k - 1) * 2 ^ S)) = 2 ^ d * (c * (q ^ k + (k - 1) * 2 ^ S)) := by ring
        have hE4 : c * ((1 + (k - 1) * 2 ^ d) * 2 ^ S) = c * (1 + (k - 1) * 2 ^ d) * 2 ^ S := by ring
        rwa [hE3, hE4] at h2
      have hcomb : q * (2 ^ d - 1) * M * 2 ^ S < c * (1 + (k - 1) * 2 ^ d) * 2 ^ S :=
        lt_of_le_of_lt (le_trans hL (Nat.mul_le_mul_left _ hup_M)) hR
      exact Nat.lt_of_mul_lt_mul_right hcomb
  · intro q c k M U x v hqodd hq3 hc hk hch hcyc hM hU S
    obtain ⟨hltD, ⟨r₁, hr₁, hup_le, hup_lt, _⟩, ⟨r₂, hr₂, hlo_le, hlo_lt, _⟩⟩ :=
      universal_general_shift_argmax_argmin_cycle_sandwich.2 hqodd hq3 hc hk hch hcyc
    have hD_add : (q ^ k - 2 ^ S) + 2 ^ S = q ^ k := Nat.sub_add_cancel (le_of_lt hltD)
    have hup_M : q * (q ^ k - 2 ^ S) * M ≤ c * k * q ^ k :=
      le_trans (Nat.mul_le_mul_left _ (hM r₁ hr₁)) hup_le
    have hlo_U : c * (q ^ k + (k - 1) * 2 ^ S) ≤ q * (q ^ k - 2 ^ S) * U :=
      le_trans hlo_le (Nat.mul_le_mul_left _ (hU r₂ hr₂))
    have hM_eq : q * (q ^ k - 2 ^ S) * M + q * M * 2 ^ S = q * M * q ^ k := by
      calc q * (q ^ k - 2 ^ S) * M + q * M * 2 ^ S
          = q * M * ((q ^ k - 2 ^ S) + 2 ^ S) := by ring
        _ = q * M * q ^ k := by rw [hD_add]
    have hU_eq : q * (q ^ k - 2 ^ S) * U + q * U * 2 ^ S = q * U * q ^ k := by
      calc q * (q ^ k - 2 ^ S) * U + q * U * 2 ^ S
          = q * U * ((q ^ k - 2 ^ S) + 2 ^ S) := by ring
        _ = q * U * q ^ k := by rw [hD_add]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_cases hck : c * k ≤ q * M
      · have hsub : (q * M - c * k) * q ^ k + c * k * q ^ k = q * M * q ^ k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hck]
        omega
      · have h0 : q * M - c * k = 0 := by omega
        rw [h0, zero_mul]; exact Nat.zero_le _
    · intro hk2 hck
      have hup_M' : q * (q ^ k - 2 ^ S) * M < c * k * q ^ k :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (hM r₁ hr₁)) (hup_lt hk2)
      have hsub : (q * M - c * k) * q ^ k + c * k * q ^ k = q * M * q ^ k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hck]
      omega
    · have hcq : c ≤ q * U := by
        have hpos : 0 < q * (q ^ k - 2 ^ S) * U := by
          have : 0 < c * (q ^ k + (k - 1) * 2 ^ S) :=
            Nat.mul_pos (by omega) (by have := Nat.pow_pos (by omega : 0 < q) (n := k); omega)
          omega
        have hUpos : 1 ≤ U := by
          by_contra h0
          have hU0 : U = 0 := by omega
          subst hU0; simp at hpos
        have h1 : c * q ^ k ≤ q * (q ^ k - 2 ^ S) * U := by
          have : c * q ^ k ≤ c * (q ^ k + (k - 1) * 2 ^ S) := Nat.mul_le_mul_left c (by omega)
          omega
        have h2 : q * (q ^ k - 2 ^ S) * U ≤ q * U * q ^ k := by omega
        exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (Nat.pow_pos (by omega))
      have hsub : (q * U - c) * q ^ k + c * q ^ k = q * U * q ^ k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hcq]
      have hL : c * (q ^ k + (k - 1) * 2 ^ S) + q * U * 2 ^ S =
          (q * U + c * (k - 1)) * 2 ^ S + c * q ^ k := by ring
      omega
    · intro hk2 hcq
      have hlo_U' : c * (q ^ k + (k - 1) * 2 ^ S) < q * (q ^ k - 2 ^ S) * U :=
        lt_of_lt_of_le (hlo_lt hk2) (Nat.mul_le_mul_left _ (hU r₂ hr₂))
      have hsub : (q * U - c) * q ^ k + c * q ^ k = q * U * q ^ k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hcq]
      have hL : c * (q ^ k + (k - 1) * 2 ^ S) + q * U * 2 ^ S =
          (q * U + c * (k - 1)) * 2 ^ S + c * q ^ k := by ring
      omega
    · intro d hd1 hdep
      have h2d_ge2 : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
      have h2S_lt : 2 ^ d * 2 ^ S < q ^ k := by rw [← pow_add, Nat.add_comm]; exact hdep
      have hD_lb : (2 ^ d - 1) * q ^ k < 2 ^ d * (q ^ k - 2 ^ S) := by
        have h1 : (2 ^ d - 1) * q ^ k + q ^ k = 2 ^ d * q ^ k := by
          calc (2 ^ d - 1) * q ^ k + q ^ k = ((2 ^ d - 1) + 1) * q ^ k := by ring
            _ = 2 ^ d * q ^ k := by rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega]
        have h2 : 2 ^ d * (q ^ k - 2 ^ S) + 2 ^ d * 2 ^ S = 2 ^ d * q ^ k := by
          rw [← Nat.mul_add, hD_add]
        omega
      by_cases hM0 : M = 0
      · subst hM0
        simp only [mul_zero]
        exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by decide))
      · have hL : q * (2 ^ d - 1) * M * q ^ k < 2 ^ d * (q * (q ^ k - 2 ^ S) * M) := by
          have hstep := Nat.mul_lt_mul_of_pos_right hD_lb (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < M))
          have hA : (2 ^ d - 1) * q ^ k * (q * M) = q * (2 ^ d - 1) * M * q ^ k := by ring
          have hB : 2 ^ d * (q ^ k - 2 ^ S) * (q * M) = 2 ^ d * (q * (q ^ k - 2 ^ S) * M) := by ring
          rwa [hA, hB] at hstep
        have hR : 2 ^ d * (c * k * q ^ k) = c * k * 2 ^ d * q ^ k := by ring
        have hcomb : q * (2 ^ d - 1) * M * q ^ k < c * k * 2 ^ d * q ^ k := by
          calc q * (2 ^ d - 1) * M * q ^ k
              < 2 ^ d * (q * (q ^ k - 2 ^ S) * M) := hL
            _ ≤ 2 ^ d * (c * k * q ^ k) := Nat.mul_le_mul_left _ hup_M
            _ = c * k * 2 ^ d * q ^ k := hR
        exact Nat.lt_of_mul_lt_mul_right hcomb

/-! ## §3. Instant Zero-Sieve Small-Period `3x + 1` Cycle Exclusion (`k ∈ {1, 2, 3, 4, 6, 7}`) &
Exact `k = 5` `S = 8` Lock -/

private theorem collatz_nontrivial_ge_seven {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hch : CyclePlusChain 3 1 x v k) (hcyc : x k = x 0)
    (hnt : ∀ i < k, 1 < x i) :
    ∀ i < k, 7 ≤ x i := by
  have hne5 : ∀ i < k, x i ≠ 5 := by
    intro i hi h5
    have hst := (hch.2 i hi).2
    rw [h5] at hst
    have hodd_next : x ((i + 1) % k) % 2 = 1 :=
      (hch.1 ((i + 1) % k) (le_of_lt (Nat.mod_lt _ (by omega)))).2
    have hnext_eq : x (i + 1) = x ((i + 1) % k) := by
      by_cases hlt : i + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]
      · have : i + 1 = k := by omega
        rw [this, Nat.mod_self, hcyc]
    rw [hnext_eq] at hst
    have hgt1 : 1 < x ((i + 1) % k) := hnt ((i + 1) % k) (Nat.mod_lt _ (by omega))
    have hge3 : 3 ≤ x ((i + 1) % k) := by omega
    -- 2 ^ v i * x_next = 16 with x_next odd ≥ 3 is impossible (x_next ∣ 16)!
    have hdvd : x ((i + 1) % k) ∣ 16 := ⟨2 ^ v i, by rw [mul_comm]; exact hst.symm⟩
    have hle16 : x ((i + 1) % k) ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    have hodd_val : x ((i + 1) % k) = 3 ∨ x ((i + 1) % k) = 5 ∨ x ((i + 1) % k) = 7 ∨
        x ((i + 1) % k) = 9 ∨ x ((i + 1) % k) = 11 ∨ x ((i + 1) % k) = 13 ∨
        x ((i + 1) % k) = 15 := by omega
    rcases hodd_val with h | h | h | h | h | h | h <;> rw [h] at hdvd <;> exact absurd hdvd (by decide)
  intro i hi
  have hodd : x i % 2 = 1 := (hch.1 i (le_of_lt hi)).2
  have hgt1 : 1 < x i := hnt i hi
  have hne3 : x i ≠ 3 := by
    intro h3
    have hst := (hch.2 i hi).2
    rw [h3] at hst
    have hodd_next : x ((i + 1) % k) % 2 = 1 :=
      (hch.1 ((i + 1) % k) (le_of_lt (Nat.mod_lt _ (by omega)))).2
    have hnext_eq : x (i + 1) = x ((i + 1) % k) := by
      by_cases hlt : i + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]
      · have : i + 1 = k := by omega
        rw [this, Nat.mod_self, hcyc]
    rw [hnext_eq] at hst
    have hv1 : 1 ≤ v i := (hch.2 i hi).1
    have h2v_ge2 : 2 ≤ 2 ^ v i := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ v i := Nat.pow_le_pow_right (by decide) hv1
    have hx5 : x ((i + 1) % k) = 5 := by
      have hdvd : x ((i + 1) % k) ∣ 10 := ⟨2 ^ v i, by rw [mul_comm]; exact hst.symm⟩
      have hle10 : x ((i + 1) % k) ≤ 10 := Nat.le_of_dvd (by decide) hdvd
      have hgt1' := hnt ((i + 1) % k) (Nat.mod_lt _ (by omega))
      have hcases : x ((i + 1) % k) = 3 ∨ x ((i + 1) % k) = 5 ∨
          x ((i + 1) % k) = 7 ∨ x ((i + 1) % k) = 9 := by omega
      rcases hcases with h | h | h | h
      · rw [h] at hdvd; exact absurd hdvd (by decide)
      · exact h
      · rw [h] at hdvd; exact absurd hdvd (by decide)
      · rw [h] at hdvd; exact absurd hdvd (by decide)
    exact hne5 ((i + 1) % k) (Nat.mod_lt _ (by omega)) hx5
  have h5 := hne5 i hi
  omega

/-- **Instant Zero-Sieve Small-Period `3x + 1` Cycle Exclusion (`k ∈ {1, 2, 3, 4, 6, 7}`) &
Exact `k = 5` `S = 8` Lock (ZERO Shift-Vector Enumeration, ZERO `2 ^ 71`, ZERO Baker!)**:
1. Every element of a nontrivial `3x + 1` cycle (`∀ i < k, 1 < x i`) satisfies **`7 ≤ x i`**;
2. Substituting `M = 7` into `(22 - k) * 2 ^ S < 22 * 3 ^ k` proves **NO nontrivial `3x + 1` cycle
   exists of period `k ∈ {1, 2, 3, 4, 6, 7}`** without enumerating a single shift vector!
3. Every hypothetical nontrivial `k = 5` `3x + 1` cycle is locked to **`qShiftSum v 5 = 8`** (`D = 13`)! -/
theorem collatz_zero_sieve_min_ge_seven_and_small_period_kills_1_2_3_4_6_7 :
    (∀ {k : ℕ} {x v : ℕ → ℕ}, 1 ≤ k → CyclePlusChain 3 1 x v k → x k = x 0 →
      (∀ i < k, 1 < x i) → ∀ i < k, 7 ≤ x i) ∧
    (∀ k ∈ ([1, 2, 3, 4, 6, 7] : List ℕ),
      ¬ ∃ (x v : ℕ → ℕ), CyclePlusChain 3 1 x v k ∧ x k = x 0 ∧ ∀ i < k, 1 < x i) ∧
    (∀ {x v : ℕ → ℕ}, CyclePlusChain 3 1 x v 5 → x 5 = x 0 → (∀ i < 5, 1 < x i) →
      qShiftSum v 5 = 8) := by
  refine ⟨fun hk hch hcyc hnt => collatz_nontrivial_ge_seven hk hch hcyc hnt, ?_, ?_⟩
  · intro k hk_mem
    rintro ⟨x, v, hch, hcyc, hnt⟩
    have hk_pos : 1 ≤ k := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem; omega
    have hge7 := collatz_nontrivial_ge_seven hk_pos hch hcyc hnt
    set S := qShiftSum v k
    have hltD := (exact_fundamental_cycle_equation_plus_and_minus.1 le_rfl hk_pos hch hcyc).1
    obtain ⟨_, ⟨r₁, hr₁, hup_le, _, _⟩, _⟩ :=
      universal_general_shift_argmax_argmin_cycle_sandwich.1
        (q := 3) (c := 1) (by decide) (by decide) le_rfl hk_pos hch hcyc
    have hM : 3 * (2 ^ S - 3 ^ k) * 7 ≤ 1 * (3 ^ k + (k - 1) * 2 ^ S) :=
      le_trans (Nat.mul_le_mul_left _ (hge7 r₁ hr₁)) hup_le
    have hD_add : (2 ^ S - 3 ^ k) + 3 ^ k = 2 ^ S := Nat.sub_add_cancel (le_of_lt hltD)
    have hM_eq : 3 * (2 ^ S - 3 ^ k) * 7 + 21 * 3 ^ k = 21 * 2 ^ S := by
      calc 3 * (2 ^ S - 3 ^ k) * 7 + 21 * 3 ^ k = 21 * ((2 ^ S - 3 ^ k) + 3 ^ k) := by ring
        _ = 21 * 2 ^ S := by rw [hD_add]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
    rcases hk_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · -- k = 1: 21 * 2^S ≤ 22 * 3 = 66 ⇒ 2^S ≤ 3, contradicting 3 < 2^S!
      change 3 ^ 1 < 2 ^ S at hltD
      norm_num at hM hM_eq hltD; omega
    · -- k = 2: 20 * 2^S ≤ 22 * 9 = 198 ⇒ 2^S ≤ 9, contradicting 9 < 2^S (2^4 = 16)!
      have hS4 : 4 ≤ S := by
        by_contra hlt4; have : 2 ^ S ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at this hltD; omega
      have h2S : 16 ≤ 2 ^ S := by calc 16 = 2 ^ 4 := by decide
                                     _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS4
      norm_num at hM hM_eq; omega
    · -- k = 3: 19 * 2^S ≤ 22 * 27 = 594, yet S ≥ 5 ⇒ 2^S ≥ 32 ⇒ 19 * 32 = 608 > 594!
      have hS5 : 5 ≤ S := by
        by_contra hlt5; have : 2 ^ S ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at this hltD; omega
      have h2S : 32 ≤ 2 ^ S := by calc 32 = 2 ^ 5 := by decide
                                     _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS5
      norm_num at hM hM_eq; omega
    · -- k = 4: 18 * 2^S ≤ 22 * 81 = 1782, yet S ≥ 7 ⇒ 2^S ≥ 128 ⇒ 18 * 128 = 2304 > 1782!
      have hS7 : 7 ≤ S := by
        by_contra hlt7; have : 2 ^ S ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at this hltD; omega
      have h2S : 128 ≤ 2 ^ S := by calc 128 = 2 ^ 7 := by decide
                                      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS7
      norm_num at hM hM_eq; omega
    · -- k = 6: 16 * 2^S ≤ 22 * 729 = 16038, yet S ≥ 10 ⇒ 2^S ≥ 1024 ⇒ 16 * 1024 = 16384 > 16038!
      have hS10 : 10 ≤ S := by
        by_contra hlt10; have : 2 ^ S ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at this hltD; omega
      have h2S : 1024 ≤ 2 ^ S := by calc 1024 = 2 ^ 10 := by decide
                                       _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS10
      norm_num at hM hM_eq; omega
    · -- k = 7: 15 * 2^S ≤ 22 * 2187 = 48114, yet S ≥ 12 ⇒ 2^S ≥ 4096 ⇒ 15 * 4096 = 61440 > 48114!
      have hS12 : 12 ≤ S := by
        by_contra hlt12; have : 2 ^ S ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at this hltD; omega
      have h2S : 4096 ≤ 2 ^ S := by calc 4096 = 2 ^ 12 := by decide
                                       _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS12
      norm_num at hM hM_eq; omega
  · intro x v hch hcyc hnt
    have hge7 := collatz_nontrivial_ge_seven (by decide) hch hcyc hnt
    set S := qShiftSum v 5
    have hltD := (exact_fundamental_cycle_equation_plus_and_minus.1 le_rfl (by decide) hch hcyc).1
    obtain ⟨_, ⟨r₁, hr₁, hup_le, _, _⟩, _⟩ :=
      universal_general_shift_argmax_argmin_cycle_sandwich.1
        (q := 3) (c := 1) (by decide) (by decide) le_rfl (by decide) hch hcyc
    have hM : 3 * (2 ^ S - 3 ^ 5) * 7 ≤ 1 * (3 ^ 5 + (5 - 1) * 2 ^ S) :=
      le_trans (Nat.mul_le_mul_left _ (hge7 r₁ hr₁)) hup_le
    have hD_add : (2 ^ S - 3 ^ 5) + 3 ^ 5 = 2 ^ S := Nat.sub_add_cancel (le_of_lt hltD)
    have hM_eq : 3 * (2 ^ S - 3 ^ 5) * 7 + 21 * 3 ^ 5 = 21 * 2 ^ S := by
      calc 3 * (2 ^ S - 3 ^ 5) * 7 + 21 * 3 ^ 5 = 21 * ((2 ^ S - 3 ^ 5) + 3 ^ 5) := by ring
        _ = 21 * 2 ^ S := by rw [hD_add]
    have hS_ge8 : 8 ≤ S := by
      by_contra hlt8; have : 2 ^ S ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at this hltD; omega
    have hS_le8 : S ≤ 8 := by
      by_contra hgt8
      have h2S : 512 ≤ 2 ^ S := by calc 512 = 2 ^ 9 := by decide
                                      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hM hM_eq; omega
    omega

/-! ## §4. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`) -/

/-- **Mandatory Triple Falsification (`0` Non-Standard Assumptions)**:
1. **`3x + 1 {1}` (`k = 1, S = 2`)**: attains LITERAL EQUALITY on BOTH sides of our two-sided
   `x_min`/`x_max` band (`(3 * 1 + 1) * 3 = 12 = 3 * 1 * 4` AND `(3 * 1 - 0) * 4 = 12 = (3 * 1 + 1) * 3`)!
2. **`3x - 1 {5, 7}` (`k = 2`) & `3x - 1 {17, 25, 37, 55, 41, 61, 91}` (`k = 7`)**:
   satisfy the dual `q x - c` two-sided band AND falsify `3x + 1`'s `k ∈ {2, 7}` kills!
3. **ALL THREE genuine positive `5x + 1` cycles (`{1, 3}` [`k = 2`], `{13, 33, 83}` [`k = 3`],
   `{17, 43, 27}` [`k = 3`])**: satisfy the exact two-sided `5x + 1` band AND falsify `3x + 1`'s
   `k ∈ {2, 3}` kills!
4. **Affine falsifiers `3x + 5 {23, 37, 29}` (`k = 3`) & `3x + 13 {319, 485, 367, 557, 421}`
   (`k = 5, S = 8, D = 13`)**: satisfy the exact `3x + c` two-sided band and attain the exact
   `k = 5, S = 8` survivor slot! -/
theorem falsification_general_shift_two_sided_band_three_x_minus_one_affine_and_five_x_plus_one_triple :
    -- (1) 3x + 1 {1}: literal equality on BOTH sides of our two-sided band
    (((3 * 1 + 1 : ℕ) = 2 ^ 2 * 1) ∧
      ((3 * 1 + 1 * 1) * 3 ^ 1 : ℕ) = 3 * 1 * 2 ^ 2 ∧
      ((3 * 1 - 1 * 0) * 2 ^ 2 : ℕ) = (3 * 1 + 1) * 3 ^ 1) ∧
    -- (2) 3x - 1 {5, 7} (k = 2) & {17..91} (k = 7): exact dual band + falsifying k ∈ {2, 7}
    (((3 * 5 - 1 : ℕ) = 2 ^ 1 * 7 ∧ (3 * 7 - 1 : ℕ) = 2 ^ 2 * 5 ∧
        ((3 * 5 - 1 * 2) * 3 ^ 2 : ℕ) < 3 * 5 * 2 ^ 3 ∧
        ((3 * 7 + 1 * 1) * 2 ^ 3 : ℕ) < (3 * 7 - 1) * 3 ^ 2) ∧
      ((3 * 17 - 1 : ℕ) = 2 ^ 1 * 25 ∧ (3 * 25 - 1 : ℕ) = 2 ^ 1 * 37 ∧
        (3 * 37 - 1 : ℕ) = 2 ^ 1 * 55 ∧ (3 * 55 - 1 : ℕ) = 2 ^ 2 * 41 ∧
        (3 * 41 - 1 : ℕ) = 2 ^ 1 * 61 ∧ (3 * 61 - 1 : ℕ) = 2 ^ 1 * 91 ∧
        (3 * 91 - 1 : ℕ) = 2 ^ 4 * 17 ∧
        ((3 * 17 - 1 * 7) * 3 ^ 7 : ℕ) < 3 * 17 * 2 ^ 11 ∧
        ((3 * 91 + 1 * 6) * 2 ^ 11 : ℕ) < (3 * 91 - 1) * 3 ^ 7)) ∧
    -- (3) ALL THREE genuine positive 5x + 1 cycles: exact two-sided 5x + 1 band
    (((5 * 1 + 1 : ℕ) = 2 ^ 1 * 3 ∧ (5 * 3 + 1 : ℕ) = 2 ^ 4 * 1 ∧
        ((5 * 3 + 1 * 2) * 5 ^ 2 : ℕ) < 5 * 3 * 2 ^ 5 ∧
        ((5 * 1 - 1 * 1) * 2 ^ 5 : ℕ) < (5 * 1 + 1) * 5 ^ 2) ∧
      ((5 * 13 + 1 : ℕ) = 2 ^ 1 * 33 ∧ (5 * 33 + 1 : ℕ) = 2 ^ 1 * 83 ∧
        (5 * 83 + 1 : ℕ) = 2 ^ 5 * 13 ∧
        ((5 * 83 + 1 * 3) * 5 ^ 3 : ℕ) < 5 * 83 * 2 ^ 7 ∧
        ((5 * 13 - 1 * 2) * 2 ^ 7 : ℕ) < (5 * 13 + 1) * 5 ^ 3) ∧
      ((5 * 17 + 1 : ℕ) = 2 ^ 1 * 43 ∧ (5 * 43 + 1 : ℕ) = 2 ^ 3 * 27 ∧
        (5 * 27 + 1 : ℕ) = 2 ^ 3 * 17 ∧
        ((5 * 43 + 1 * 3) * 5 ^ 3 : ℕ) < 5 * 43 * 2 ^ 7 ∧
        ((5 * 17 - 1 * 2) * 2 ^ 7 : ℕ) < (5 * 17 + 1) * 5 ^ 3)) ∧
    -- (4) Affine falsifiers 3x + 5 {23, 37, 29} (k = 3) & 3x + 13 {319..421} (k = 5, S = 8)
    (((3 * 23 + 5 : ℕ) = 2 ^ 1 * 37 ∧ (3 * 37 + 5 : ℕ) = 2 ^ 2 * 29 ∧
        (3 * 29 + 5 : ℕ) = 2 ^ 2 * 23 ∧
        ((3 * 37 + 5 * 3) * 3 ^ 3 : ℕ) < 3 * 37 * 2 ^ 5 ∧
        ((3 * 23 - 5 * 2) * 2 ^ 5 : ℕ) < (3 * 23 + 5) * 3 ^ 3) ∧
      ((3 * 319 + 13 : ℕ) = 2 ^ 1 * 485 ∧ (3 * 485 + 13 : ℕ) = 2 ^ 2 * 367 ∧
        (3 * 367 + 13 : ℕ) = 2 ^ 1 * 557 ∧ (3 * 557 + 13 : ℕ) = 2 ^ 2 * 421 ∧
        (3 * 421 + 13 : ℕ) = 2 ^ 2 * 319 ∧
        ((3 * 557 + 13 * 5) * 3 ^ 5 : ℕ) < 3 * 557 * 2 ^ 8 ∧
        ((3 * 319 - 13 * 4) * 2 ^ 8 : ℕ) < (3 * 319 + 13) * 3 ^ 5)) := by
  decide

end UniversalGeneralShiftArgmaxArgminCycleSandwich

end
