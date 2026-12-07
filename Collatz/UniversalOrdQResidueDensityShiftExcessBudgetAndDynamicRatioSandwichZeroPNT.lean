module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalSignedWNAFGapCollapseAndRationalTwoAdicCycleRepulsionZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal `ord_q(2)` Mod-`q` Residue-Frequency Law, Global Shift-Excess & Mod-`4`/Mod-`8` Node-Density Laws, and Dynamic `x_min / x_max` Ratio Sandwich (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Baker/PNT/Sieves)

This module proves global cycle-wide conservation, frequency, and dynamic-ratio theorems across
ALL `k` nodes of ANY positive `k`-step `q x ± 1` cycle (`∀ q ≥ 3` odd, `∀ k ≥ 1`), with ZERO
constants, ZERO Baker/Rhin/PNT/log, and ZERO valley sieves:

1. **§1. Universal Multiplicative-Order `ord_q(2)` Mod-`q` Residue-Frequency Law (`∀ q ≥ 3` Odd, `∀ k ≥ 1`)**:
   - `universal_ord_q_plus_residue_frequency` & `universal_ord_q_minus_residue_frequency`:
     For ANY odd `q ≥ 3` and ANY `o ≥ 2` with `∀ 1 ≤ r < o, 2 ^ r % q ≠ 1` (e.g. `o = ord_q(2)`:
     `q = 3 ⇒ o = 2`, `q = 5 ⇒ o = 4`, `q = 7 ⇒ o = 3`, `q = 11 ⇒ o = 10`):
     - On EVERY `q x + 1` cycle (`x k = x 0`), EVERY node `x j ≡ 1 (mod q)` forces `o ≤ v_{j-1}`, hence:
       **`(o - 1) * countModQ q 1 x k + k ≤ qShiftSum v k`**, and with floor `∀ r ≤ k, M ≤ x r`:
       **`(2 * M) ^ k * 2 ^ ((o - 1) * countModQ q 1 x k) ≤ (q * M + 1) ^ k`**!
       - Nontrivial `3x + 1` (`o = 2, M = 3`): **`3 ^ k * 2 ^ countModQ 3 1 x k < 5 ^ k`** (`< 73.7%`),
         hence **`6 ^ k < 5 ^ k * 2 ^ countModQ 3 2 x k`** (**OVER `26.3%` — approaching `41.5%` —
         of ALL nodes on every nontrivial `3x + 1` cycle MUST be `≡ 2 (mod 3)`**)!
       - `5x + 1` (`o = 4, M = 1`): **`8 ^ countModQ 5 1 x k ≤ 3 ^ k`** (razor-edge `8 ≤ 9` on `{1, 3}`!)!
     - On EVERY `q x - 1` cycle (`x k = x 0`), EVERY node `x j ≡ q - 1 (mod q)` forces `o ≤ v_{j-1}`, hence:
       **`(o - 1) * countModQ q (q - 1) x k + k ≤ qShiftSum v k`** and
       **`2 ^ k * 2 ^ ((o - 1) * countModQ q (q - 1) x k) < q ^ k`**
       (attained with **LITERAL EXACT EQUALITY `3 == S`** on `3x - 1 {5, 7}` and **`5 == S`** on `5x + 1 {1, 3}`!)!
2. **§2. Universal Shift-Excess Budget, `v_max` Ceiling, & Exact Mod-`4`/Mod-`8` Node-Density Laws**:
   - `universal_shift_excess_and_threshold_budget`: For EVERY `t ≥ 2` and EVERY `j < k`:
     - **`(t - 1) * countGe t v k + k ≤ qShiftSum v k`**,
     - **`v j + (k - 1) ≤ qShiftSum v k`**!
   - `collatz_exact_mod4_mod8_node_density_laws`: Proves the exact `mod 4 / mod 8` partition
     `v j = 1 ↔ x j % 4 = 3`, `v j = 2 ↔ x j % 8 = 1`, `3 ≤ v j ↔ x j % 8 = 5`, yielding:
     - **`6 ^ k < 5 ^ k * 2 ^ countModQ 4 3 x k`** (`> 26.3%` of all nodes `≡ 3 mod 4`, approaching `41.5%`!),
     - **`3 ^ k * 4 ^ countModQ 8 5 x k < 5 ^ k`** (`< 36.85%` of all nodes `≡ 5 mod 8`, approaching `< 29.25%`!),
     - **`3 ^ k * 2 ^ v j < 2 * 5 ^ k`** (`v_max < 0.737 k + 1`, approaching `< 0.585 k + 1`!)!
   - `universal_qx_minus_shift_frequency_and_vmax_laws`: For ALL `q x - 1` cycles:
     **`2 ^ k * 2 ^ ((t - 1) * countGe t v k) < q ^ k`**, **`4 ^ k < q ^ k * 2 ^ countEq 1 v k`**,
     and **`2 ^ k * 2 ^ v j < 2 * q ^ k`**!
3. **§3. Universal Dynamic `x_min / x_max` Ratio Sandwich (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
   - `universal_qx_plus_dynamic_ratio_sandwich`: For ANY `x_min ≤ x r ≤ x_max` (`∀ r ≤ k`):
     1. Lower `v_max` bridge: **`2 ^ v j * x_min ≤ q * x_max + 1`** (`∀ j < k`),
     2. Upper `(q / 2)^{k - 1}` bridge (`x_min < x_max`): **`(q - 2) * 2 ^ (k - 1) * x_max < q ^ (k - 1) * ((q - 2) * x_min + 1)`**!
   - `universal_qx_minus_dynamic_ratio_sandwich`: For ALL `q x - 1` cycles:
     1. Lower `v_max` bridge: **`2 ^ v j * x_min ≤ q * x_max - 1`** (`∀ j < k`),
     2. Upper `(q / 2)^{k - 1}` bridge (`x_min < x_max`): **`2 ^ (k - 1) * x_max < q ^ (k - 1) * x_min`**!
     (**LITERAL EXACT EQUALITY** on `2 ^ v_max * x_min == q * x_max ± 1` across `4` of the `5` genuine cycles!)
4. **§4. Mandatory Triple Falsification & Exact Sharpness Attainments**:
   - `3x - 1 {5, 7}` & `{17..91}` exact equalities (`(o-1)·cnt + k == S`, `20 == 20`, `272 == 272`, `14 < 15`);
   - ALL `3` genuine positive `5x + 1` cycles (`(o-1)·cnt + k == S` on `{1, 3}`, `16 == 16`, `416 == 416`, `8 ≤ 9`);
   - `ℤ_{(2)}` rational `1`-cycle **`1 / 13`** BREAKING `6 ^ k < 5 ^ k * 2 ^ k_1` (`6 > 5`) & `3 ^ k * 2 ^ #{≡ 1 mod 3} < 5 ^ k` (`6 > 5`)!
-/

@[expose] public section

namespace UniversalOrdQResidueAndDynamicRatioTheory

open UniversalNineFourthsAndAllOddQEntropy
open UniversalSignedWNAFGapCollapseAndRationalRepulsion
open UniversalNegativeRationalRepulsionAndDualQXTheory

/-! ## §0. Lightweight Pure-`ℕ` Cycle Counters & Shift-Product Helpers -/

section CycleCountersAndHelpers

/-- Count indices `i < n` where `x i % q = target`. -/
def countModQ (q target : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countModQ q target x n + if x n % q = target then 1 else 0

/-- Count indices `i < n` where `t ≤ v i`. -/
def countGe (t : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countGe t v n + if t ≤ v n then 1 else 0

/-- Count indices `i < n` where `v i = t`. -/
def countEq (t : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countEq t v n + if v n = t then 1 else 0

private theorem countModQ_congr {q target : ℕ} {x y : ℕ → ℕ} :
    ∀ n, (∀ i < n, x i % q = target ↔ y i % q = target) → countModQ q target x n = countModQ q target y n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [countModQ]
    rw [ih (fun i hi => h i (by omega))]
    by_cases hx : x n % q = target
    · have hy : y n % q = target := (h n (by omega)).mp hx
      simp [hx, hy]
    · have hy : y n % q ≠ target := fun hy => hx ((h n (by omega)).mpr hy)
      simp [hx, hy]

private theorem countModQ_shift_one {q target k : ℕ} {x : ℕ → ℕ} (hcyc : x k = x 0) :
    countModQ q target (fun i => x (i + 1)) k = countModQ q target x k := by
  have hrec : ∀ m, countModQ q target (fun i => x (i + 1)) m + (if x 0 % q = target then 1 else 0) =
      countModQ q target x m + (if x m % q = target then 1 else 0) := by
    intro m; induction m with
    | zero => simp [countModQ]
    | succ m ih =>
      simp only [countModQ] at ih ⊢
      omega
  have hk_eq := hrec k
  rw [hcyc] at hk_eq
  omega

private theorem countEq_one_add_countGe_two {v : ℕ → ℕ} :
    ∀ n, (∀ i < n, 1 ≤ v i) → countEq 1 v n + countGe 2 v n = n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h1
    have hprev := ih (fun i hi => h1 i (by omega))
    have hvn : 1 ≤ v n := h1 n (by omega)
    simp only [countEq, countGe]
    by_cases h : v n = 1
    · simp [h]; omega
    · have h2 : 2 ≤ v n := by omega
      simp [h, h2]; omega

private theorem posQSyrChain_shift_product_le {q M k : ℕ} {x v : ℕ → ℕ}
    (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0) (hgeM : ∀ i ≤ k, M ≤ x i) :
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

private theorem posQSyrMinusChain_shift_product_lt {q k : ℕ} {x v : ℕ → ℕ}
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

private theorem strict_not_five_pow {k a : ℕ} (hk : 1 ≤ k) (hle : 3 ^ k * 2 ^ a ≤ 5 ^ k) :
    3 ^ k * 2 ^ a < 5 ^ k := by
  have hne : 3 ^ k * 2 ^ a ≠ 5 ^ k := by
    intro heq
    have h5div : 5 ∣ 5 ^ k := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_right 5 _
    rw [← heq] at h5div
    have hcop : Nat.Coprime 5 (3 ^ k * 2 ^ a) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) (Nat.Coprime.pow_right _ (by decide))
    have h51 : 5 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 5) h5div
      rwa [hcop.gcd_eq_one] at this
    omega
  omega

end CycleCountersAndHelpers

/-! ## §1. Universal Multiplicative-Order `ord_q(2)` Mod-`q` Residue-Frequency Law -/

section OrdQResidueFrequencyLaws

/-- **UNIVERSAL `ord_q(2)` MOD-`q` RESIDUE-FREQUENCY LAW (`q x + 1`, `∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
For ANY odd `q ≥ 3`, ANY `o ≥ 2` with `∀ 1 ≤ r < o, 2 ^ r % q ≠ 1` (e.g. `o = ord_q(2)`),
and ANY positive `k`-step `q x + 1` cycle (`x k = x 0`):
1. Every node `x (i + 1) ≡ 1 (mod q)` forces `o ≤ v i`,
2. **`(o - 1) * countModQ q 1 x k + k ≤ qShiftSum v k`**,
3. For ANY floor `M ≥ 1` (`∀ r ≤ k, M ≤ x r`):
   **`(2 * M) ^ k * 2 ^ ((o - 1) * countModQ q 1 x k) ≤ (q * M + 1) ^ k`**! -/
theorem universal_ord_q_plus_residue_frequency {q o k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (ho : 2 ≤ o) (hord : ∀ r, 1 ≤ r → r < o → 2 ^ r % q ≠ 1)
    (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0) :
    (∀ i < k, x (i + 1) % q = 1 → o ≤ v i) ∧
    (o - 1) * countModQ q 1 x k + k ≤ qShiftSum v k ∧
    (∀ M : ℕ, 1 ≤ M → (∀ r ≤ k, M ≤ x r) →
      (2 * M) ^ k * 2 ^ ((o - 1) * countModQ q 1 x k) ≤ (q * M + 1) ^ k) := by
  have hstep_o : ∀ i < k, x (i + 1) % q = 1 → o ≤ v i := by
    intro i hi hmod1
    obtain ⟨hv1, hstep⟩ := hchain.2 i hi
    have h2mod : 2 ^ v i % q = 1 := by
      have hm := congrArg (· % q) hstep
      rw [Nat.mul_mod, hmod1, mul_one, Nat.mod_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hm
      exact hm
    by_contra hlt; push Not at hlt
    exact hord (v i) hv1 hlt h2mod
  have hsum_shift : ∀ n ≤ k, (o - 1) * countModQ q 1 (fun i => x (i + 1)) n + n ≤ qShiftSum v n := by
    intro n; induction n with
    | zero => intro _; simp [countModQ, qShiftSum]
    | succ n ih =>
      intro hnk
      have hprev := ih (by omega)
      have hv1 : 1 ≤ v n := (hchain.2 n (by omega)).1
      simp only [countModQ, qShiftSum]
      by_cases hm : x (n + 1) % q = 1
      · have hvo : o ≤ v n := hstep_o n (by omega) hm
        simp only [hm, ↓reduceIte, Nat.mul_add, mul_one]
        omega
      · simp only [hm, ↓reduceIte, add_zero]
        omega
  have hcnt_le : (o - 1) * countModQ q 1 x k + k ≤ qShiftSum v k := by
    have h1 := hsum_shift k le_rfl
    rwa [countModQ_shift_one hcyc] at h1
  refine ⟨hstep_o, hcnt_le, fun M _ hgeM => ?_⟩
  have hprod := posQSyrChain_shift_product_le hchain hcyc hgeM
  calc (2 * M) ^ k * 2 ^ ((o - 1) * countModQ q 1 x k)
      = M ^ k * 2 ^ ((o - 1) * countModQ q 1 x k + k) := by rw [Nat.mul_pow, pow_add]; ring
    _ ≤ M ^ k * 2 ^ qShiftSum v k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcnt_le)
    _ ≤ (q * M + 1) ^ k := hprod

/-- **HEADLINE `3x + 1` MOD-`3` & `5x + 1` MOD-`5` RESIDUE-FREQUENCY LAWS (`∀ k ≥ 1`, ZERO Constants!)**:
1. On EVERY nontrivial `k`-step `3x + 1` cycle (`∀ r ≤ k, 1 < x r`):
   - `countModQ 3 1 x k + countModQ 3 2 x k = k` (no multiples of `3`!),
   - **`3 ^ k * 2 ^ countModQ 3 1 x k < 5 ^ k`** (`< 73.7%` of all nodes `≡ 1 mod 3`),
   - **`6 ^ k < 5 ^ k * 2 ^ countModQ 3 2 x k`** (`> 26.3%` — approaching `41.5%` — MUST be `≡ 2 mod 3`!),
2. On EVERY positive `k`-step `5x + 1` cycle: **`8 ^ countModQ 5 1 x k ≤ 3 ^ k`** (`≤ 52.8%`, razor-edge `8 ≤ 9` on `{1, 3}`!)! -/
theorem collatz_mod3_and_five_x_mod5_residue_density_laws :
    (∀ {k : ℕ} {x v : ℕ → ℕ}, 1 ≤ k → PosQSyrChain 3 x v k → x k = x 0 →
      (∀ r ≤ k, 1 < x r) →
      countModQ 3 1 x k + countModQ 3 2 x k = k ∧
      3 ^ k * 2 ^ countModQ 3 1 x k < 5 ^ k ∧
      6 ^ k < 5 ^ k * 2 ^ countModQ 3 2 x k) ∧
    (∀ {k : ℕ} {x v : ℕ → ℕ}, 1 ≤ k → PosQSyrChain 5 x v k → x k = x 0 →
      8 ^ countModQ 5 1 x k ≤ 3 ^ k) := by
  refine ⟨?_, ?_⟩
  · intro k x v hk hchain hcyc hnontriv
    have hge3 : ∀ r ≤ k, 3 ≤ x r := by
      intro r hr; have := hnontriv r hr; have := (hchain.1 r hr).2; omega
    have hnot3 : ∀ i < k, x i % 3 ≠ 0 := by
      intro i hi h0
      have hstep : ∃ prev w, 2 ^ w * x i = 3 * prev + 1 := by
        by_cases hi0 : i = 0
        · subst hi0
          refine ⟨x (k - 1), v (k - 1), ?_⟩
          have h := (hchain.2 (k - 1) (by omega)).2
          rw [show k - 1 + 1 = k by omega, hcyc] at h; exact h
        · refine ⟨x (i - 1), v (i - 1), ?_⟩
          have h := (hchain.2 (i - 1) (by omega)).2
          rw [show i - 1 + 1 = i by omega] at h; exact h
      obtain ⟨prev, w, hst⟩ := hstep
      have hm := congrArg (· % 3) hst
      rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod, Nat.mul_add_mod] at hm; omega
    have hpart : ∀ n ≤ k, countModQ 3 1 x n + countModQ 3 2 x n = n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hnk
        have hprev := ih (by omega)
        have hnz := hnot3 n (by omega)
        have hlt3 : x n % 3 < 3 := Nat.mod_lt _ (by decide)
        simp only [countModQ]
        by_cases h1 : x n % 3 = 1
        · simp [h1]; omega
        · have h2 : x n % 3 = 2 := by omega
          simp [h2]; omega
    have hsum := hpart k le_rfl
    have hord3 : ∀ r, 1 ≤ r → r < 2 → 2 ^ r % 3 ≠ 1 := by
      intro r hr1 hr2
      have hr : r = 1 := by omega
      rw [hr]; decide
    have hbd := (universal_ord_q_plus_residue_frequency (by decide) (by decide) hord3 hchain hcyc).2.2 3 (by decide) hge3
    have hle5 : 3 ^ k * 2 ^ countModQ 3 1 x k ≤ 5 ^ k := by
      have h1 : 2 ^ k * (3 ^ k * 2 ^ countModQ 3 1 x k) ≤ 2 ^ k * 5 ^ k := by
        have hl : (2 * 3) ^ k * 2 ^ ((2 - 1) * countModQ 3 1 x k) = 2 ^ k * (3 ^ k * 2 ^ countModQ 3 1 x k) := by
          rw [Nat.mul_pow, show 2 - 1 = 1 by decide, one_mul]; ring
        have hr : (3 * 3 + 1) ^ k = 2 ^ k * 5 ^ k := by rw [show 3 * 3 + 1 = 2 * 5 by decide, Nat.mul_pow]
        rw [← hl, ← hr]; exact hbd
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
    have hlt5 : 3 ^ k * 2 ^ countModQ 3 1 x k < 5 ^ k := strict_not_five_pow hk hle5
    refine ⟨hsum, hlt5, ?_⟩
    have hpow2 : 2 ^ k = 2 ^ countModQ 3 1 x k * 2 ^ countModQ 3 2 x k := by rw [← pow_add, hsum]
    calc 6 ^ k = 3 ^ k * 2 ^ k := by rw [show 6 = 3 * 2 by decide, Nat.mul_pow]
      _ = (3 ^ k * 2 ^ countModQ 3 1 x k) * 2 ^ countModQ 3 2 x k := by rw [hpow2]; ring
      _ < 5 ^ k * 2 ^ countModQ 3 2 x k := Nat.mul_lt_mul_of_pos_right hlt5 (Nat.pow_pos (by decide))
  · intro k x v hk hchain hcyc
    have hord5 : ∀ r, 1 ≤ r → r < 4 → 2 ^ r % 5 ≠ 1 := by
      intro r hr1 hr4
      have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have hge1 : ∀ r ≤ k, 1 ≤ x r := fun r hr => (hchain.1 r hr).1
    have hbd := (universal_ord_q_plus_residue_frequency (by decide) (by decide) hord5 hchain hcyc).2.2 1 le_rfl hge1
    have h1 : 2 ^ k * 8 ^ countModQ 5 1 x k ≤ 2 ^ k * 3 ^ k := by
      have hl : (2 * 1) ^ k * 2 ^ ((4 - 1) * countModQ 5 1 x k) = 2 ^ k * 8 ^ countModQ 5 1 x k := by
        rw [mul_one, show 4 - 1 = 3 by decide, pow_mul]; norm_num
      have hr : (5 * 1 + 1) ^ k = 2 ^ k * 3 ^ k := by rw [show 5 * 1 + 1 = 2 * 3 by decide, Nat.mul_pow]
      rw [← hl, ← hr]; exact hbd
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))

/-- **UNIVERSAL DUAL `q x - 1` `ord_q(2)` MOD-`q` RESIDUE-FREQUENCY LAW (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
For ANY odd `q ≥ 3`, ANY `o ≥ 2` with `∀ 1 ≤ r < o, 2 ^ r % q ≠ 1`, and ANY positive `k`-step
`q x - 1` cycle (`x k = x 0`):
1. Every node `x (i + 1) ≡ q - 1 (mod q)` forces `o ≤ v i`,
2. **`(o - 1) * countModQ q (q - 1) x k + k ≤ qShiftSum v k`** (attained with EXACT EQUALITY on `3x - 1 {5, 7}`!),
3. **`2 ^ k * 2 ^ ((o - 1) * countModQ q (q - 1) x k) < q ^ k`**! -/
theorem universal_ord_q_minus_residue_frequency {q o k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (ho : 2 ≤ o) (hord : ∀ r, 1 ≤ r → r < o → 2 ^ r % q ≠ 1)
    (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0) :
    (∀ i < k, x (i + 1) % q = q - 1 → o ≤ v i) ∧
    (o - 1) * countModQ q (q - 1) x k + k ≤ qShiftSum v k ∧
    2 ^ k * 2 ^ ((o - 1) * countModQ q (q - 1) x k) < q ^ k := by
  have hstep_o : ∀ i < k, x (i + 1) % q = q - 1 → o ≤ v i := by
    intro i hi hmod_m1
    obtain ⟨hv1, hstep⟩ := hchain.2 i hi
    have hqx1 : 1 ≤ q * x i := Nat.mul_pos (by omega) (hchain.1 i (by omega)).1
    have hplus : 2 ^ v i * x (i + 1) + 1 = q * x i := by omega
    have hmod_add : (2 ^ v i * (q - 1) + 1) % q = 0 := by
      calc (2 ^ v i * (q - 1) + 1) % q
          = ((2 ^ v i % q * ((q - 1) % q)) % q + 1 % q) % q := by rw [Nat.add_mod, Nat.mul_mod]
        _ = ((2 ^ v i % q * (x (i + 1) % q)) % q + 1 % q) % q := by
            rw [Nat.mod_eq_of_lt (by omega : q - 1 < q), hmod_m1]
        _ = (2 ^ v i * x (i + 1) + 1) % q := by rw [← Nat.mul_mod, ← Nat.add_mod]
        _ = (q * x i) % q := by rw [hplus]
        _ = 0 := Nat.mul_mod_right q (x i)
    have h2mod : 2 ^ v i % q = 1 := by
      have h1 : 2 ^ v i * (q - 1) + 2 ^ v i = 2 ^ v i * q := by
        calc 2 ^ v i * (q - 1) + 2 ^ v i = 2 ^ v i * (q - 1) + 2 ^ v i * 1 := by ring
          _ = 2 ^ v i * ((q - 1) + 1) := by rw [← Nat.mul_add]
          _ = 2 ^ v i * q := by rw [show q - 1 + 1 = q by omega]
      have h2 : (2 ^ v i * (q - 1) + 1) + (2 ^ v i - 1) = 2 ^ v i * q := by
        have : 1 ≤ 2 ^ v i := Nat.one_le_pow _ 2 (by decide)
        omega
      have h3 : (2 ^ v i - 1) % q = 0 := by
        have hm := congrArg (· % q) h2
        rw [Nat.add_mod, hmod_add, zero_add, Nat.mod_mod, Nat.mul_mod_left] at hm
        exact hm
      have h1le : 1 ≤ 2 ^ v i := Nat.one_le_pow _ 2 (by decide)
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h3
      have : 2 ^ v i = q * m + 1 := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
    by_contra hlt; push Not at hlt
    exact hord (v i) hv1 hlt h2mod
  have hsum_shift : ∀ n ≤ k, (o - 1) * countModQ q (q - 1) (fun i => x (i + 1)) n + n ≤ qShiftSum v n := by
    intro n; induction n with
    | zero => intro _; simp [countModQ, qShiftSum]
    | succ n ih =>
      intro hnk
      have hprev := ih (by omega)
      have hv1 : 1 ≤ v n := (hchain.2 n (by omega)).1
      simp only [countModQ, qShiftSum]
      by_cases hm : x (n + 1) % q = q - 1
      · have hvo : o ≤ v n := hstep_o n (by omega) hm
        simp only [hm, ↓reduceIte, Nat.mul_add, mul_one]
        omega
      · simp only [hm, ↓reduceIte, add_zero]
        omega
  have hcnt_le : (o - 1) * countModQ q (q - 1) x k + k ≤ qShiftSum v k := by
    have h1 := hsum_shift k le_rfl
    rwa [countModQ_shift_one hcyc] at h1
  refine ⟨hstep_o, hcnt_le, ?_⟩
  have hlt := posQSyrMinusChain_shift_product_lt hq hk hchain hcyc
  calc 2 ^ k * 2 ^ ((o - 1) * countModQ q (q - 1) x k)
      = 2 ^ ((o - 1) * countModQ q (q - 1) x k + k) := by rw [pow_add, mul_comm]
    _ ≤ 2 ^ qShiftSum v k := Nat.pow_le_pow_right (by decide) hcnt_le
    _ < q ^ k := hlt

end OrdQResidueFrequencyLaws

/-! ## §2. Universal Shift-Excess Budget, `v_max` Ceiling, & Exact Mod-`4`/Mod-`8` Node-Density Laws -/

section ShiftExcessAndModEightDensity

/-- **UNIVERSAL SHIFT-EXCESS BUDGET & `v_max` CEILING (`∀ k ≥ 1`, ZERO Constants!)**:
For ANY shift function `v : ℕ → ℕ` with `∀ i < k, 1 ≤ v i`:
1. For EVERY `t ≥ 2`: **`(t - 1) * countGe t v k + k ≤ qShiftSum v k`**,
2. For EVERY `j < k`: **`v j + (k - 1) ≤ qShiftSum v k`**! -/
theorem universal_shift_excess_and_vmax_budget {k : ℕ} {v : ℕ → ℕ} (hv1 : ∀ i < k, 1 ≤ v i) :
    (∀ t, 2 ≤ t → (t - 1) * countGe t v k + k ≤ qShiftSum v k) ∧
    (∀ j < k, v j + (k - 1) ≤ qShiftSum v k) := by
  refine ⟨fun t ht => ?_, fun j hj => ?_⟩
  · have hall : ∀ n ≤ k, (t - 1) * countGe t v n + n ≤ qShiftSum v n := by
      intro n; induction n with
      | zero => intro _; simp [countGe, qShiftSum]
      | succ n ih =>
        intro hnk
        have hprev := ih (by omega)
        have h1 : 1 ≤ v n := hv1 n (by omega)
        simp only [countGe, qShiftSum]
        by_cases h : t ≤ v n
        · simp only [h, ↓reduceIte, Nat.mul_add, mul_one]; omega
        · simp only [h, ↓reduceIte, add_zero]; omega
    exact hall k le_rfl
  · have hall : ∀ n ≤ k, j < n → v j + (n - 1) ≤ qShiftSum v n := by
      intro n; induction n with
      | zero => intro _ h; omega
      | succ n ih =>
        intro hnk hjn
        simp only [qShiftSum]
        by_cases hjeq : j = n
        · subst hjeq
          have hge_n : ∀ m ≤ j, m ≤ qShiftSum v m := by
            intro m; induction m with
            | zero => intro _; simp [qShiftSum]
            | succ m ihm =>
              intro hmj; have := ihm (by omega); have := hv1 m (by omega); simp only [qShiftSum]; omega
          have := hge_n j le_rfl
          omega
        · have hprev := ih (by omega) (by omega)
          have := hv1 n (by omega)
          omega
    exact hall k le_rfl hj

/-- **UNIVERSAL `q x + 1` SHIFT-FREQUENCY & `v_max` LAWS (`∀ q ≥ 3` Odd, `∀ t ≥ 2`, `∀ k ≥ 1`)**:
For EVERY positive `k`-step `q x + 1` cycle (`x k = x 0`) with floor `M ≥ 1` (`∀ r ≤ k, M ≤ x r`):
1. **`(2 * M) ^ k * 2 ^ ((t - 1) * countGe t v k) ≤ (q * M + 1) ^ k`** (`∀ t ≥ 2`),
2. **`(4 * M) ^ k ≤ (q * M + 1) ^ k * 2 ^ countEq 1 v k`**,
3. **`(2 * M) ^ k * 2 ^ v j ≤ 2 * (q * M + 1) ^ k`** (`∀ j < k`)! -/
theorem universal_qx_plus_shift_frequency_and_vmax_laws {q M k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    (hgeM : ∀ r ≤ k, M ≤ x r) :
    (∀ t, 2 ≤ t → (2 * M) ^ k * 2 ^ ((t - 1) * countGe t v k) ≤ (q * M + 1) ^ k) ∧
    (4 * M) ^ k ≤ (q * M + 1) ^ k * 2 ^ countEq 1 v k ∧
    (∀ j < k, (2 * M) ^ k * 2 ^ v j ≤ 2 * (q * M + 1) ^ k) := by
  have hprod := posQSyrChain_shift_product_le hchain hcyc hgeM
  have hv1 : ∀ i < k, 1 ≤ v i := fun i hi => (hchain.2 i hi).1
  have hbud := universal_shift_excess_and_vmax_budget hv1
  have ht_bd : ∀ t, 2 ≤ t → (2 * M) ^ k * 2 ^ ((t - 1) * countGe t v k) ≤ (q * M + 1) ^ k := by
    intro t ht
    have hle := hbud.1 t ht
    calc (2 * M) ^ k * 2 ^ ((t - 1) * countGe t v k)
        = M ^ k * 2 ^ ((t - 1) * countGe t v k + k) := by rw [Nat.mul_pow, pow_add]; ring
      _ ≤ M ^ k * 2 ^ qShiftSum v k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
      _ ≤ (q * M + 1) ^ k := hprod
  refine ⟨ht_bd, ?_, fun j hj => ?_⟩
  · have h2 := ht_bd 2 le_rfl
    rw [show 2 - 1 = 1 by decide, one_mul] at h2
    have hsum := countEq_one_add_countGe_two k hv1
    have hpow2 : 2 ^ k = 2 ^ countEq 1 v k * 2 ^ countGe 2 v k := by rw [← pow_add, hsum]
    calc (4 * M) ^ k = (2 * M) ^ k * 2 ^ k := by rw [show 4 * M = (2 * M) * 2 by ring, Nat.mul_pow]
      _ = ((2 * M) ^ k * 2 ^ countGe 2 v k) * 2 ^ countEq 1 v k := by rw [hpow2]; ring
      _ ≤ (q * M + 1) ^ k * 2 ^ countEq 1 v k := Nat.mul_le_mul_right _ h2
  · have hvj := hbud.2 j hj
    calc (2 * M) ^ k * 2 ^ v j = M ^ k * 2 ^ (v j + k) := by rw [Nat.mul_pow, pow_add]; ring
      _ = M ^ k * (2 * 2 ^ (v j + (k - 1))) := by
          congr 1; rw [show v j + k = (v j + (k - 1)) + 1 by omega, pow_succ']
      _ = 2 * (M ^ k * 2 ^ (v j + (k - 1))) := by ring
      _ ≤ 2 * (M ^ k * 2 ^ qShiftSum v k) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hvj))
      _ ≤ 2 * (q * M + 1) ^ k := Nat.mul_le_mul_left 2 hprod

/-- **EXACT MOD-`4` & MOD-`8` NODE-RESIDUE DENSITY LAWS FOR NONTRIVIAL `3x + 1` CYCLES (`∀ k ≥ 1`, ZERO Constants!)**:
On EVERY nontrivial `k`-step `3x + 1` cycle (`∀ r ≤ k, 1 < x r`):
1. Exact bijections: `countModQ 4 3 x k = countEq 1 v k`, `countModQ 8 1 x k = countEq 2 v k`,
   `countModQ 8 5 x k = countGe 3 v k`,
2. **`6 ^ k < 5 ^ k * 2 ^ countModQ 4 3 x k`** (`> 26.3%` — approaching `41.5%` — of all nodes are `≡ 3 mod 4`!),
3. **`3 ^ k * 4 ^ countModQ 8 5 x k < 5 ^ k`** (`< 36.85%` — approaching `< 29.25%` — of all nodes are `≡ 5 mod 8`!),
4. **`3 ^ k * 2 ^ v j < 2 * 5 ^ k`** (`∀ j < k`: `v_max < 0.737 k + 1`, approaching `< 0.585 k + 1`!)! -/
theorem collatz_exact_mod4_mod8_node_density_laws {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    (hnontriv : ∀ r ≤ k, 1 < x r) :
    countModQ 4 3 x k = countEq 1 v k ∧
    countModQ 8 1 x k = countEq 2 v k ∧
    countModQ 8 5 x k = countGe 3 v k ∧
    6 ^ k < 5 ^ k * 2 ^ countModQ 4 3 x k ∧
    3 ^ k * 4 ^ countModQ 8 5 x k < 5 ^ k ∧
    (∀ j < k, 3 ^ k * 2 ^ v j < 2 * 5 ^ k) := by
  have hge3 : ∀ r ≤ k, 3 ≤ x r := by
    intro r hr; have := hnontriv r hr; have := (hchain.1 r hr).2; omega
  have hmod_iff : ∀ i < k,
      (x i % 4 = 3 ↔ v i = 1) ∧
      (x i % 8 = 1 ↔ v i = 2) ∧
      (x i % 8 = 5 ↔ 3 ≤ v i) := by
    intro i hi
    obtain ⟨hv1, hstep⟩ := hchain.2 i hi
    have hxi_odd : x i % 2 = 1 := (hchain.1 i (by omega)).2
    have hx1_odd : x (i + 1) % 2 = 1 := (hchain.1 (i + 1) (by omega)).2
    have h1 : x i % 4 = 3 ↔ v i = 1 := by
      constructor
      · intro h43
        by_contra hne1
        have hv2 : 2 ≤ v i := by omega
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hv2
        rw [he, pow_add] at hstep
        have : 2 ^ 2 = 4 := by decide
        rw [this, mul_assoc] at hstep; omega
      · intro hv1eq
        rw [hv1eq, pow_one] at hstep; omega
    have h2 : x i % 8 = 1 ↔ v i = 2 := by
      constructor
      · intro h81
        have hne1 : v i ≠ 1 := fun h => by have := h1.mpr h; omega
        by_contra hne2
        have hv3 : 3 ≤ v i := by omega
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hv3
        rw [he, pow_add] at hstep
        have : 2 ^ 3 = 8 := by decide
        rw [this, mul_assoc] at hstep; omega
      · intro hv2eq
        rw [hv2eq] at hstep
        have : 2 ^ 2 = 4 := by decide
        rw [this] at hstep; omega
    have h3 : x i % 8 = 5 ↔ 3 ≤ v i := by
      constructor
      · intro h85
        have hne1 : v i ≠ 1 := fun h => by have := h1.mpr h; omega
        have hne2 : v i ≠ 2 := fun h => by have := h2.mpr h; omega
        omega
      · intro hv3
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hv3
        rw [he, pow_add] at hstep
        have : 2 ^ 3 = 8 := by decide
        rw [this, mul_assoc] at hstep; omega
    exact ⟨h1, h2, h3⟩
  have hcnt1 : ∀ n ≤ k, countModQ 4 3 x n = countEq 1 v n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hnk; simp only [countModQ, countEq, ih (by omega)]
      have h := (hmod_iff n (by omega)).1
      by_cases hp : x n % 4 = 3
      · simp [hp, h.mp hp]
      · have hq : ¬ (v n = 1) := fun hq => hp (h.mpr hq)
        simp [hp, hq]
  have hcnt2 : ∀ n ≤ k, countModQ 8 1 x n = countEq 2 v n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hnk; simp only [countModQ, countEq, ih (by omega)]
      have h := (hmod_iff n (by omega)).2.1
      by_cases hp : x n % 8 = 1
      · simp [hp, h.mp hp]
      · have hq : ¬ (v n = 2) := fun hq => hp (h.mpr hq)
        simp [hp, hq]
  have hcnt3 : ∀ n ≤ k, countModQ 8 5 x n = countGe 3 v n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hnk; simp only [countModQ, countGe, ih (by omega)]
      have h := (hmod_iff n (by omega)).2.2
      by_cases hp : x n % 8 = 5
      · simp [hp, h.mp hp]
      · have hq : ¬ (3 ≤ v n) := fun hq => hp (h.mpr hq)
        simp [hp, hq]
  have heq1 := hcnt1 k le_rfl
  have heq2 := hcnt2 k le_rfl
  have heq3 := hcnt3 k le_rfl
  have hfreq := universal_qx_plus_shift_frequency_and_vmax_laws hk hchain hcyc hge3
  -- 1. `6 ^ k < 5 ^ k * 2 ^ countEq 1 v k`:
  have h6le : 6 ^ k ≤ 5 ^ k * 2 ^ countEq 1 v k := by
    have h1 : 2 ^ k * 6 ^ k ≤ 2 ^ k * (5 ^ k * 2 ^ countEq 1 v k) := by
      have hl : (4 * 3) ^ k = 2 ^ k * 6 ^ k := by rw [show 4 * 3 = 2 * 6 by decide, Nat.mul_pow]
      have hr : (3 * 3 + 1) ^ k * 2 ^ countEq 1 v k = 2 ^ k * (5 ^ k * 2 ^ countEq 1 v k) := by
        rw [show 3 * 3 + 1 = 2 * 5 by decide, Nat.mul_pow]; ring
      rw [← hl, ← hr]; exact hfreq.2.1
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
  have h6lt : 6 ^ k < 5 ^ k * 2 ^ countEq 1 v k := by
    have hne : 6 ^ k ≠ 5 ^ k * 2 ^ countEq 1 v k := by
      intro heq
      have h5div : 5 ∣ 5 ^ k * 2 ^ countEq 1 v k := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
        rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right 5 _) _
      rw [← heq] at h5div
      have hcop : Nat.Coprime 5 (6 ^ k) := Nat.Coprime.pow_right _ (by decide)
      have h51 : 5 ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl 5) h5div
        rwa [hcop.gcd_eq_one] at this
      omega
    omega
  -- 2. `3 ^ k * 4 ^ countGe 3 v k < 5 ^ k`:
  have h4le : 3 ^ k * 4 ^ countGe 3 v k ≤ 5 ^ k := by
    have h3 := hfreq.1 3 (by decide)
    have h1 : 2 ^ k * (3 ^ k * 4 ^ countGe 3 v k) ≤ 2 ^ k * 5 ^ k := by
      have hl : (2 * 3) ^ k * 2 ^ ((3 - 1) * countGe 3 v k) = 2 ^ k * (3 ^ k * 4 ^ countGe 3 v k) := by
        rw [Nat.mul_pow, show 3 - 1 = 2 by decide, pow_mul]; norm_num; ring
      have hr : (3 * 3 + 1) ^ k = 2 ^ k * 5 ^ k := by rw [show 3 * 3 + 1 = 2 * 5 by decide, Nat.mul_pow]
      rw [← hl, ← hr]; exact h3
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
  have h4lt : 3 ^ k * 4 ^ countGe 3 v k < 5 ^ k := by
    have h1 : 3 ^ k * 2 ^ (2 * countGe 3 v k) ≤ 5 ^ k := by rw [pow_mul]; norm_num; exact h4le
    have h2 := strict_not_five_pow hk h1
    rw [pow_mul] at h2; norm_num at h2; exact h2
  refine ⟨heq1, heq2, heq3, by rwa [heq1], by rwa [heq3], fun j hj => ?_⟩
  have hvj := hfreq.2.2 j hj
  have hle : 3 ^ k * 2 ^ v j ≤ 2 * 5 ^ k := by
    have h1 : 2 ^ k * (3 ^ k * 2 ^ v j) ≤ 2 ^ k * (2 * 5 ^ k) := by
      have hl : (2 * 3) ^ k * 2 ^ v j = 2 ^ k * (3 ^ k * 2 ^ v j) := by rw [Nat.mul_pow]; ring
      have hr : 2 * (3 * 3 + 1) ^ k = 2 ^ k * (2 * 5 ^ k) := by
        rw [show 3 * 3 + 1 = 2 * 5 by decide, Nat.mul_pow]; ring
      rw [← hl, ← hr]; exact hvj
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
  have hne : 3 ^ k * 2 ^ v j ≠ 2 * 5 ^ k := by
    intro heq
    have h5div : 5 ∣ 2 * 5 ^ k := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; exact dvd_mul_of_dvd_right (dvd_mul_right 5 _) _
    rw [← heq] at h5div
    have hcop : Nat.Coprime 5 (3 ^ k * 2 ^ v j) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide)) (Nat.Coprime.pow_right _ (by decide))
    have h51 : 5 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 5) h5div
      rwa [hcop.gcd_eq_one] at this
    omega
  omega

/-- **UNIVERSAL DUAL `q x - 1` SHIFT-FREQUENCY & `v_max` LAWS (`∀ q ≥ 3` Odd, `∀ t ≥ 2`, `∀ k ≥ 1`)**:
On EVERY positive `k`-step `q x - 1` cycle (`x k = x 0`):
1. **`2 ^ k * 2 ^ ((t - 1) * countGe t v k) < q ^ k`** (`∀ t ≥ 2`),
2. **`4 ^ k < q ^ k * 2 ^ countEq 1 v k`** (for `3x - 1`: `> 41.5%` of all steps have `v j = 1`!),
3. **`2 ^ k * 2 ^ v j < 2 * q ^ k`** (`∀ j < k`)! -/
theorem universal_qx_minus_shift_frequency_and_vmax_laws {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0) :
    (∀ t, 2 ≤ t → 2 ^ k * 2 ^ ((t - 1) * countGe t v k) < q ^ k) ∧
    4 ^ k < q ^ k * 2 ^ countEq 1 v k ∧
    (∀ j < k, 2 ^ k * 2 ^ v j < 2 * q ^ k) := by
  have hlt := posQSyrMinusChain_shift_product_lt hq hk hchain hcyc
  have hv1 : ∀ i < k, 1 ≤ v i := fun i hi => (hchain.2 i hi).1
  have hbud := universal_shift_excess_and_vmax_budget hv1
  have ht_bd : ∀ t, 2 ≤ t → 2 ^ k * 2 ^ ((t - 1) * countGe t v k) < q ^ k := by
    intro t ht
    calc 2 ^ k * 2 ^ ((t - 1) * countGe t v k)
        = 2 ^ ((t - 1) * countGe t v k + k) := by rw [pow_add, mul_comm]
      _ ≤ 2 ^ qShiftSum v k := Nat.pow_le_pow_right (by decide) (hbud.1 t ht)
      _ < q ^ k := hlt
  refine ⟨ht_bd, ?_, fun j hj => ?_⟩
  · have h2 := ht_bd 2 le_rfl
    rw [show 2 - 1 = 1 by decide, one_mul] at h2
    have hsum := countEq_one_add_countGe_two k hv1
    have hpow2 : 2 ^ k = 2 ^ countEq 1 v k * 2 ^ countGe 2 v k := by rw [← pow_add, hsum]
    calc 4 ^ k = 2 ^ k * 2 ^ k := by rw [show 4 = 2 * 2 by decide, Nat.mul_pow]
      _ = (2 ^ k * 2 ^ countGe 2 v k) * 2 ^ countEq 1 v k := by rw [hpow2]; ring
      _ < q ^ k * 2 ^ countEq 1 v k := Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
  · calc 2 ^ k * 2 ^ v j = 2 ^ (v j + k) := by rw [pow_add, mul_comm]
      _ = 2 * 2 ^ (v j + (k - 1)) := by rw [show v j + k = (v j + (k - 1)) + 1 by omega, pow_succ']
      _ ≤ 2 * 2 ^ qShiftSum v k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (hbud.2 j hj))
      _ < 2 * q ^ k := Nat.mul_lt_mul_of_pos_left hlt (by decide)

end ShiftExcessAndModEightDensity

/-! ## §3. Universal Dynamic `x_min / x_max` Ratio Sandwich (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!) -/

section DynamicRatioSandwich

private theorem q_syr_plus_upper_arc {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hchain : PosQSyrChain q x v k) :
    ∀ t ≤ k, (q - 2) * 2 ^ t * x t < q ^ t * ((q - 2) * x 0 + 1) := by
  have hfull : ∀ m ≤ k, 2 ^ m * ((q - 2) * x m + 1) ≤ q ^ m * ((q - 2) * x 0 + 1) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hmk
      have hpm := ihm (by omega)
      obtain ⟨hm1, hsm⟩ := hchain.2 m (by omega)
      have h2v : 2 ≤ 2 ^ v m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm1)
      have h2m : 2 * x (m + 1) ≤ q * x m + 1 := by
        calc 2 * x (m + 1) ≤ 2 ^ v m * x (m + 1) := Nat.mul_le_mul_right _ h2v
          _ = q * x m + 1 := hsm
      have hstep_m : 2 * ((q - 2) * x (m + 1) + 1) ≤ q * ((q - 2) * x m + 1) := by
        have h1 : 2 * (q - 2) * x (m + 1) ≤ (q - 2) * (q * x m + 1) := by
          calc 2 * (q - 2) * x (m + 1) = (q - 2) * (2 * x (m + 1)) := by ring
            _ ≤ (q - 2) * (q * x m + 1) := Nat.mul_le_mul_left _ h2m
        have h2 : (q - 2) * (q * x m + 1) + 2 = q * ((q - 2) * x m + 1) := by
          have hz : (((q - 2) * (q * x m + 1) + 2 : ℕ) : ℤ) = ((q * ((q - 2) * x m + 1) : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub (show 2 ≤ q by omega)]; ring
          exact_mod_cast hz
        rw [Nat.mul_add, mul_one, ← mul_assoc]; omega
      calc 2 ^ (m + 1) * ((q - 2) * x (m + 1) + 1)
          = 2 ^ m * (2 * ((q - 2) * x (m + 1) + 1)) := by rw [pow_succ']; ring
        _ ≤ 2 ^ m * (q * ((q - 2) * x m + 1)) := Nat.mul_le_mul_left _ hstep_m
        _ = q * (2 ^ m * ((q - 2) * x m + 1)) := by ring
        _ ≤ q * (q ^ m * ((q - 2) * x 0 + 1)) := Nat.mul_le_mul_left _ hpm
        _ = q ^ (m + 1) * ((q - 2) * x 0 + 1) := by rw [pow_succ']; ring
  intro t htk
  have hle := hfull t htk
  have hpos : 0 < 2 ^ t := Nat.pow_pos (by decide)
  have : (q - 2) * 2 ^ t * x t + 2 ^ t = 2 ^ t * ((q - 2) * x t + 1) := by ring
  omega

private theorem q_syr_minus_upper_arc {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hchain : PosQSyrMinusChain q x v k) :
    ∀ t ≤ k, 1 ≤ t → 2 ^ t * x t < q ^ t * x 0 := by
  intro t; induction t with
  | zero => intro _ h; omega
  | succ t ih =>
    intro htk _
    obtain ⟨hv1, hstep⟩ := hchain.2 t (by omega)
    have hqx1 : 1 ≤ q * x t := Nat.mul_pos (by omega) (hchain.1 t (by omega)).1
    have h2lt : 2 * x (t + 1) < q * x t := by
      have h2v : 2 ≤ 2 ^ v t := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
      have : 2 * x (t + 1) ≤ 2 ^ v t * x (t + 1) := Nat.mul_le_mul_right _ h2v
      omega
    cases t with
    | zero => simpa using h2lt
    | succ t' =>
      have hprev := ih (by omega) (by omega)
      calc 2 ^ (t' + 1 + 1) * x (t' + 1 + 1)
          = 2 ^ (t' + 1) * (2 * x (t' + 1 + 1)) := by rw [pow_succ']; ring
        _ < 2 ^ (t' + 1) * (q * x (t' + 1)) := Nat.mul_lt_mul_of_pos_left h2lt (Nat.pow_pos (by decide))
        _ = q * (2 ^ (t' + 1) * x (t' + 1)) := by ring
        _ < q * (q ^ (t' + 1) * x 0) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
        _ = q ^ (t' + 1 + 1) * x 0 := by rw [pow_succ']; ring

/-- **UNIVERSAL DYNAMIC `x_min / x_max` RATIO SANDWICH (`q x + 1`, `∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
For EVERY positive `k`-step `q x + 1` cycle (`x k = x 0`) bounded by `x_min ≤ x r ≤ x_max` (`∀ r ≤ k`)
attained at `x i_min = x_min` and `x i_max = x_max` (`i_min, i_max ≤ k`):
1. **Lower `v_max` bridge**: **`2 ^ v j * x_min ≤ q * x_max + 1`** (`∀ j < k`),
2. **Upper `(q / 2)^{k - 1}` bridge**: whenever `x_min < x_max`,
   **`(q - 2) * 2 ^ (k - 1) * x_max < q ^ (k - 1) * ((q - 2) * x_min + 1)`**!
(In particular for `3x + 1`: **`2 ^ v j * x_min ≤ 3 * x_max + 1`** AND **`2 ^ (k - 1) * x_max < 3 ^ (k - 1) * (x_min + 1)`**!) -/
theorem universal_qx_plus_dynamic_ratio_sandwich {q k x_min x_max i_min i_max : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    (hge : ∀ r ≤ k, x_min ≤ x r) (hle : ∀ r ≤ k, x r ≤ x_max)
    (hmin_att : i_min ≤ k ∧ x i_min = x_min) (hmax_att : i_max ≤ k ∧ x i_max = x_max) :
    (∀ j < k, 2 ^ v j * x_min ≤ q * x_max + 1) ∧
    (x_min < x_max → (q - 2) * 2 ^ (k - 1) * x_max < q ^ (k - 1) * ((q - 2) * x_min + 1)) := by
  refine ⟨fun j hj => ?_, fun hlt_mm => ?_⟩
  · have hstep := (hchain.2 j hj).2
    have h1 := hge (j + 1) (by omega)
    have h2 := hle j (by omega)
    calc 2 ^ v j * x_min ≤ 2 ^ v j * x (j + 1) := Nat.mul_le_mul_left _ h1
      _ = q * x j + 1 := hstep
      _ ≤ q * x_max + 1 := by have := Nat.mul_le_mul_left q h2; omega
  · set a := i_min % k
    set b := i_max % k
    have ha_lt : a < k := Nat.mod_lt _ (by omega)
    have hb_lt : b < k := Nat.mod_lt _ (by omega)
    have hxa : x a = x_min := by
      by_cases h : i_min = k
      · rw [show a = 0 by dsimp only [a]; rw [h, Nat.mod_self], ← hcyc, ← h]; exact hmin_att.2
      · rw [show a = i_min by dsimp only [a]; exact Nat.mod_eq_of_lt (by omega)]; exact hmin_att.2
    have hxb : x b = x_max := by
      by_cases h : i_max = k
      · rw [show b = 0 by dsimp only [b]; rw [h, Nat.mod_self], ← hcyc, ← h]; exact hmax_att.2
      · rw [show b = i_max by dsimp only [b]; exact Nat.mod_eq_of_lt (by omega)]; exact hmax_att.2
    have hne_ab : a ≠ b := fun h => by rw [h, hxb] at hxa; omega
    set t := (b + k - a) % k
    have ht_lt : t < k := Nat.mod_lt _ (by omega)
    have ht_pos : 1 ≤ t := by
      by_contra h0; have ht0 : t = 0 := by omega
      dsimp only [t] at ht0
      by_cases hab : a ≤ b
      · rw [show b + k - a = (b - a) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at ht0
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at ht0; omega
    have hat_eq : (a + t) % k = b := by
      dsimp only [t]
      by_cases hab : a ≤ b
      · have h1 : (b + k - a) % k = b - a := by
          rw [show b + k - a = (b - a) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb_lt]
      · have h1 : (b + k - a) % k = b + k - a := Nat.mod_eq_of_lt (by omega)
        rw [h1, show a + (b + k - a) = b + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
    -- Build rotated chain of length `k` starting at `a`:
    set xr : ℕ → ℕ := fun n => x ((a + n) % k)
    set vr : ℕ → ℕ := fun n => v ((a + n) % k)
    have hch_r : PosQSyrChain q xr vr k := by
      refine ⟨fun i _ => hchain.1 ((a + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
      set r := (a + i) % k
      have hr_lt : r < k := Nat.mod_lt _ (by omega)
      obtain ⟨hv1, hstep⟩ := hchain.2 r hr_lt
      refine ⟨hv1, ?_⟩
      dsimp only [xr, vr]
      have hmod_step : (a + (i + 1)) % k = (r + 1) % k := by
        dsimp only [r]
        rw [show a + (i + 1) = (a + i) + 1 by omega, Nat.add_mod (a + i) 1 k, ← Nat.mod_mod (a + i) k, ← Nat.add_mod, Nat.mod_mod]
      by_cases hlast : r + 1 < k
      · rw [hmod_step, Nat.mod_eq_of_lt hlast]; exact hstep
      · have hreq : r + 1 = k := by omega
        have hstep' : 2 ^ v r * x k = q * x r + 1 := by rwa [hreq] at hstep
        rw [hmod_step, hreq, Nat.mod_self, ← hcyc]; exact hstep'
    have harc := q_syr_plus_upper_arc hq hch_r t (le_of_lt ht_lt)
    have hxr0 : xr 0 = x_min := by dsimp only [xr]; rw [add_zero, Nat.mod_eq_of_lt ha_lt]; exact hxa
    have hxrt : xr t = x_max := by dsimp only [xr]; rw [hat_eq]; exact hxb
    rw [hxr0, hxrt] at harc
    -- Scale by `2 ^ (k - 1 - t) ≤ q ^ (k - 1 - t)`!
    have h2leq : 2 ^ (k - 1 - t) ≤ q ^ (k - 1 - t) := Nat.pow_le_pow_left (by omega) _
    have hexp2 : 2 ^ (k - 1) = 2 ^ t * 2 ^ (k - 1 - t) := by rw [← pow_add]; congr 1; omega
    have hexpq : q ^ (k - 1) = q ^ t * q ^ (k - 1 - t) := by rw [← pow_add]; congr 1; omega
    calc (q - 2) * 2 ^ (k - 1) * x_max
        = 2 ^ (k - 1 - t) * ((q - 2) * 2 ^ t * x_max) := by rw [hexp2]; ring
      _ < 2 ^ (k - 1 - t) * (q ^ t * ((q - 2) * x_min + 1)) := Nat.mul_lt_mul_of_pos_left harc (Nat.pow_pos (by decide))
      _ ≤ q ^ (k - 1 - t) * (q ^ t * ((q - 2) * x_min + 1)) := Nat.mul_le_mul_right _ h2leq
      _ = q ^ (k - 1) * ((q - 2) * x_min + 1) := by rw [hexpq]; ring

/-- **UNIVERSAL DUAL `q x - 1` DYNAMIC `x_min / x_max` RATIO SANDWICH (`∀ q ≥ 3` Odd, `∀ k ≥ 1`, ZERO Constants!)**:
For EVERY positive `k`-step `q x - 1` cycle (`x k = x 0`):
1. **`2 ^ v j * x_min ≤ q * x_max - 1`** (`∀ j < k`),
2. **`x_min < x_max → 2 ^ (k - 1) * x_max < q ^ (k - 1) * x_min`**!
(Attained with **LITERAL EXACT EQUALITY** `20 == 20` on `3x - 1 {5, 7}` & `272 == 272` on `{17..91}`, and razor-edge `14 < 15`!) -/
theorem universal_qx_minus_dynamic_ratio_sandwich {q k x_min x_max i_min i_max : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0)
    (hge : ∀ r ≤ k, x_min ≤ x r) (hle : ∀ r ≤ k, x r ≤ x_max)
    (hmin_att : i_min ≤ k ∧ x i_min = x_min) (hmax_att : i_max ≤ k ∧ x i_max = x_max) :
    (∀ j < k, 2 ^ v j * x_min ≤ q * x_max - 1) ∧
    (x_min < x_max → 2 ^ (k - 1) * x_max < q ^ (k - 1) * x_min) := by
  refine ⟨fun j hj => ?_, fun hlt_mm => ?_⟩
  · have hstep := (hchain.2 j hj).2
    have h1 := hge (j + 1) (by omega)
    have h2 := hle j (by omega)
    have hqx : q * x j ≤ q * x_max := Nat.mul_le_mul_left q h2
    calc 2 ^ v j * x_min ≤ 2 ^ v j * x (j + 1) := Nat.mul_le_mul_left _ h1
      _ = q * x j - 1 := hstep
      _ ≤ q * x_max - 1 := by omega
  · set a := i_min % k
    set b := i_max % k
    have ha_lt : a < k := Nat.mod_lt _ (by omega)
    have hb_lt : b < k := Nat.mod_lt _ (by omega)
    have hxa : x a = x_min := by
      by_cases h : i_min = k
      · rw [show a = 0 by dsimp only [a]; rw [h, Nat.mod_self], ← hcyc, ← h]; exact hmin_att.2
      · rw [show a = i_min by dsimp only [a]; exact Nat.mod_eq_of_lt (by omega)]; exact hmin_att.2
    have hxb : x b = x_max := by
      by_cases h : i_max = k
      · rw [show b = 0 by dsimp only [b]; rw [h, Nat.mod_self], ← hcyc, ← h]; exact hmax_att.2
      · rw [show b = i_max by dsimp only [b]; exact Nat.mod_eq_of_lt (by omega)]; exact hmax_att.2
    have hne_ab : a ≠ b := fun h => by rw [h, hxb] at hxa; omega
    set t := (b + k - a) % k
    have ht_lt : t < k := Nat.mod_lt _ (by omega)
    have ht_pos : 1 ≤ t := by
      by_contra h0; have ht0 : t = 0 := by omega
      dsimp only [t] at ht0
      by_cases hab : a ≤ b
      · rw [show b + k - a = (b - a) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at ht0
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at ht0; omega
    have hat_eq : (a + t) % k = b := by
      dsimp only [t]
      by_cases hab : a ≤ b
      · have h1 : (b + k - a) % k = b - a := by
          rw [show b + k - a = (b - a) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb_lt]
      · have h1 : (b + k - a) % k = b + k - a := Nat.mod_eq_of_lt (by omega)
        rw [h1, show a + (b + k - a) = b + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
    set xr : ℕ → ℕ := fun n => x ((a + n) % k)
    set vr : ℕ → ℕ := fun n => v ((a + n) % k)
    have hch_r : PosQSyrMinusChain q xr vr k := by
      refine ⟨fun i _ => hchain.1 ((a + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
      set r := (a + i) % k
      have hr_lt : r < k := Nat.mod_lt _ (by omega)
      obtain ⟨hv1, hstep⟩ := hchain.2 r hr_lt
      refine ⟨hv1, ?_⟩
      dsimp only [xr, vr]
      have hmod_step : (a + (i + 1)) % k = (r + 1) % k := by
        dsimp only [r]
        rw [show a + (i + 1) = (a + i) + 1 by omega, Nat.add_mod (a + i) 1 k, ← Nat.mod_mod (a + i) k, ← Nat.add_mod, Nat.mod_mod]
      by_cases hlast : r + 1 < k
      · rw [hmod_step, Nat.mod_eq_of_lt hlast]; exact hstep
      · have hreq : r + 1 = k := by omega
        have hstep' : 2 ^ v r * x k = q * x r - 1 := by rwa [hreq] at hstep
        rw [hmod_step, hreq, Nat.mod_self, ← hcyc]; exact hstep'
    have harc := q_syr_minus_upper_arc hq hch_r t (le_of_lt ht_lt) ht_pos
    have hxr0 : xr 0 = x_min := by dsimp only [xr]; rw [add_zero, Nat.mod_eq_of_lt ha_lt]; exact hxa
    have hxrt : xr t = x_max := by dsimp only [xr]; rw [hat_eq]; exact hxb
    rw [hxr0, hxrt] at harc
    have h2leq : 2 ^ (k - 1 - t) ≤ q ^ (k - 1 - t) := Nat.pow_le_pow_left (by omega) _
    have hexp2 : 2 ^ (k - 1) = 2 ^ t * 2 ^ (k - 1 - t) := by rw [← pow_add]; congr 1; omega
    have hexpq : q ^ (k - 1) = q ^ t * q ^ (k - 1 - t) := by rw [← pow_add]; congr 1; omega
    calc 2 ^ (k - 1) * x_max = 2 ^ (k - 1 - t) * (2 ^ t * x_max) := by rw [hexp2]; ring
      _ < 2 ^ (k - 1 - t) * (q ^ t * x_min) := Nat.mul_lt_mul_of_pos_left harc (Nat.pow_pos (by decide))
      _ ≤ q ^ (k - 1 - t) * (q ^ t * x_min) := Nat.mul_le_mul_right _ h2leq
      _ = q ^ (k - 1) * x_min := by rw [hexpq]; ring

end DynamicRatioSandwich

/-! ## §4. Mandatory Triple Falsification & Exact Sharpness Attainments -/

section TripleFalsificationAndSharpness

/-- **Falsification 1 (`3x - 1 {5, 7}` & `{17..91}` — MULTIPLE LITERAL EXACT EQUALITIES!)**:
1. `3x - 1 {5, 7}` (`k = 2, S = 3, o = 2`): `(2 - 1) * 1 + 2 = 3 == S`, `2 ^ 2 * 5 = 20 == 3 * 7 - 1`,
   razor-edge `2 ^ 1 * 7 = 14 < 15 = 3 ^ 1 * 5`, and `4 ^ 2 = 16 < 18 = 3 ^ 2 * 2 ^ 1`!
2. `3x - 1 {17..91}` (`k = 7, S = 11`): `2 ^ 4 * 17 = 272 == 3 * 91 - 1` (exact!) and `2 ^ 6 * 91 < 3 ^ 6 * 17`! -/
theorem falsification_three_x_minus_one_exact_ratio_and_ord_sharpness :
    syracuseMinusIter 2 5 = 5 ∧
    (2 - 1) * 1 + 2 = 3 ∧
    2 ^ 2 * 5 = 3 * 7 - 1 ∧
    2 ^ 1 * 7 < 3 ^ 1 * 5 ∧
    4 ^ 2 < 3 ^ 2 * 2 ^ 1 ∧
    syracuseMinusIter 7 17 = 17 ∧
    2 ^ 4 * 17 = 3 * 91 - 1 ∧
    2 ^ 6 * 91 < 3 ^ 6 * 17 := by
  decide

/-- **Falsification 2 (ALL 3 Genuine Positive `5x + 1` Cycles — EXACT EQUALITIES!)**:
1. `{1, 3}` (`k = 2, S = 5, ord_5(2) = 4`): `(4 - 1) * 1 + 2 = 5 == S`, razor-edge `8 ^ 1 ≤ 3 ^ 2`,
   AND literal exact equality `2 ^ 4 * 1 = 16 == 5 * 3 + 1`!
2. `{13, 33, 83}` (`k = 3, S = 7`): literal exact equality `2 ^ 5 * 13 = 416 == 5 * 83 + 1`!
3. `{17, 43, 27}` (`k = 3, S = 7`): `2 ^ 3 * 17 ≤ 5 * 43 + 1` and `3 * 2 ^ 2 * 43 < 5 ^ 2 * (3 * 17 + 1)`! -/
theorem falsification_five_x_plus_one_exact_ord_and_ratio_sharpness :
    syracuseFiveIter 2 1 = 1 ∧
    (4 - 1) * 1 + 2 = 5 ∧ 8 ^ 1 ≤ 3 ^ 2 ∧ 2 ^ 4 * 1 = 5 * 3 + 1 ∧
    syracuseFiveIter 3 13 = 13 ∧ 2 ^ 5 * 13 = 5 * 83 + 1 ∧
    syracuseFiveIter 3 17 = 17 ∧ 2 ^ 3 * 17 ≤ 5 * 43 + 1 ∧ 3 * 2 ^ 2 * 43 < 5 ^ 2 * (3 * 17 + 1) := by
  decide

/-- **Falsification 3 (`ℤ_{(2)}` Rational `3x + 1` `1`-Cycle `1 / 13` BREAKS `k_1 ≥ 1` & Mod-`3` Density Laws!)**:
On `1 / 13` (`RationalQCycle 3 1 13`, `k = 1`, `v_0 = 4`), there are `0` steps with `v = 1`
(breaking `6 ^ 1 < 5 ^ 1 * 2 ^ 0` since `6 > 5`) AND `1 / 13 ≡ 1 (mod 3)` gives `countModQ 3 1 = 1`
(breaking `3 ^ 1 * 2 ^ 1 < 5 ^ 1` since `6 > 5`), proving integrality (`x_r ≥ 3` in `ℕ`) is STRICTLY REQUIRED! -/
theorem falsification_z2_rational_one_thirteenth_breaks_density_laws :
    RationalQCycle 3 1 13 (fun _ => 1) (fun _ => 4) ∧
    6 ^ 1 > 5 ^ 1 * 2 ^ 0 ∧
    3 ^ 1 * 2 ^ 1 > 5 ^ 1 ∧
    (13 * 1) % 3 = 1 := by
  exact ⟨⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨by dsimp only; decide, rfl⟩⟩,
    by decide, by decide, by decide⟩

end TripleFalsificationAndSharpness

end UniversalOrdQResidueAndDynamicRatioTheory

end
