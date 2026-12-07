module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalNegativeRationalCycleRepulsionAndDualQXPlusMinusOneTwoAdicTheoryZeroPNT
public import Collatz.UniversalCycleNumeratorConjugacyExtremalSteinerRigidityAndTwoAdicQAdicDecodingZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Universal Maximal Block-Run First-Divergence `2`-Adic Valuation Law, Exit-Refined `3x ± 1` Sharpness, All-`v₀` Valuation-Jump Conservation, and Global `v₀`-Run Product Eigenfunction Conservation (`∀ q ≥ 3` Odd, `∀ c ≥ 1` Odd, `∀ L₀ ≥ 1`, `∀ v₀ ≥ 1`, `∀ k ≥ 1`, ZERO Baker/PNT/Sieves)

This module proves four exact pure-theory all-`k` structural laws across ALL odd multipliers
`q ≥ 3`, ALL odd affine shifts `c ≥ 1` (covering both integral `q x ± 1` cycles and every
`ℤ_{(2)}` rational cycle `r_j / c`), ALL block lengths `L₀ ≥ 1`, ALL target shifts `v₀ ≥ 1`, and
ALL cycle lengths `k ≥ 1`, with ZERO `Real.log`, ZERO Baker/PNT, and ZERO valley sieves:

1. **§1. Exact All-`L₀` Maximal Block-Run First-Divergence `2`-Adic Valuation Identity (`∀ L₀ ≥ 1`, BOTH `q x + c` & `q x - c`)**:
   - Let `w` be ANY positive `L₀`-step shift block (`S₀ := qShiftSum w L₀`, `N₀ := cycNum q w L₀`,
     `Δ := 2 ^ S₀ - q ^ L₀`). Along ANY `(t + 1)`-step `q x ± c` chain matching the periodic block
     `w` for `t` steps (`∀ i < t, u i = w (i % L₀)`) and FIRST diverging at step `t` (`u t ≠ w (t % L₀)`):
     * **`Δ * y 0 ≠ ± c * N₀`** AUTOMATICALLY, AND
     * **`twoVal |Δ * y 0 ∓ c * N₀| = S₀ * (t / L₀) + qShiftSum w (t % L₀) + min (w (t % L₀)) (u t)`**!
   - Specializing at `L₀ = 1` (`w ≡ v₀`, `N₀ = 1`, `S₀ = v₀`) gives the exact maximal constant-shift
     run law **`twoVal |(2 ^ v₀ - q) * y 0 ∓ c| = v₀ * r + min v₀ v_e`** AND the **exact inverse
     run-length & exit-shift decoder** (reading BOTH `r` AND `min v₀ v_e` straight from `twoVal`
     with ZERO orbit iteration!):
     **`r = (twoVal |(2 ^ v₀ - q) * y 0 ∓ c| - 1) / v₀`** AND
     **`min v₀ v_e = (twoVal |(2 ^ v₀ - q) * y 0 ∓ c| - 1) % v₀ + 1`**!

2. **§2. Sharp Exit-Refined `3x ± 1` `v₀ = 2` Run Dichotomy (`8×` SHARPER ON `v_e ≥ 3` EXITS!)**:
   - On EVERY nontrivial `3x + 1` cycle (`∀ i ≤ k, 1 < x i`) and EVERY maximal `r`-step run of
     `v₀ = 2` starting at `s < k` and exiting at `e := (s + r) % k` (`v e ≠ 2`):
     * **`twoVal (x s - 1) = 2 * r + min 2 (v e)`** and **`r = (twoVal (x s - 1) - 1) / 2`**,
     * If `v e = 1`: `twoVal (x s - 1) = 2 * r + 1` (odd) and **`4 ^ (k + r) < 2 * 9 ^ k`**,
     * If `3 ≤ v e`: `twoVal (x s - 1) = 2 * r + 2` (EVEN!) and **ZERO-CONSTANT `8×`-sharper
       `4 * 4 ^ (k + r) < 9 ^ k`, equivalently `2 * 2 ^ (k + r) < 3 ^ k`**!
   - On EVERY `3x - 1` cycle (`∀ k ≥ 1`):
     * If `v e = 1`: ZERO-CONSTANT **`2 ^ (k + r) < 3 ^ k`** (attaining `8 < 9` on `{5, 7}`!),
     * If `3 ≤ v e`: ZERO-CONSTANT **`2 * 2 ^ (k + r) < 3 ^ k`**!

3. **§3. Universal All-`q`, All-`c`, All-`v₀` Global Valuation-Jump Conservation (`∀ q, c` Odd, `∀ v₀ ≥ 1`, `∀ k ≥ 1`)**:
   - On EVERY `k`-step `q x ± c` cycle with `∃ i < k, v i ≠ v₀` (automatically forcing non-fixedness
     `(2 ^ v₀ - q) * x j ≠ ± c` at EVERY node `j < k`!):
     $$\sum_{\substack{j < k \\ v_j \neq v_0}} a_{(j+1) \bmod k} \;=\; v_0 \cdot \#\{j < k : v_j = v_0\} \;+\; \sum_{\substack{j < k \\ v_j \neq v_0}} \min(v_0,\, v_j)$$
     where `a_j := twoVal |(2 ^ v₀ - q) * x j ∓ c|` (subtraction-free pure `ℕ`, unifying `v₀ = 1, 2, 3, ...`
     across ALL odd `q ≥ 3`, ALL odd `c ≥ 1`, and BOTH `q x ± c`!).

4. **§4. Universal Global `v₀`-Run Product `(2, q)`-Adic Eigenfunction Conservation (`∀ q, c` Odd, `∀ v₀ ≥ 1`, `∀ k ≥ 1`)**:
   - Let `N_{v₀} := #{j < k : v j = v₀}`, `R_{v₀} := #{j < k : v_{j-1} ≠ v₀ ∧ v_j = v₀}` (number of
     maximal `v₀`-runs), `prodStart := ∏_{start} |(2 ^ v₀ - q) * x j ∓ c|`, and
     `prodExit := ∏_{exit} |(2 ^ v₀ - q) * x j ∓ c|`. Then:
     * `R_{v₀} = #{j < k : v_{j-1} = v₀ ∧ v_j ≠ v₀}`,
     * **Exact Global Product Eigenfunction Identity**: **`q ^ N_{v₀} * prodStart = 2 ^ (v₀ * N_{v₀}) * prodExit`**,
     * **Simultaneous Boosted Global `(2, q)`-Adic Divisibility & Product Drift**:
       **`2 ^ (v₀ * N_{v₀} + R_{v₀}) ∣ prodStart`**, **`2 ^ R_{v₀} * q ^ N_{v₀} ∣ prodExit`**, AND
       **`twoVal prodStart = v₀ * N_{v₀} + twoVal prodExit`**!

5. **§5. Mandatory Triple Falsification (`0` Non-Standard Assumptions, `decide`)**:
   - `3x - 1` `{5, 7}` & `{17..91}` (including `R = 2` multi-run global product law `3^5 * (16 * 40) = 2^5 * (54 * 90)`!),
   - ALL 3 genuine positive `5x + 1` cycles `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}` (including `L₀ = 2` first-divergence `twoVal(9 * 17 + 7) = 5 = 4 * 1 + 0 + min(1, 3)`!),
   - `ℤ_{(2)}` `3x + 269` `v = (2, 2, 3, 1, 1)` `{973, 797, 665, 283, 559}` (exact `twoVal(973 - 269) = 6 = 2 * 2 + 2` EVEN, STRICTLY BREAKING `2 * 2 ^ (k + r) < 3 ^ k` since `256 > 243`!) plus `L₀ = 2` first-divergence witness on `3x + 269` `v = (1, 3, 1, 3, 1)` (`twoVal 3072 = 10 = 4 * 2 + 1 + min(3, 1)`!).
-/

@[expose] public section

namespace UniversalMaximalRunFirstDivergenceAndProductConservation

open UniversalNineFourthsAndAllOddQEntropy
open UniversalNegativeRationalRepulsionAndDualQXTheory
open UniversalCycleNumeratorRigidityAndDecoding

/-! ## §0. Pure-`ℕ` Filtered Sums, Counts, Products, & Private Arithmetic Helpers -/

/-- Pure-`ℕ` filtered sum `∑_{j < n, P j} f j`. -/
def sumFilt (P : ℕ → Bool) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumFilt P f n + if P n then f n else 0

/-- Pure-`ℕ` filtered count `#{j < n : P j}`. -/
def countFilt (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countFilt P n + if P n then 1 else 0

/-- Pure-`ℕ` filtered product `∏_{j < n, P j} f j`. -/
def prodFilt (P : ℕ → Bool) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodFilt P f n * if P n then f n else 1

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

private theorem qShiftSum_congr_loc {v w : ℕ → ℕ} :
    ∀ n, (∀ i < n, v i = w i) → qShiftSum v n = qShiftSum w n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [qShiftSum]
    rw [qShiftSum_congr_loc n (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

private theorem cycNum_congr_loc {q : ℕ} {v w : ℕ → ℕ} :
    ∀ n, (∀ i < n, v i = w i) → cycNum q v n = cycNum q w n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [cycNum]
    rw [cycNum_congr_loc n (fun i hi => h i (by omega)), qShiftSum_congr_loc n (fun i hi => h i (by omega))]

private theorem qShiftSum_ge_len_loc {w : ℕ → ℕ} {L₀ : ℕ} (hw : ∀ i < L₀, 1 ≤ w i) :
    L₀ ≤ qShiftSum w L₀ := by
  have hgen : ∀ n ≤ L₀, n ≤ qShiftSum w n := by
    intro n; induction n with
    | zero => intro _; simp [qShiftSum]
    | succ n ih =>
      intro hn; have h1 := ih (by omega); have h2 := hw n (by omega)
      simp only [qShiftSum]; omega
  exact hgen L₀ le_rfl

private theorem qShiftSum_periodic_eq {w : ℕ → ℕ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀) :
    ∀ t, qShiftSum (fun i => w (i % L₀)) t = qShiftSum w L₀ * (t / L₀) + qShiftSum w (t % L₀) := by
  intro t
  induction t with
  | zero =>
    simp [qShiftSum, Nat.zero_div, Nat.zero_mod]
  | succ t ih =>
    simp only [qShiftSum]
    rw [ih]
    by_cases hwrap : t % L₀ + 1 < L₀
    · have hdiv : (t + 1) / L₀ = t / L₀ := by
        have h1 := Nat.div_add_mod t L₀
        have h2 : t + 1 = L₀ * (t / L₀) + (t % L₀ + 1) := by omega
        have h3 := Nat.div_add_mod (t + 1) L₀
        have h4 : (t + 1) % L₀ = t % L₀ + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L₀ by omega), Nat.mod_eq_of_lt hwrap]
        have hmul : L₀ * ((t + 1) / L₀) = L₀ * (t / L₀) := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      have hmod : (t + 1) % L₀ = t % L₀ + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L₀ by omega), Nat.mod_eq_of_lt hwrap]
      rw [hdiv, hmod, qShiftSum]; omega
    · have hmod_t : t % L₀ + 1 = L₀ := by have := Nat.mod_lt t (by omega : 0 < L₀); omega
      have hmod_succ : (t + 1) % L₀ = 0 := by
        have h1 : t + 1 = L₀ * (t / L₀ + 1) := by have := Nat.div_add_mod t L₀; rw [Nat.mul_add, mul_one]; omega
        rw [h1, Nat.mul_mod_right]
      have hdiv_succ : (t + 1) / L₀ = t / L₀ + 1 := by
        have h1 : t + 1 = L₀ * (t / L₀ + 1) := by have := Nat.div_add_mod t L₀; rw [Nat.mul_add, mul_one]; omega
        rw [h1, Nat.mul_div_right _ (by omega : 0 < L₀)]
      have hqL : qShiftSum w (t % L₀) + w (t % L₀) = qShiftSum w L₀ := by
        have : qShiftSum w (t % L₀ + 1) = qShiftSum w (t % L₀) + w (t % L₀) := rfl
        rw [← this, hmod_t]
      rw [hdiv_succ, hmod_succ, qShiftSum, Nat.mul_add, mul_one, add_zero]
      omega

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
  have heq : 2 ^ (e + twoVal n) * stripTwos n = 2 ^ e * n := by
    rw [pow_add, mul_assoc, hfac]
  exact (twoVal_unique hstrip heq).1

private theorem int_mod_two_eq_one_iff_natAbs (Z : ℤ) : Z % 2 = 1 ↔ Z.natAbs % 2 = 1 := by
  cases Z with
  | ofNat n => simp; omega
  | negSucc n =>
    simp only [Int.natAbs_negSucc]
    have h1 : (Int.negSucc n) = -((n + 1 : ℕ) : ℤ) := rfl
    rw [h1]; omega

private theorem int_sub_or_add_two_pow_odd_val {e₁ e₂ : ℕ} {A B : ℤ}
    (hAodd : A.natAbs % 2 = 1) (hBodd : B.natAbs % 2 = 1) (hne : e₁ ≠ e₂) :
    (((2 : ℤ) ^ e₁ * A - (2 : ℤ) ^ e₂ * B).natAbs ≠ 0 ∧
      twoVal ((2 : ℤ) ^ e₁ * A - (2 : ℤ) ^ e₂ * B).natAbs = min e₁ e₂) ∧
    (((2 : ℤ) ^ e₁ * A + (2 : ℤ) ^ e₂ * B).natAbs ≠ 0 ∧
      twoVal ((2 : ℤ) ^ e₁ * A + (2 : ℤ) ^ e₂ * B).natAbs = min e₁ e₂) := by
  have hAmod : A % 2 = 1 := (int_mod_two_eq_one_iff_natAbs A).mpr hAodd
  have hBmod : B % 2 = 1 := (int_mod_two_eq_one_iff_natAbs B).mpr hBodd
  have hcore : ∀ (s : ℤ), (s = -1 ∨ s = 1) →
      ((2 : ℤ) ^ e₁ * A + s * ((2 : ℤ) ^ e₂ * B)).natAbs ≠ 0 ∧
      twoVal ((2 : ℤ) ^ e₁ * A + s * ((2 : ℤ) ^ e₂ * B)).natAbs = min e₁ e₂ := by
    intro s hs
    by_cases hlt : e₁ < e₂
    · have hmin : min e₁ e₂ = e₁ := Nat.min_eq_left (le_of_lt hlt)
      have hd1 : 1 ≤ e₂ - e₁ := by omega
      have hfac : (2 : ℤ) ^ e₁ * A + s * ((2 : ℤ) ^ e₂ * B) =
          (2 : ℤ) ^ e₁ * (A + s * ((2 : ℤ) ^ (e₂ - e₁) * B)) := by
        have hp : (2 : ℤ) ^ e₂ = (2 : ℤ) ^ e₁ * (2 : ℤ) ^ (e₂ - e₁) := by
          rw [← pow_add]; congr 1; omega
        rw [hp]; ring
      have h2ev : ((2 : ℤ) ^ (e₂ - e₁)) % 2 = 0 := by
        have hnat := two_pow_even_of_pos hd1; exact_mod_cast hnat
      have hodd_inner : (A + s * ((2 : ℤ) ^ (e₂ - e₁) * B)).natAbs % 2 = 1 := by
        rw [← int_mod_two_eq_one_iff_natAbs]
        have hterm : (s * ((2 : ℤ) ^ (e₂ - e₁) * B)) % 2 = 0 := by
          rw [Int.mul_emod, Int.mul_emod ((2 : ℤ) ^ (e₂ - e₁)) B, h2ev]; simp
        omega
      have habs : ((2 : ℤ) ^ e₁ * A + s * ((2 : ℤ) ^ e₂ * B)).natAbs =
          2 ^ e₁ * (A + s * ((2 : ℤ) ^ (e₂ - e₁) * B)).natAbs := by
        rw [hfac, Int.natAbs_mul, Int.natAbs_pow]; norm_num
      have hne0 : ((2 : ℤ) ^ e₁ * A + s * ((2 : ℤ) ^ e₂ * B)).natAbs ≠ 0 := by
        rw [habs]
        have h1 : 0 < 2 ^ e₁ := Nat.pow_pos (by decide)
        have h2 : 0 < (A + s * ((2 : ℤ) ^ (e₂ - e₁) * B)).natAbs := by omega
        exact Nat.ne_of_gt (Nat.mul_pos h1 h2)
      exact ⟨hne0, by rw [hmin, (twoVal_unique hodd_inner habs.symm).1]⟩
    · have hgt : e₂ < e₁ := by omega
      have hmin : min e₁ e₂ = e₂ := Nat.min_eq_right (le_of_lt hgt)
      have hd1 : 1 ≤ e₁ - e₂ := by omega
      have hfac : (2 : ℤ) ^ e₁ * A + s * ((2 : ℤ) ^ e₂ * B) =
          (2 : ℤ) ^ e₂ * ((2 : ℤ) ^ (e₁ - e₂) * A + s * B) := by
        have hp : (2 : ℤ) ^ e₁ = (2 : ℤ) ^ e₂ * (2 : ℤ) ^ (e₁ - e₂) := by
          rw [← pow_add]; congr 1; omega
        rw [hp]; ring
      have h2ev : ((2 : ℤ) ^ (e₁ - e₂)) % 2 = 0 := by
        have hnat := two_pow_even_of_pos hd1; exact_mod_cast hnat
      have hodd_inner : ((2 : ℤ) ^ (e₁ - e₂) * A + s * B).natAbs % 2 = 1 := by
        rw [← int_mod_two_eq_one_iff_natAbs]
        have hterm : ((2 : ℤ) ^ (e₁ - e₂) * A) % 2 = 0 := by rw [Int.mul_emod, h2ev]; simp
        rcases hs with rfl | rfl <;> omega
      have habs : ((2 : ℤ) ^ e₁ * A + s * ((2 : ℤ) ^ e₂ * B)).natAbs =
          2 ^ e₂ * ((2 : ℤ) ^ (e₁ - e₂) * A + s * B).natAbs := by
        rw [hfac, Int.natAbs_mul, Int.natAbs_pow]; norm_num
      have hne0 : ((2 : ℤ) ^ e₁ * A + s * ((2 : ℤ) ^ e₂ * B)).natAbs ≠ 0 := by
        rw [habs]
        have h1 : 0 < 2 ^ e₂ := Nat.pow_pos (by decide)
        have h2 : 0 < ((2 : ℤ) ^ (e₁ - e₂) * A + s * B).natAbs := by omega
        exact Nat.ne_of_gt (Nat.mul_pos h1 h2)
      exact ⟨hne0, by rw [hmin, (twoVal_unique hodd_inner habs.symm).1]⟩
  have hm := hcore (-1) (Or.inl rfl)
  have hp := hcore 1 (Or.inr rfl)
  have hsub_eq : (2 : ℤ) ^ e₁ * A + (-1) * ((2 : ℤ) ^ e₂ * B) = (2 : ℤ) ^ e₁ * A - (2 : ℤ) ^ e₂ * B := by ring
  have hadd_eq : (2 : ℤ) ^ e₁ * A + 1 * ((2 : ℤ) ^ e₂ * B) = (2 : ℤ) ^ e₁ * A + (2 : ℤ) ^ e₂ * B := by ring
  rw [hsub_eq] at hm; rw [hadd_eq] at hp
  exact ⟨hm, hp⟩

private theorem unwrap_cyclic_plus_chain_loc {q c k s M : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) :
    CyclePlusChain q c (fun i => x ((s + i) % k)) (fun i => v ((s + i) % k)) M := by
  refine ⟨fun i _ => hch.1 ((s + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
  have hidx : (s + i) % k < k := Nat.mod_lt _ (by omega)
  have hst := hch.2 ((s + i) % k) hidx
  refine ⟨hst.1, ?_⟩
  have hmod_step : (s + (i + 1)) % k = ((s + i) % k + 1) % k := by
    rw [show s + (i + 1) = (s + i) + 1 by omega, Nat.add_mod (s + i) 1 k,
      ← Nat.mod_mod (s + i) k, ← Nat.add_mod, Nat.mod_mod]
  dsimp only; rw [hmod_step]
  by_cases hlt : (s + i) % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]; exact hst.2
  · have heq : (s + i) % k + 1 = k := by omega
    have hx0 : x 0 = x ((s + i) % k + 1) := hcyc.symm.trans (congrArg x heq.symm)
    rw [heq, Nat.mod_self, hx0]; exact hst.2

private theorem unwrap_cyclic_minus_chain_loc {q c k s M : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hch : CycleMinusChain q c x v k) (hcyc : x k = x 0) :
    CycleMinusChain q c (fun i => x ((s + i) % k)) (fun i => v ((s + i) % k)) M := by
  refine ⟨fun i _ => hch.1 ((s + i) % k) (le_of_lt (Nat.mod_lt _ (by omega))), fun i _ => ?_⟩
  have hidx : (s + i) % k < k := Nat.mod_lt _ (by omega)
  have hst := hch.2 ((s + i) % k) hidx
  refine ⟨hst.1, hst.2.1, ?_⟩
  have hmod_step : (s + (i + 1)) % k = ((s + i) % k + 1) % k := by
    rw [show s + (i + 1) = (s + i) + 1 by omega, Nat.add_mod (s + i) 1 k,
      ← Nat.mod_mod (s + i) k, ← Nat.add_mod, Nat.mod_mod]
  dsimp only; rw [hmod_step]
  by_cases hlt : (s + i) % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]; exact hst.2.2
  · have heq : (s + i) % k + 1 = k := by omega
    have hx0 : x 0 = x ((s + i) % k + 1) := hcyc.symm.trans (congrArg x heq.symm)
    rw [heq, Nat.mod_self, hx0]; exact hst.2.2

private theorem nat_lt_of_pow_lt_pow_loc {a b n : ℕ} (h : a ^ n < b ^ n) : a < b := by
  by_contra hnot
  have hle : b ≤ a := Nat.le_of_not_lt hnot
  have := Nat.pow_le_pow_left hle n
  omega

/-! ## §1. Exact All-`L₀` Maximal Block-Run First-Divergence `2`-Adic Valuation Identity -/

section FirstDivergenceValuationIdentity

/-- **EXACT `1`-STEP BLOCK-CONJUGACY SHIFT-COMPARISON LEMMA (BOTH `q x + c` & `q x - c`)**:
For EVERY odd `q ≥ 3`, odd `c ≥ 1`, `L₀ ≥ 1`, positive `L₀`-step block `w` (`S₀ := qShiftSum w L₀`,
`Δ := 2 ^ S₀ - q ^ L₀`, `r_i := cycNum q (rotSeq w L₀ (i % L₀)) L₀`), and ANY single step
`2 ^ u * y' = q * y ± c` (`y, y'` odd):
1. `q * (Δ * y ∓ c * r_i) = 2 ^ u * (Δ * y') ∓ 2 ^ w (i % L₀) * (c * r_{i+1})`,
2. If `u = w (i % L₀)` and `Δ * y ≠ ± c * r_i`:
   `twoVal |Δ * y ∓ c * r_i| = w (i % L₀) + twoVal |Δ * y' ∓ c * r_{i+1}|`,
3. If `u ≠ w (i % L₀)`:
   **`Δ * y ≠ ± c * r_i` AUTOMATICALLY** AND **`twoVal |Δ * y ∓ c * r_i| = min (w (i % L₀)) u`**! -/
private theorem one_step_block_shift_comparison {q c L₀ i u y y' : ℕ} {w : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hL₀ : 1 ≤ L₀)
    (hw : ∀ j < L₀, 1 ≤ w j) (hy'_odd : y' % 2 = 1) :
    let S₀ := qShiftSum w L₀
    let Δ : ℤ := (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀
    let r : ℕ → ℕ := fun j => cycNum q (rotSeq w L₀ (j % L₀)) L₀
    (2 ^ u * y' = q * y + c →
      (q : ℤ) * (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)) =
        (2 : ℤ) ^ u * (Δ * (y' : ℤ)) - (2 : ℤ) ^ w (i % L₀) * ((c * r (i + 1) : ℕ) : ℤ) ∧
      (u = w (i % L₀) →
        ((Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs ≠ 0 ↔
          (Δ * (y' : ℤ) - ((c * r (i + 1) : ℕ) : ℤ)).natAbs ≠ 0)) ∧
      (u = w (i % L₀) → (Δ * (y' : ℤ) - ((c * r (i + 1) : ℕ) : ℤ)).natAbs ≠ 0 →
        twoVal (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs =
          w (i % L₀) + twoVal (Δ * (y' : ℤ) - ((c * r (i + 1) : ℕ) : ℤ)).natAbs) ∧
      (u ≠ w (i % L₀) →
        (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs ≠ 0 ∧
        twoVal (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs = min (w (i % L₀)) u)) ∧
    (c < q * y → 2 ^ u * y' = q * y - c →
      (q : ℤ) * (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)) =
        (2 : ℤ) ^ u * (Δ * (y' : ℤ)) + (2 : ℤ) ^ w (i % L₀) * ((c * r (i + 1) : ℕ) : ℤ) ∧
      (u = w (i % L₀) →
        ((Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs ≠ 0 ↔
          (Δ * (y' : ℤ) + ((c * r (i + 1) : ℕ) : ℤ)).natAbs ≠ 0)) ∧
      (u = w (i % L₀) → (Δ * (y' : ℤ) + ((c * r (i + 1) : ℕ) : ℤ)).natAbs ≠ 0 →
        twoVal (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs =
          w (i % L₀) + twoVal (Δ * (y' : ℤ) + ((c * r (i + 1) : ℕ) : ℤ)).natAbs) ∧
      (u ≠ w (i % L₀) →
        (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs ≠ 0 ∧
        twoVal (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs = min (w (i % L₀)) u)) := by
  intro S₀ Δ r
  have hS₀_pos : 1 ≤ S₀ := le_trans hL₀ (qShiftSum_ge_len_loc hw)
  have hi_lt : i % L₀ < L₀ := Nat.mod_lt i (by omega)
  have hmod_succ : (i + 1) % L₀ = (i % L₀ + 1) % L₀ := by
    rw [Nat.add_mod i 1 L₀, ← Nat.mod_mod i L₀, ← Nat.add_mod, Nat.mod_mod]
  have hconj_nat : 2 ^ w (i % L₀) * r (i + 1) + q ^ L₀ = q * r i + 2 ^ S₀ := by
    have h := exact_cycNum_one_step_conjugacy (q := q) (k := L₀) (j := i % L₀) (v := w) hL₀ hi_lt
    dsimp only [r]; rw [hmod_succ]; exact h
  have hconj_z : (2 : ℤ) ^ w (i % L₀) * (r (i + 1) : ℤ) = (q : ℤ) * (r i : ℤ) + Δ := by
    have hz : (2 : ℤ) ^ w (i % L₀) * (r (i + 1) : ℤ) + (q : ℤ) ^ L₀ =
        (q : ℤ) * (r i : ℤ) + (2 : ℤ) ^ S₀ := by exact_mod_cast hconj_nat
    dsimp only [Δ]; linarith
  have hΔ_odd : Δ.natAbs % 2 = 1 := by
    have h2ev : ((2 : ℤ) ^ S₀) % 2 = 0 := by exact_mod_cast two_pow_even_of_pos hS₀_pos
    have hqod : ((q : ℤ) ^ L₀) % 2 = 1 := by exact_mod_cast odd_pow_of_odd hqodd L₀
    have hmod : Δ % 2 = 1 := by dsimp only [Δ]; rw [Int.sub_emod, h2ev, hqod]; decide
    exact (int_mod_two_eq_one_iff_natAbs Δ).mp hmod
  have hr1_odd : r (i + 1) % 2 = 1 := by
    have hrot_pos : ∀ j < L₀, 1 ≤ rotSeq w L₀ ((i + 1) % L₀) j := fun j _ =>
      hw (((i + 1) % L₀ + j) % L₀) (Nat.mod_lt _ (by omega))
    exact (cycNum_odd_and_coprime_q hqodd hL₀ hrot_pos).2.1
  have hAodd : (Δ * (y' : ℤ)).natAbs % 2 = 1 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_mod, hΔ_odd, hy'_odd]
  have hBodd : (((c * r (i + 1) : ℕ) : ℤ)).natAbs % 2 = 1 := by
    rw [Int.natAbs_natCast, Nat.mul_mod, hcodd, hr1_odd]
  refine ⟨fun hstep => ?_, fun hlt hstep => ?_⟩
  · have hstep_z : (2 : ℤ) ^ u * (y' : ℤ) = (q : ℤ) * (y : ℤ) + (c : ℤ) := by exact_mod_cast hstep
    have hid : (q : ℤ) * (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)) =
        (2 : ℤ) ^ u * (Δ * (y' : ℤ)) - (2 : ℤ) ^ w (i % L₀) * ((c * r (i + 1) : ℕ) : ℤ) := by
      push_cast
      calc (q : ℤ) * (Δ * (y : ℤ) - (c : ℤ) * (r i : ℤ))
          = Δ * ((q : ℤ) * (y : ℤ) + (c : ℤ)) - (c : ℤ) * ((q : ℤ) * (r i : ℤ) + Δ) := by ring
        _ = Δ * ((2 : ℤ) ^ u * (y' : ℤ)) - (c : ℤ) * ((2 : ℤ) ^ w (i % L₀) * (r (i + 1) : ℤ)) := by
              rw [← hstep_z, ← hconj_z]
        _ = (2 : ℤ) ^ u * (Δ * (y' : ℤ)) - (2 : ℤ) ^ w (i % L₀) * ((c : ℤ) * (r (i + 1) : ℤ)) := by ring
    refine ⟨hid, ?_, ?_, ?_⟩
    · intro hu
      have hid' : (q : ℤ) * (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)) =
          (2 : ℤ) ^ w (i % L₀) * (Δ * (y' : ℤ) - ((c * r (i + 1) : ℕ) : ℤ)) := by
        rw [hid, hu]; ring
      have habs : q * (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs =
          2 ^ w (i % L₀) * (Δ * (y' : ℤ) - ((c * r (i + 1) : ℕ) : ℤ)).natAbs := by
        have := congrArg Int.natAbs hid'
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at this; simpa using this
      have h2pos : 0 < 2 ^ w (i % L₀) := Nat.pow_pos (by decide)
      constructor <;> intro hne h0
      · rw [h0, mul_zero] at habs
        rcases Nat.mul_eq_zero.mp habs with hq0 | ha0
        · omega
        · exact hne ha0
      · rw [h0, mul_zero] at habs
        rcases Nat.mul_eq_zero.mp habs.symm with h20 | hb0
        · omega
        · exact hne hb0
    · intro hu hne'
      have hid' : (q : ℤ) * (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)) =
          (2 : ℤ) ^ w (i % L₀) * (Δ * (y' : ℤ) - ((c * r (i + 1) : ℕ) : ℤ)) := by
        rw [hid, hu]; ring
      have habs : q * (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs =
          2 ^ w (i % L₀) * (Δ * (y' : ℤ) - ((c * r (i + 1) : ℕ) : ℤ)).natAbs := by
        have := congrArg Int.natAbs hid'
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at this; simpa using this
      have hpos' : 0 < (Δ * (y' : ℤ) - ((c * r (i + 1) : ℕ) : ℤ)).natAbs := Nat.pos_of_ne_zero hne'
      have hpos : 0 < (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs := by
        have h1 : 0 < 2 ^ w (i % L₀) * (Δ * (y' : ℤ) - ((c * r (i + 1) : ℕ) : ℤ)).natAbs :=
          Nat.mul_pos (Nat.pow_pos (by decide)) hpos'
        rw [← habs] at h1; exact Nat.pos_of_mul_pos_left h1
      have hl := twoVal_mul_odd_left hqodd hpos
      have hr := twoVal_mul_two_pow_left (e := w (i % L₀)) hpos'
      rw [← hl, habs, hr]
    · intro hne
      obtain ⟨hneq, htv⟩ := (int_sub_or_add_two_pow_odd_val hAodd hBodd hne).1
      have habs : q * (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs =
          ((2 : ℤ) ^ u * (Δ * (y' : ℤ)) - (2 : ℤ) ^ w (i % L₀) * ((c * r (i + 1) : ℕ) : ℤ)).natAbs := by
        have := congrArg Int.natAbs hid
        rw [Int.natAbs_mul] at this; simpa using this
      have hpos : 0 < (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs := by
        have h1 : 0 < q * (Δ * (y : ℤ) - ((c * r i : ℕ) : ℤ)).natAbs := by
          rw [habs]; exact Nat.pos_of_ne_zero hneq
        exact Nat.pos_of_mul_pos_left h1
      have hl := twoVal_mul_odd_left hqodd hpos
      rw [← hl, habs, htv, Nat.min_comm]
      exact ⟨Nat.ne_of_gt hpos, rfl⟩
  · have hstep_z : (2 : ℤ) ^ u * (y' : ℤ) = (q : ℤ) * (y : ℤ) - (c : ℤ) := by
      have hz : ((2 ^ u * y' : ℕ) : ℤ) = ((q * y - c : ℕ) : ℤ) := by exact_mod_cast hstep
      rw [Nat.cast_sub (le_of_lt hlt)] at hz; push_cast at hz; exact hz
    have hid : (q : ℤ) * (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)) =
        (2 : ℤ) ^ u * (Δ * (y' : ℤ)) + (2 : ℤ) ^ w (i % L₀) * ((c * r (i + 1) : ℕ) : ℤ) := by
      push_cast
      calc (q : ℤ) * (Δ * (y : ℤ) + (c : ℤ) * (r i : ℤ))
          = Δ * ((q : ℤ) * (y : ℤ) - (c : ℤ)) + (c : ℤ) * ((q : ℤ) * (r i : ℤ) + Δ) := by ring
        _ = Δ * ((2 : ℤ) ^ u * (y' : ℤ)) + (c : ℤ) * ((2 : ℤ) ^ w (i % L₀) * (r (i + 1) : ℤ)) := by
              rw [← hstep_z, ← hconj_z]
        _ = (2 : ℤ) ^ u * (Δ * (y' : ℤ)) + (2 : ℤ) ^ w (i % L₀) * ((c : ℤ) * (r (i + 1) : ℤ)) := by ring
    refine ⟨hid, ?_, ?_, ?_⟩
    · intro hu
      have hid' : (q : ℤ) * (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)) =
          (2 : ℤ) ^ w (i % L₀) * (Δ * (y' : ℤ) + ((c * r (i + 1) : ℕ) : ℤ)) := by
        rw [hid, hu]; ring
      have habs : q * (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs =
          2 ^ w (i % L₀) * (Δ * (y' : ℤ) + ((c * r (i + 1) : ℕ) : ℤ)).natAbs := by
        have := congrArg Int.natAbs hid'
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at this; simpa using this
      have h2pos : 0 < 2 ^ w (i % L₀) := Nat.pow_pos (by decide)
      constructor <;> intro hne h0
      · rw [h0, mul_zero] at habs
        rcases Nat.mul_eq_zero.mp habs with hq0 | ha0
        · omega
        · exact hne ha0
      · rw [h0, mul_zero] at habs
        rcases Nat.mul_eq_zero.mp habs.symm with h20 | hb0
        · omega
        · exact hne hb0
    · intro hu hne'
      have hid' : (q : ℤ) * (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)) =
          (2 : ℤ) ^ w (i % L₀) * (Δ * (y' : ℤ) + ((c * r (i + 1) : ℕ) : ℤ)) := by
        rw [hid, hu]; ring
      have habs : q * (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs =
          2 ^ w (i % L₀) * (Δ * (y' : ℤ) + ((c * r (i + 1) : ℕ) : ℤ)).natAbs := by
        have := congrArg Int.natAbs hid'
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at this; simpa using this
      have hpos' : 0 < (Δ * (y' : ℤ) + ((c * r (i + 1) : ℕ) : ℤ)).natAbs := Nat.pos_of_ne_zero hne'
      have hpos : 0 < (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs := by
        have h1 : 0 < 2 ^ w (i % L₀) * (Δ * (y' : ℤ) + ((c * r (i + 1) : ℕ) : ℤ)).natAbs :=
          Nat.mul_pos (Nat.pow_pos (by decide)) hpos'
        rw [← habs] at h1; exact Nat.pos_of_mul_pos_left h1
      have hl := twoVal_mul_odd_left hqodd hpos
      have hr := twoVal_mul_two_pow_left (e := w (i % L₀)) hpos'
      rw [← hl, habs, hr]
    · intro hne
      obtain ⟨hneq, htv⟩ := (int_sub_or_add_two_pow_odd_val hAodd hBodd hne).2
      have habs : q * (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs =
          ((2 : ℤ) ^ u * (Δ * (y' : ℤ)) + (2 : ℤ) ^ w (i % L₀) * ((c * r (i + 1) : ℕ) : ℤ)).natAbs := by
        have := congrArg Int.natAbs hid
        rw [Int.natAbs_mul] at this; simpa using this
      have hpos : 0 < (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs := by
        have h1 : 0 < q * (Δ * (y : ℤ) + ((c * r i : ℕ) : ℤ)).natAbs := by
          rw [habs]; exact Nat.pos_of_ne_zero hneq
        exact Nat.pos_of_mul_pos_left h1
      have hl := twoVal_mul_odd_left hqodd hpos
      rw [← hl, habs, htv, Nat.min_comm]
      exact ⟨Nat.ne_of_gt hpos, rfl⟩

/-- **EXACT ALL-`L₀` MAXIMAL BLOCK-RUN FIRST-DIVERGENCE `2`-ADIC VALUATION THEOREM (BOTH `q x + c` & `q x - c`)**:
For EVERY odd `q ≥ 3`, odd `c ≥ 1`, `L₀ ≥ 1`, positive `L₀`-step shift block `w` (`S₀ := qShiftSum w L₀`,
`N₀ := cycNum q w L₀`, `Δ := 2 ^ S₀ - q ^ L₀`), and ANY `(t + 1)`-step `q x ± c` chain matching
the periodic block `w` for `t` steps (`∀ i < t, u i = w (i % L₀)`) and FIRST diverging at step `t`
(`u t ≠ w (t % L₀)`):
- **`(Δ * y 0 ∓ c * N₀).natAbs ≠ 0`** AUTOMATICALLY, AND
- **`twoVal |Δ * y 0 ∓ c * N₀| = S₀ * (t / L₀) + qShiftSum w (t % L₀) + min (w (t % L₀)) (u t)`**! -/
theorem universal_all_L0_block_first_divergence_two_adic_valuation :
    (∀ {q c L₀ t : ℕ} {y u w : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ L₀ → (∀ j < L₀, 1 ≤ w j) →
      CyclePlusChain q c y u (t + 1) →
      (∀ i < t, u i = w (i % L₀)) → u t ≠ w (t % L₀) →
      let S₀ := qShiftSum w L₀
      let N₀ := cycNum q w L₀
      let Δ : ℤ := (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀
      (Δ * (y 0 : ℤ) - ((c * N₀ : ℕ) : ℤ)).natAbs ≠ 0 ∧
      twoVal (Δ * (y 0 : ℤ) - ((c * N₀ : ℕ) : ℤ)).natAbs =
        S₀ * (t / L₀) + qShiftSum w (t % L₀) + min (w (t % L₀)) (u t)) ∧
    (∀ {q c L₀ t : ℕ} {y u w : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ L₀ → (∀ j < L₀, 1 ≤ w j) →
      CycleMinusChain q c y u (t + 1) →
      (∀ i < t, u i = w (i % L₀)) → u t ≠ w (t % L₀) →
      let S₀ := qShiftSum w L₀
      let N₀ := cycNum q w L₀
      let Δ : ℤ := (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀
      (Δ * (y 0 : ℤ) + ((c * N₀ : ℕ) : ℤ)).natAbs ≠ 0 ∧
      twoVal (Δ * (y 0 : ℤ) + ((c * N₀ : ℕ) : ℤ)).natAbs =
        S₀ * (t / L₀) + qShiftSum w (t % L₀) + min (w (t % L₀)) (u t)) := by
  refine ⟨?_, ?_⟩
  · intro q c L₀ t y u w hq hqodd hcodd hL₀ hw hch hmatch hdiv
    set S₀ := qShiftSum w L₀
    set N₀ := cycNum q w L₀
    set Δ : ℤ := (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀
    let r : ℕ → ℕ := fun j => cycNum q (rotSeq w L₀ (j % L₀)) L₀
    have hr0 : r 0 = N₀ := by
      dsimp only [r, N₀]; apply cycNum_congr_loc L₀
      intro i hi; simp only [rotSeq, Nat.zero_mod, zero_add, Nat.mod_eq_of_lt hi]
    have hback : ∀ d ≤ t,
        (Δ * (y (t - d) : ℤ) - ((c * r (t - d) : ℕ) : ℤ)).natAbs ≠ 0 ∧
        twoVal (Δ * (y (t - d) : ℤ) - ((c * r (t - d) : ℕ) : ℤ)).natAbs =
          qShiftSum (fun i => w ((t - d + i) % L₀)) d + min (w (t % L₀)) (u t) := by
      intro d; induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero]; simp only [qShiftSum, zero_add]
        have hstep := (hch.2 t (Nat.lt_succ_self t)).2
        have hy'_odd := (hch.1 (t + 1) le_rfl).2
        exact ((one_step_block_shift_comparison (i := t) hq hqodd hcodd hL₀ hw hy'_odd).1 hstep).2.2.2 hdiv
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        set idx := t - (d + 1)
        have hidx_succ : idx + 1 = t - d := by dsimp only [idx]; omega
        have hidx_lt : idx < t := by dsimp only [idx]; omega
        have hstep := (hch.2 idx (by omega)).2
        have hy'_odd := (hch.1 (idx + 1) (by omega)).2
        have hcomp := (one_step_block_shift_comparison (i := idx) hq hqodd hcodd hL₀ hw hy'_odd).1 hstep
        have hu_eq : u idx = w (idx % L₀) := hmatch idx hidx_lt
        rw [hidx_succ] at hcomp
        have hne_idx : (Δ * (y idx : ℤ) - ((c * r idx : ℕ) : ℤ)).natAbs ≠ 0 :=
          (hcomp.2.1 hu_eq).mpr hprev.1
        have htv_idx : twoVal (Δ * (y idx : ℤ) - ((c * r idx : ℕ) : ℤ)).natAbs =
            w (idx % L₀) + twoVal (Δ * (y (t - d) : ℤ) - ((c * r (t - d) : ℕ) : ℤ)).natAbs :=
          hcomp.2.2.1 hu_eq hprev.1
        have hsum_shift : ∀ (f : ℕ → ℕ) n, qShiftSum f (n + 1) = f 0 + qShiftSum (fun j => f (j + 1)) n := by
          intro f n; induction n with
          | zero => simp [qShiftSum]
          | succ n ihn => rw [qShiftSum, ihn, qShiftSum]; omega
        have hqeq : qShiftSum (fun i => w ((idx + i) % L₀)) (d + 1) =
            w (idx % L₀) + qShiftSum (fun i => w ((t - d + i) % L₀)) d := by
          rw [hsum_shift]
          simp only [Nat.add_zero]
          congr 1
          apply qShiftSum_congr_loc d
          intro j _; congr 2; omega
        exact ⟨hne_idx, by rw [htv_idx, hprev.2, hqeq]; omega⟩
    have h0 := hback t le_rfl
    rw [Nat.sub_self, hr0] at h0
    have hqper : qShiftSum (fun i => w ((0 + i) % L₀)) t = S₀ * (t / L₀) + qShiftSum w (t % L₀) := by
      have hc : qShiftSum (fun i => w ((0 + i) % L₀)) t = qShiftSum (fun i => w (i % L₀)) t :=
        qShiftSum_congr_loc t (fun i _ => by simp)
      rw [hc]; exact qShiftSum_periodic_eq hL₀ t
    rw [hqper] at h0; exact h0
  · intro q c L₀ t y u w hq hqodd hcodd hL₀ hw hch hmatch hdiv
    set S₀ := qShiftSum w L₀
    set N₀ := cycNum q w L₀
    set Δ : ℤ := (2 : ℤ) ^ S₀ - (q : ℤ) ^ L₀
    let r : ℕ → ℕ := fun j => cycNum q (rotSeq w L₀ (j % L₀)) L₀
    have hr0 : r 0 = N₀ := by
      dsimp only [r, N₀]; apply cycNum_congr_loc L₀
      intro i hi; simp only [rotSeq, Nat.zero_mod, zero_add, Nat.mod_eq_of_lt hi]
    have hback : ∀ d ≤ t,
        (Δ * (y (t - d) : ℤ) + ((c * r (t - d) : ℕ) : ℤ)).natAbs ≠ 0 ∧
        twoVal (Δ * (y (t - d) : ℤ) + ((c * r (t - d) : ℕ) : ℤ)).natAbs =
          qShiftSum (fun i => w ((t - d + i) % L₀)) d + min (w (t % L₀)) (u t) := by
      intro d; induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero]; simp only [qShiftSum, zero_add]
        have hlt := (hch.2 t (Nat.lt_succ_self t)).2.1
        have hstep := (hch.2 t (Nat.lt_succ_self t)).2.2
        have hy'_odd := (hch.1 (t + 1) le_rfl).2
        exact ((one_step_block_shift_comparison (i := t) hq hqodd hcodd hL₀ hw hy'_odd).2 hlt hstep).2.2.2 hdiv
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        set idx := t - (d + 1)
        have hidx_succ : idx + 1 = t - d := by dsimp only [idx]; omega
        have hidx_lt : idx < t := by dsimp only [idx]; omega
        have hlt := (hch.2 idx (by omega)).2.1
        have hstep := (hch.2 idx (by omega)).2.2
        have hy'_odd := (hch.1 (idx + 1) (by omega)).2
        have hcomp := (one_step_block_shift_comparison (i := idx) hq hqodd hcodd hL₀ hw hy'_odd).2 hlt hstep
        have hu_eq : u idx = w (idx % L₀) := hmatch idx hidx_lt
        rw [hidx_succ] at hcomp
        have hne_idx : (Δ * (y idx : ℤ) + ((c * r idx : ℕ) : ℤ)).natAbs ≠ 0 :=
          (hcomp.2.1 hu_eq).mpr hprev.1
        have htv_idx : twoVal (Δ * (y idx : ℤ) + ((c * r idx : ℕ) : ℤ)).natAbs =
            w (idx % L₀) + twoVal (Δ * (y (t - d) : ℤ) + ((c * r (t - d) : ℕ) : ℤ)).natAbs :=
          hcomp.2.2.1 hu_eq hprev.1
        have hsum_shift : ∀ (f : ℕ → ℕ) n, qShiftSum f (n + 1) = f 0 + qShiftSum (fun j => f (j + 1)) n := by
          intro f n; induction n with
          | zero => simp [qShiftSum]
          | succ n ihn => rw [qShiftSum, ihn, qShiftSum]; omega
        have hqeq : qShiftSum (fun i => w ((idx + i) % L₀)) (d + 1) =
            w (idx % L₀) + qShiftSum (fun i => w ((t - d + i) % L₀)) d := by
          rw [hsum_shift]
          simp only [Nat.add_zero]
          congr 1
          apply qShiftSum_congr_loc d
          intro j _; congr 2; omega
        exact ⟨hne_idx, by rw [htv_idx, hprev.2, hqeq]; omega⟩
    have h0 := hback t le_rfl
    rw [Nat.sub_self, hr0] at h0
    have hqper : qShiftSum (fun i => w ((0 + i) % L₀)) t = S₀ * (t / L₀) + qShiftSum w (t % L₀) := by
      have hc : qShiftSum (fun i => w ((0 + i) % L₀)) t = qShiftSum (fun i => w (i % L₀)) t :=
        qShiftSum_congr_loc t (fun i _ => by simp)
      rw [hc]; exact qShiftSum_periodic_eq hL₀ t
    rw [hqper] at h0; exact h0

/-- **EXACT `L₀ = 1` MAXIMAL CONSTANT-SHIFT RUN VALUATION & INVERSE RUN-LENGTH / EXIT-SHIFT DECODER (BOTH `q x + c` & `q x - c`)**:
For EVERY odd `q ≥ 3`, odd `c ≥ 1`, `1 ≤ v₀`, `k`-step `q x ± c` cycle (`x k = x 0`), starting index
`s < k`, and MAXIMAL `r`-step run of `v₀` (`∀ t < r, v ((s + t) % k) = v₀` AND `v ((s + r) % k) ≠ v₀`):
1. `((2 ^ v₀ - q) * x s ∓ c).natAbs ≠ 0`,
2. **`twoVal |(2 ^ v₀ - q) * x s ∓ c| = v₀ * r + min v₀ (v ((s + r) % k))`**,
3. **EXACT INVERSE DECODER** (zero orbit iteration!):
   - **`r = (twoVal |(2 ^ v₀ - q) * x s ∓ c| - 1) / v₀`**,
   - **`min v₀ (v ((s + r) % k)) = (twoVal |(2 ^ v₀ - q) * x s ∓ c| - 1) % v₀ + 1`**! -/
theorem universal_maximal_v0_run_exact_valuation_and_inverse_decoder :
    (∀ {q c k s v₀ r : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → s < k → 1 ≤ v₀ →
      CyclePlusChain q c x v k → x k = x 0 →
      (∀ t < r, v ((s + t) % k) = v₀) → v ((s + r) % k) ≠ v₀ →
      let A := (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) - (c : ℤ)).natAbs
      A ≠ 0 ∧
      twoVal A = v₀ * r + min v₀ (v ((s + r) % k)) ∧
      (twoVal A - 1) / v₀ = r ∧
      (twoVal A - 1) % v₀ + 1 = min v₀ (v ((s + r) % k))) ∧
    (∀ {q c k s v₀ r : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → s < k → 1 ≤ v₀ →
      CycleMinusChain q c x v k → x k = x 0 →
      (∀ t < r, v ((s + t) % k) = v₀) → v ((s + r) % k) ≠ v₀ →
      let A := (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x s : ℤ) + (c : ℤ)).natAbs
      A ≠ 0 ∧
      twoVal A = v₀ * r + min v₀ (v ((s + r) % k)) ∧
      (twoVal A - 1) / v₀ = r ∧
      (twoVal A - 1) % v₀ + 1 = min v₀ (v ((s + r) % k))) := by
  have hdecode : ∀ {v₀ r m : ℕ}, 1 ≤ v₀ → 1 ≤ m → m ≤ v₀ →
      (v₀ * r + m - 1) / v₀ = r ∧ (v₀ * r + m - 1) % v₀ + 1 = m := by
    intro v₀ r m hv₀ hm1 hmv
    have heq : v₀ * r + m - 1 = v₀ * r + (m - 1) := by omega
    have hlt : m - 1 < v₀ := by omega
    rw [heq, Nat.mul_add_div (by omega : 0 < v₀), Nat.div_eq_of_lt hlt, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, by omega⟩
  refine ⟨?_, ?_⟩
  · intro q c k s v₀ r x v hq hqodd hcodd hk hs hv₀ hch hcyc hrun hexit
    have hunw := unwrap_cyclic_plus_chain_loc (s := s) (M := r + 1) hk hch hcyc
    have h := universal_all_L0_block_first_divergence_two_adic_valuation.1
      (L₀ := 1) (t := r) (w := fun _ => v₀) hq hqodd hcodd le_rfl (fun _ _ => hv₀) hunw
      (fun i hi => hrun i hi) hexit
    have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
    have hN : cycNum q (fun _ => v₀) 1 = 1 := by simp [cycNum, qShiftSum]
    dsimp only at h
    rw [hS, hN, mul_one, pow_one, Nat.div_one, Nat.mod_one, qShiftSum, add_zero,
      Nat.add_zero, Nat.mod_eq_of_lt hs] at h
    have hve1 : 1 ≤ v ((s + r) % k) := (hch.2 ((s + r) % k) (Nat.mod_lt _ (by omega))).1
    have hdec := hdecode (r := r) (m := min v₀ (v ((s + r) % k))) hv₀ (Nat.le_min.mpr ⟨hv₀, hve1⟩) (Nat.min_le_left _ _)
    exact ⟨h.1, h.2, by rw [h.2]; exact hdec.1, by rw [h.2]; exact hdec.2⟩
  · intro q c k s v₀ r x v hq hqodd hcodd hk hs hv₀ hch hcyc hrun hexit
    have hunw := unwrap_cyclic_minus_chain_loc (s := s) (M := r + 1) hk hch hcyc
    have h := universal_all_L0_block_first_divergence_two_adic_valuation.2
      (L₀ := 1) (t := r) (w := fun _ => v₀) hq hqodd hcodd le_rfl (fun _ _ => hv₀) hunw
      (fun i hi => hrun i hi) hexit
    have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
    have hN : cycNum q (fun _ => v₀) 1 = 1 := by simp [cycNum, qShiftSum]
    dsimp only at h
    rw [hS, hN, mul_one, pow_one, Nat.div_one, Nat.mod_one, qShiftSum, add_zero,
      Nat.add_zero, Nat.mod_eq_of_lt hs] at h
    have hve1 : 1 ≤ v ((s + r) % k) := (hch.2 ((s + r) % k) (Nat.mod_lt _ (by omega))).1
    have hdec := hdecode (r := r) (m := min v₀ (v ((s + r) % k))) hv₀ (Nat.le_min.mpr ⟨hv₀, hve1⟩) (Nat.min_le_left _ _)
    exact ⟨h.1, h.2, by rw [h.2]; exact hdec.1, by rw [h.2]; exact hdec.2⟩

end FirstDivergenceValuationIdentity

/-! ## §2. Sharp Exit-Refined `3x ± 1` `v₀ = 2` Run Dichotomy (`8×` Sharper on `v_e ≥ 3` Exits!) -/

section SharpExitRefinedV2Dichotomy

/-- **SHARP EXIT-REFINED `3x ± 1` MAXIMAL `v₀ = 2` RUN DICHOTOMY (`∀ k ≥ 1`)**:
1. On EVERY nontrivial `3x + 1` cycle (`∀ i ≤ k, 1 < x i`, `x k = x 0`) and EVERY maximal `r`-step
   run of `v₀ = 2` starting at `s < k` and exiting at `e := (s + r) % k` (`v e ≠ 2`):
   - `twoVal (x s - 1) = 2 * r + min 2 (v e)` AND `r = (twoVal (x s - 1) - 1) / 2`,
   - If `v e = 1`: `twoVal (x s - 1) = 2 * r + 1` AND **`4 ^ (k + r) < 2 * 9 ^ k`**,
   - If `3 ≤ v e`: `twoVal (x s - 1) = 2 * r + 2` (EVEN!) AND **ZERO-CONSTANT `8×`-SHARPER
     `4 * 4 ^ (k + r) < 9 ^ k`, EQUIVALENTLY `2 * 2 ^ (k + r) < 3 ^ k`**!
2. On EVERY `3x - 1` cycle (`∀ k ≥ 1`) and EVERY maximal `r`-step run of `v₀ = 2` exiting at `e`:
   - `twoVal (x s + 1) = 2 * r + min 2 (v e)` AND `r = (twoVal (x s + 1) - 1) / 2`,
   - If `v e = 1`: **ZERO-CONSTANT `2 ^ (k + r) < 3 ^ k`** (attained at razor-edge `8 < 9` on `{5, 7}`!),
   - If `3 ≤ v e`: **ZERO-CONSTANT `2 * 2 ^ (k + r) < 3 ^ k`**! -/
theorem collatz_exit_refined_v2_run_sharp_dichotomy :
    (∀ {k s r : ℕ} {x v : ℕ → ℕ},
      1 ≤ k → s < k → PosQSyrChain 3 x v k → x k = x 0 → (∀ i ≤ k, 1 < x i) →
      (∀ t < r, v ((s + t) % k) = 2) → v ((s + r) % k) ≠ 2 →
      twoVal (x s - 1) = 2 * r + min 2 (v ((s + r) % k)) ∧
      (twoVal (x s - 1) - 1) / 2 = r ∧
      (v ((s + r) % k) = 1 → twoVal (x s - 1) = 2 * r + 1 ∧ 4 ^ (k + r) < 2 * 9 ^ k) ∧
      (3 ≤ v ((s + r) % k) →
        twoVal (x s - 1) = 2 * r + 2 ∧ 4 * 4 ^ (k + r) < 9 ^ k ∧ 2 * 2 ^ (k + r) < 3 ^ k)) ∧
    (∀ {k s r : ℕ} {x v : ℕ → ℕ},
      1 ≤ k → s < k → PosQSyrMinusChain 3 x v k → x k = x 0 →
      (∀ t < r, v ((s + t) % k) = 2) → v ((s + r) % k) ≠ 2 →
      twoVal (x s + 1) = 2 * r + min 2 (v ((s + r) % k)) ∧
      (twoVal (x s + 1) - 1) / 2 = r ∧
      (v ((s + r) % k) = 1 → twoVal (x s + 1) = 2 * r + 1 ∧ 2 ^ (k + r) < 3 ^ k) ∧
      (3 ≤ v ((s + r) % k) →
        twoVal (x s + 1) = 2 * r + 2 ∧ 4 * 4 ^ (k + r) < 9 ^ k ∧ 2 * 2 ^ (k + r) < 3 ^ k)) := by
  refine ⟨?_, ?_⟩
  · intro k s r x v hk hs hch hcyc hnontriv hrun hexit
    have hch_cyc : CyclePlusChain 3 1 x v k := hch
    have hdec := universal_maximal_v0_run_exact_valuation_and_inverse_decoder.1
      (q := 3) (c := 1) (v₀ := 2) (by decide) (by decide) (by decide) hk hs (by decide) hch_cyc hcyc hrun hexit
    have hxs_gt1 : 1 < x s := hnontriv s (le_of_lt hs)
    have hA_eq : (((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) - ((1 : ℕ) : ℤ)).natAbs = x s - 1 := by
      have hz : ((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) - ((1 : ℕ) : ℤ) = ((x s - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hxs_gt1)]; norm_num
      rw [hz, Int.natAbs_natCast]
    dsimp only at hdec; rw [hA_eq] at hdec
    have h94 := collatz_cycle_trailing_zeros_nine_fourths_entropy hk hch hcyc hnontriv s (le_of_lt hs)
    refine ⟨hdec.2.1, hdec.2.2.1, ?_, ?_⟩
    · intro hv1
      have htv : twoVal (x s - 1) = 2 * r + 1 := by rw [hdec.2.1, hv1]; rfl
      have hlt := h94.2.2
      rw [htv, show 2 ^ (2 * r + 1) = 2 * 4 ^ r by rw [pow_succ', pow_mul]; norm_num] at hlt
      have hmul : 2 * 4 ^ (k + r) < 4 * 9 ^ k := by
        rw [show 2 * 4 ^ (k + r) = 4 ^ k * (2 * 4 ^ r) by rw [pow_add]; ring]; exact hlt
      exact ⟨htv, by omega⟩
    · intro hv3
      have hmin : min 2 (v ((s + r) % k)) = 2 := Nat.min_eq_left (by omega)
      have htv : twoVal (x s - 1) = 2 * r + 2 := by rw [hdec.2.1, hmin]
      have heven : twoVal (x s - 1) % 2 = 0 := by rw [htv]; omega
      have hlt := h94.2.1 heven
      rw [htv, show 2 ^ (2 * r + 2) = 4 * 4 ^ r by
        rw [pow_add, pow_mul]; norm_num; ring] at hlt
      have h4lt : 4 * 4 ^ (k + r) < 9 ^ k := by
        rw [show 4 * 4 ^ (k + r) = 4 ^ k * (4 * 4 ^ r) by rw [pow_add]; ring]; exact hlt
      have hsq : (2 * 2 ^ (k + r)) ^ 2 < (3 ^ k) ^ 2 := by
        have h1 : (2 * 2 ^ (k + r)) ^ 2 = 4 * 4 ^ (k + r) := by
          rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm (k + r) 2, pow_mul]; norm_num
        have h2 : (3 ^ k) ^ 2 = 9 ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        rw [h1, h2]; exact h4lt
      exact ⟨htv, h4lt, nat_lt_of_pow_lt_pow_loc hsq⟩
  · intro k s r x v hk hs hch hcyc hrun hexit
    have hch_m : CycleMinusChain 3 1 x v k :=
      ⟨hch.1, fun i hi => ⟨(hch.2 i hi).1, by have := (hch.1 i (by omega)).1; omega, (hch.2 i hi).2⟩⟩
    have hdec := universal_maximal_v0_run_exact_valuation_and_inverse_decoder.2
      (q := 3) (c := 1) (v₀ := 2) (by decide) (by decide) (by decide) hk hs (by decide) hch_m hcyc hrun hexit
    have hA_eq : (((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) + ((1 : ℕ) : ℤ)).natAbs = x s + 1 := by
      have hz : ((2 : ℤ) ^ 2 - ((3 : ℕ) : ℤ)) * (x s : ℤ) + ((1 : ℕ) : ℤ) = ((x s + 1 : ℕ) : ℤ) := by
        push_cast; norm_num
      rw [hz, Int.natAbs_natCast]
    dsimp only at hdec; rw [hA_eq] at hdec
    have h94 := collatz_minus_cycle_trailing_ones_nine_fourths_entropy hk hch hcyc s (le_of_lt hs)
    refine ⟨hdec.2.1, hdec.2.2.1, ?_, ?_⟩
    · intro hv1
      have htv : twoVal (x s + 1) = 2 * r + 1 := by rw [hdec.2.1, hv1]; rfl
      have hlt := h94.2.2
      rw [htv, show 2 ^ (2 * r + 1) = 2 * 4 ^ r by rw [pow_succ', pow_mul]; norm_num] at hlt
      have h4lt : 4 ^ (k + r) < 9 ^ k := by
        have hmul : 2 * 4 ^ (k + r) < 2 * 9 ^ k := by
          rw [show 2 * 4 ^ (k + r) = 4 ^ k * (2 * 4 ^ r) by rw [pow_add]; ring]; exact hlt
        omega
      have hsq : (2 ^ (k + r)) ^ 2 < (3 ^ k) ^ 2 := by
        have h1 : (2 ^ (k + r)) ^ 2 = 4 ^ (k + r) := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        have h2 : (3 ^ k) ^ 2 = 9 ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        rw [h1, h2]; exact h4lt
      exact ⟨htv, nat_lt_of_pow_lt_pow_loc hsq⟩
    · intro hv3
      have hmin : min 2 (v ((s + r) % k)) = 2 := Nat.min_eq_left (by omega)
      have htv : twoVal (x s + 1) = 2 * r + 2 := by rw [hdec.2.1, hmin]
      have heven : twoVal (x s + 1) % 2 = 0 := by rw [htv]; omega
      have hlt := h94.2.1 heven
      rw [htv, show 2 ^ (2 * r + 2) = 4 * 4 ^ r by
        rw [pow_add, pow_mul]; norm_num; ring] at hlt
      have h4lt : 4 * 4 ^ (k + r) < 9 ^ k := by
        rw [show 4 * 4 ^ (k + r) = 4 ^ k * (4 * 4 ^ r) by rw [pow_add]; ring]; exact hlt
      have hsq : (2 * 2 ^ (k + r)) ^ 2 < (3 ^ k) ^ 2 := by
        have h1 : (2 * 2 ^ (k + r)) ^ 2 = 4 * 4 ^ (k + r) := by
          rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm (k + r) 2, pow_mul]; norm_num
        have h2 : (3 ^ k) ^ 2 = 9 ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        rw [h1, h2]; exact h4lt
      exact ⟨htv, h4lt, nat_lt_of_pow_lt_pow_loc hsq⟩

end SharpExitRefinedV2Dichotomy

/-! ## §3. Universal All-`q`, All-`c`, All-`v₀` Global Valuation-Jump Conservation Law -/

section GlobalValuationJumpAndProductConservation

private theorem sumFilt_congr {P Q : ℕ → Bool} {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, P j = Q j) → (∀ j < n, P j = true → f j = g j) →
      sumFilt P f n = sumFilt Q g n
  | 0, _, _ => rfl
  | n + 1, hPQ, hfg => by
    simp only [sumFilt]
    rw [sumFilt_congr n (fun j hj => hPQ j (by omega)) (fun j hj hp => hfg j (by omega) hp)]
    rw [hPQ n (Nat.lt_succ_self n)]
    cases hQ : Q n with
    | false => rfl
    | true =>
      have hP : P n = true := by rw [hPQ n (Nat.lt_succ_self n), hQ]
      simp [hfg n (Nat.lt_succ_self n) hP]

private theorem sumFilt_add_complement (P : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n, sumFilt P f n + sumFilt (fun j => !P j) f n = sumFilt (fun _ => true) f n
  | 0 => rfl
  | n + 1 => by
    simp only [sumFilt]
    have ih := sumFilt_add_complement P f n
    by_cases hP : P n = true
    · simp [hP]; omega
    · have hPf : P n = false := Bool.eq_false_iff.mpr hP
      simp [hPf]; omega

private theorem sumFilt_add_fn (P : ℕ → Bool) (f g : ℕ → ℕ) :
    ∀ n, sumFilt P (fun j => f j + g j) n = sumFilt P f n + sumFilt P g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumFilt]
    rw [sumFilt_add_fn P f g n]
    cases hP : P n
    · simp
    · simp; omega

private theorem sumFilt_const (P : ℕ → Bool) (a : ℕ) :
    ∀ n, sumFilt P (fun _ => a) n = a * countFilt P n
  | 0 => by simp [sumFilt, countFilt]
  | n + 1 => by
    simp only [sumFilt, countFilt]
    rw [sumFilt_const P a n]
    cases hP : P n <;> simp [Nat.mul_add]

private theorem sumAll_cyclic_shift {k : ℕ} (hk : 1 ≤ k) (g : ℕ → ℕ) :
    sumFilt (fun _ => true) (fun j => g ((j + 1) % k)) k = sumFilt (fun _ => true) g k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : ∀ n ≤ m, sumFilt (fun _ => true) (fun j => g ((j + 1) % (m + 1))) n =
      sumFilt (fun _ => true) (fun j => g (j + 1)) n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; simp only [sumFilt, ↓reduceIte]
      rw [ih (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : ∀ n, sumFilt (fun _ => true) g (n + 1) = g 0 + sumFilt (fun _ => true) (fun j => g (j + 1)) n := by
    intro n; induction n with
    | zero => simp [sumFilt]
    | succ n ih => simp only [sumFilt, ↓reduceIte] at ih ⊢; omega
  rw [h2 m]
  simp only [sumFilt, ↓reduceIte]
  rw [h1 m le_rfl, Nat.mod_self]
  omega

private theorem non_constant_implies_all_nonfixed_plus {q c k v₀ : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hk : 1 ≤ k) (hv₀ : 1 ≤ v₀)
    (hch : CyclePlusChain q c x v k) (hcyc : x k = x 0) (hne_const : ∃ i < k, v i ≠ v₀) :
    ∀ j < k, (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) - (c : ℤ)).natAbs ≠ 0 := by
  obtain ⟨i₀, hi₀, hvi₀⟩ := hne_const
  intro j hj h0
  have hstep_z : ∀ t, (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + t) % k) : ℤ) - (c : ℤ)).natAbs = 0 ∧
      v ((j + t) % k) = v₀ := by
    intro t; induction t with
    | zero =>
      have h0' : (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + 0) % k) : ℤ) - (c : ℤ)).natAbs = 0 := by
        simpa [Nat.mod_eq_of_lt hj] using h0
      have hidx : (j + 0) % k < k := Nat.mod_lt _ (by omega)
      have hunw := unwrap_cyclic_plus_chain_loc (s := j) (M := 1) hk hch hcyc
      have hst := (hunw.2 0 (by decide)).2
      have hy'_odd := (hunw.1 1 le_rfl).2
      have hcomp := (one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd).1 hst
      have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
      have hN : cycNum q (rotSeq (fun _ => v₀) 1 (0 % 1)) 1 = 1 := by simp [cycNum, qShiftSum]
      dsimp only at hcomp; rw [hS, hN, pow_one, mul_one] at hcomp
      have hv_eq : v ((j + 0) % k) = v₀ := by
        by_contra hne
        exact (hcomp.2.2.2 hne).1 h0'
      exact ⟨h0', hv_eq⟩
    | succ t ih =>
      have hunw := unwrap_cyclic_plus_chain_loc (s := j) (M := t + 2) hk hch hcyc
      have hst_t := (hunw.2 t (by omega)).2
      have hy'_odd_t := (hunw.1 (t + 1) (by omega)).2
      have hcomp_t := (one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd_t).1 hst_t
      have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
      have hN0 : cycNum q (rotSeq (fun _ => v₀) 1 (0 % 1)) 1 = 1 := by simp [cycNum, qShiftSum]
      dsimp only at hcomp_t; rw [hS, hN0, pow_one, mul_one] at hcomp_t
      have h0_succ : (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + (t + 1)) % k) : ℤ) - (c : ℤ)).natAbs = 0 := by
        by_contra hne
        exact ((hcomp_t.2.1 ih.2).mpr hne) ih.1
      have hst_s := (hunw.2 (t + 1) (by omega)).2
      have hy'_odd_s := (hunw.1 (t + 2) le_rfl).2
      have hcomp_s := (one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd_s).1 hst_s
      dsimp only at hcomp_s; rw [hS, hN0, pow_one, mul_one] at hcomp_s
      have hv_eq : v ((j + (t + 1)) % k) = v₀ := by
        by_contra hne
        exact (hcomp_s.2.2.2 hne).1 h0_succ
      exact ⟨h0_succ, hv_eq⟩
  have ht_eq : (j + (i₀ + k - j)) % k = i₀ := by
    rw [show j + (i₀ + k - j) = i₀ + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
  have hcontr := (hstep_z (i₀ + k - j)).2
  rw [ht_eq] at hcontr
  exact hvi₀ hcontr

private theorem non_constant_implies_all_nonfixed_minus {q c k v₀ : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hcodd : c % 2 = 1) (hk : 1 ≤ k) (hv₀ : 1 ≤ v₀)
    (hch : CycleMinusChain q c x v k) (hcyc : x k = x 0) (hne_const : ∃ i < k, v i ≠ v₀) :
    ∀ j < k, (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) + (c : ℤ)).natAbs ≠ 0 := by
  obtain ⟨i₀, hi₀, hvi₀⟩ := hne_const
  intro j hj h0
  have hstep_z : ∀ t, (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + t) % k) : ℤ) + (c : ℤ)).natAbs = 0 ∧
      v ((j + t) % k) = v₀ := by
    intro t; induction t with
    | zero =>
      have h0' : (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + 0) % k) : ℤ) + (c : ℤ)).natAbs = 0 := by
        simpa [Nat.mod_eq_of_lt hj] using h0
      have hunw := unwrap_cyclic_minus_chain_loc (s := j) (M := 1) hk hch hcyc
      have hlt := (hunw.2 0 (by decide)).2.1
      have hst := (hunw.2 0 (by decide)).2.2
      have hy'_odd := (hunw.1 1 le_rfl).2
      have hcomp := (one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd).2 hlt hst
      have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
      have hN : cycNum q (rotSeq (fun _ => v₀) 1 (0 % 1)) 1 = 1 := by simp [cycNum, qShiftSum]
      dsimp only at hcomp; rw [hS, hN, pow_one, mul_one] at hcomp
      have hv_eq : v ((j + 0) % k) = v₀ := by
        by_contra hne
        exact (hcomp.2.2.2 hne).1 h0'
      exact ⟨h0', hv_eq⟩
    | succ t ih =>
      have hunw := unwrap_cyclic_minus_chain_loc (s := j) (M := t + 2) hk hch hcyc
      have hlt_t := (hunw.2 t (by omega)).2.1
      have hst_t := (hunw.2 t (by omega)).2.2
      have hy'_odd_t := (hunw.1 (t + 1) (by omega)).2
      have hcomp_t := (one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd_t).2 hlt_t hst_t
      have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
      have hN0 : cycNum q (rotSeq (fun _ => v₀) 1 (0 % 1)) 1 = 1 := by simp [cycNum, qShiftSum]
      dsimp only at hcomp_t; rw [hS, hN0, pow_one, mul_one] at hcomp_t
      have h0_succ : (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + (t + 1)) % k) : ℤ) + (c : ℤ)).natAbs = 0 := by
        by_contra hne
        exact ((hcomp_t.2.1 ih.2).mpr hne) ih.1
      have hlt_s := (hunw.2 (t + 1) (by omega)).2.1
      have hst_s := (hunw.2 (t + 1) (by omega)).2.2
      have hy'_odd_s := (hunw.1 (t + 2) le_rfl).2
      have hcomp_s := (one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd_s).2 hlt_s hst_s
      dsimp only at hcomp_s; rw [hS, hN0, pow_one, mul_one] at hcomp_s
      have hv_eq : v ((j + (t + 1)) % k) = v₀ := by
        by_contra hne
        exact (hcomp_s.2.2.2 hne).1 h0_succ
      exact ⟨h0_succ, hv_eq⟩
  have ht_eq : (j + (i₀ + k - j)) % k = i₀ := by
    rw [show j + (i₀ + k - j) = i₀ + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
  have hcontr := (hstep_z (i₀ + k - j)).2
  rw [ht_eq] at hcontr
  exact hvi₀ hcontr

/-- **UNIVERSAL ALL-`q`, ALL-`c`, ALL-`v₀` GLOBAL VALUATION-JUMP CONSERVATION LAW (BOTH `q x + c` & `q x - c`)**:
For EVERY odd `q ≥ 3`, odd `c ≥ 1`, `1 ≤ v₀`, and EVERY `k`-step `q x ± c` cycle (`x k = x 0`)
not identically constant at `v₀` (`∃ i < k, v i ≠ v₀`), setting `a j := twoVal |(2 ^ v₀ - q) * x j ∓ c|`:
1. **Pointwise exact transitions (`∀ j < k`)**:
   `v j = v₀ → a j = v₀ + a ((j + 1) % k)` AND `v j ≠ v₀ → a j = min v₀ (v j)`,
2. **Exact Subtraction-Free Global Conservation Identity**:
   **`sumFilt (fun j => v j != v₀) (fun j => a ((j + 1) % k)) k = v₀ * countFilt (fun j => v j == v₀) k + sumFilt (fun j => v j != v₀) (fun j => min v₀ (v j)) k`**! -/
theorem universal_all_v0_global_valuation_jump_conservation :
    (∀ {q c k v₀ : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → 1 ≤ v₀ →
      CyclePlusChain q c x v k → x k = x 0 → (∃ i < k, v i ≠ v₀) →
      let a : ℕ → ℕ := fun j => twoVal (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) - (c : ℤ)).natAbs
      (∀ j < k, (v j = v₀ → a j = v₀ + a ((j + 1) % k)) ∧ (v j ≠ v₀ → a j = min v₀ (v j))) ∧
      sumFilt (fun j => v j != v₀) (fun j => a ((j + 1) % k)) k =
        v₀ * countFilt (fun j => v j == v₀) k +
        sumFilt (fun j => v j != v₀) (fun j => min v₀ (v j)) k) ∧
    (∀ {q c k v₀ : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → 1 ≤ v₀ →
      CycleMinusChain q c x v k → x k = x 0 → (∃ i < k, v i ≠ v₀) →
      let a : ℕ → ℕ := fun j => twoVal (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) + (c : ℤ)).natAbs
      (∀ j < k, (v j = v₀ → a j = v₀ + a ((j + 1) % k)) ∧ (v j ≠ v₀ → a j = min v₀ (v j))) ∧
      sumFilt (fun j => v j != v₀) (fun j => a ((j + 1) % k)) k =
        v₀ * countFilt (fun j => v j == v₀) k +
        sumFilt (fun j => v j != v₀) (fun j => min v₀ (v j)) k) := by
  have hcons : ∀ {k v₀ : ℕ} {v a : ℕ → ℕ}, 1 ≤ k →
      (∀ j < k, (v j = v₀ → a j = v₀ + a ((j + 1) % k)) ∧ (v j ≠ v₀ → a j = min v₀ (v j))) →
      sumFilt (fun j => v j != v₀) (fun j => a ((j + 1) % k)) k =
        v₀ * countFilt (fun j => v j == v₀) k +
        sumFilt (fun j => v j != v₀) (fun j => min v₀ (v j)) k := by
    intro k v₀ v a hk hpt
    have hshift := sumAll_cyclic_shift hk a
    have hsplit_a := sumFilt_add_complement (fun j => v j == v₀) a k
    have hsplit_next := sumFilt_add_complement (fun j => v j == v₀) (fun j => a ((j + 1) % k)) k
    have hneg_eq : ∀ j, (!(v j == v₀)) = (v j != v₀) := fun _ => rfl
    have heq_on_v0 : sumFilt (fun j => v j == v₀) a k =
        v₀ * countFilt (fun j => v j == v₀) k +
        sumFilt (fun j => v j == v₀) (fun j => a ((j + 1) % k)) k := by
      rw [← sumFilt_const (fun j => v j == v₀) v₀ k, ← sumFilt_add_fn]
      exact sumFilt_congr k (fun _ _ => rfl) (fun j hj hp => (hpt j hj).1 (beq_iff_eq.mp hp))
    have heq_off_v0 : sumFilt (fun j => !(v j == v₀)) a k =
        sumFilt (fun j => v j != v₀) (fun j => min v₀ (v j)) k :=
      sumFilt_congr k (fun j _ => hneg_eq j) (fun j hj hp => by
        have hne : v j ≠ v₀ := by intro heq; simp [heq] at hp
        exact (hpt j hj).2 hne)
    have hnext_off : sumFilt (fun j => !(v j == v₀)) (fun j => a ((j + 1) % k)) k =
        sumFilt (fun j => v j != v₀) (fun j => a ((j + 1) % k)) k :=
      sumFilt_congr k (fun j _ => hneg_eq j) (fun _ _ _ => rfl)
    omega
  refine ⟨?_, ?_⟩
  · intro q c k v₀ x v hq hqodd hcodd hk hv₀ hch hcyc hne_const
    have hnf := non_constant_implies_all_nonfixed_plus hq hqodd hcodd hk hv₀ hch hcyc hne_const
    have hpt : ∀ j < k,
        (v j = v₀ → twoVal (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) - (c : ℤ)).natAbs =
          v₀ + twoVal (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + 1) % k) : ℤ) - (c : ℤ)).natAbs) ∧
        (v j ≠ v₀ → twoVal (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) - (c : ℤ)).natAbs = min v₀ (v j)) := by
      intro j hj
      have hunw := unwrap_cyclic_plus_chain_loc (s := j) (M := 1) hk hch hcyc
      have hst := (hunw.2 0 (by decide)).2
      have hy'_odd := (hunw.1 1 le_rfl).2
      have hcomp := (one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd).1 hst
      have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
      have hN0 : cycNum q (rotSeq (fun _ => v₀) 1 (0 % 1)) 1 = 1 := by simp [cycNum, qShiftSum]
      dsimp only at hcomp; rw [hS, hN0, pow_one, mul_one, Nat.add_zero, Nat.mod_eq_of_lt hj] at hcomp
      exact ⟨fun hv => hcomp.2.2.1 hv (hnf ((j + 1) % k) (Nat.mod_lt _ (by omega))),
        fun hne => (hcomp.2.2.2 hne).2⟩
    exact ⟨hpt, hcons hk hpt⟩
  · intro q c k v₀ x v hq hqodd hcodd hk hv₀ hch hcyc hne_const
    have hnf := non_constant_implies_all_nonfixed_minus hq hqodd hcodd hk hv₀ hch hcyc hne_const
    have hpt : ∀ j < k,
        (v j = v₀ → twoVal (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) + (c : ℤ)).natAbs =
          v₀ + twoVal (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + 1) % k) : ℤ) + (c : ℤ)).natAbs) ∧
        (v j ≠ v₀ → twoVal (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) + (c : ℤ)).natAbs = min v₀ (v j)) := by
      intro j hj
      have hunw := unwrap_cyclic_minus_chain_loc (s := j) (M := 1) hk hch hcyc
      have hlt := (hunw.2 0 (by decide)).2.1
      have hst := (hunw.2 0 (by decide)).2.2
      have hy'_odd := (hunw.1 1 le_rfl).2
      have hcomp := (one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd).2 hlt hst
      have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
      have hN0 : cycNum q (rotSeq (fun _ => v₀) 1 (0 % 1)) 1 = 1 := by simp [cycNum, qShiftSum]
      dsimp only at hcomp; rw [hS, hN0, pow_one, mul_one, Nat.add_zero, Nat.mod_eq_of_lt hj] at hcomp
      exact ⟨fun hv => hcomp.2.2.1 hv (hnf ((j + 1) % k) (Nat.mod_lt _ (by omega))),
        fun hne => (hcomp.2.2.2 hne).2⟩
    exact ⟨hpt, hcons hk hpt⟩

/-! ## §4. Universal Global `v₀`-Run Product `(2, q)`-Adic Eigenfunction Conservation Law -/

private theorem prodFilt_congr {P Q : ℕ → Bool} {f g : ℕ → ℕ} :
    ∀ n, (∀ j < n, P j = Q j) → (∀ j < n, P j = true → f j = g j) →
      prodFilt P f n = prodFilt Q g n
  | 0, _, _ => rfl
  | n + 1, hPQ, hfg => by
    simp only [prodFilt]
    rw [prodFilt_congr n (fun j hj => hPQ j (by omega)) (fun j hj hp => hfg j (by omega) hp)]
    rw [hPQ n (Nat.lt_succ_self n)]
    cases hQ : Q n with
    | false => rfl
    | true =>
      have hP : P n = true := by rw [hPQ n (Nat.lt_succ_self n), hQ]
      simp [hfg n (Nat.lt_succ_self n) hP]

private theorem prodFilt_mul_fn (P : ℕ → Bool) (f g : ℕ → ℕ) :
    ∀ n, prodFilt P (fun j => f j * g j) n = prodFilt P f n * prodFilt P g n
  | 0 => by simp [prodFilt]
  | n + 1 => by
    simp only [prodFilt]
    rw [prodFilt_mul_fn P f g n]
    cases hP : P n
    · simp
    · simp; ring

private theorem prodFilt_const (P : ℕ → Bool) (a : ℕ) :
    ∀ n, prodFilt P (fun _ => a) n = a ^ countFilt P n
  | 0 => by simp [prodFilt, countFilt]
  | n + 1 => by
    simp only [prodFilt, countFilt]
    rw [prodFilt_const P a n]
    cases hP : P n <;> simp [pow_succ]

private theorem prodFilt_split (P Q : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n, prodFilt P f n =
      prodFilt (fun j => P j && Q j) f n * prodFilt (fun j => P j && !Q j) f n
  | 0 => by simp [prodFilt]
  | n + 1 => by
    simp only [prodFilt]
    rw [prodFilt_split P Q f n]
    by_cases hP : P n = true
    · by_cases hQ : Q n = true
      · simp [hP, hQ]; ring
      · have hQf : Q n = false := Bool.eq_false_iff.mpr hQ
        simp [hP, hQf]; ring
    · have hPf : P n = false := Bool.eq_false_iff.mpr hP
      simp [hPf]

private theorem countFilt_split (P Q : ℕ → Bool) :
    ∀ n, countFilt P n =
      countFilt (fun j => P j && Q j) n + countFilt (fun j => P j && !Q j) n
  | 0 => rfl
  | n + 1 => by
    simp only [countFilt]
    have ih := countFilt_split P Q n
    by_cases hP : P n = true
    · by_cases hQ : Q n = true
      · simp [hP, hQ]; omega
      · have hQf : Q n = false := Bool.eq_false_iff.mpr hQ
        simp [hP, hQf]; omega
    · have hPf : P n = false := Bool.eq_false_iff.mpr hP
      simp [hPf]; omega

private theorem countFilt_congr {P Q : ℕ → Bool} :
    ∀ n, (∀ j < n, P j = Q j) → countFilt P n = countFilt Q n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [countFilt]
    rw [countFilt_congr n (fun j hj => h j (by omega)), h n (Nat.lt_succ_self n)]

private theorem prodFilt_pos {P : ℕ → Bool} {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, P j = true → 0 < f j) → 0 < prodFilt P f n
  | 0, _ => by simp [prodFilt]
  | n + 1, hf => by
    simp only [prodFilt]
    have h1 := prodFilt_pos n (fun j hj hp => hf j (by omega) hp)
    cases hP : P n with
    | false => simpa using h1
    | true => simpa using Nat.mul_pos h1 (hf n (Nat.lt_succ_self n) hP)

private theorem two_pow_count_dvd_prodFilt {P : ℕ → Bool} {f : ℕ → ℕ} :
    ∀ n, (∀ j < n, P j = true → 2 ∣ f j) → 2 ^ countFilt P n ∣ prodFilt P f n
  | 0, _ => by simp [countFilt, prodFilt]
  | n + 1, h2 => by
    simp only [countFilt, prodFilt]
    have ih := two_pow_count_dvd_prodFilt n (fun j hj hp => h2 j (by omega) hp)
    cases hP : P n with
    | false => simpa using ih
    | true =>
      simp only [↓reduceIte, pow_succ]
      exact Nat.mul_dvd_mul ih (h2 n (Nat.lt_succ_self n) hP)

private theorem prodAll_cyclic_shift {k : ℕ} (hk : 1 ≤ k) (g : ℕ → ℕ) :
    prodFilt (fun _ => true) (fun j => g ((j + 1) % k)) k = prodFilt (fun _ => true) g k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : ∀ n ≤ m, prodFilt (fun _ => true) (fun j => g ((j + 1) % (m + 1))) n =
      prodFilt (fun _ => true) (fun j => g (j + 1)) n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; simp only [prodFilt, ↓reduceIte]
      rw [ih (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : ∀ n, prodFilt (fun _ => true) g (n + 1) = g 0 * prodFilt (fun _ => true) (fun j => g (j + 1)) n := by
    intro n; induction n with
    | zero => simp [prodFilt]
    | succ n ih => simp only [prodFilt, ↓reduceIte] at ih ⊢; rw [ih]; ring
  rw [h2 m]
  simp only [prodFilt, ↓reduceIte]
  rw [h1 m le_rfl, Nat.mod_self]; ring

private theorem pred_succ_mod_loc {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    ((j + 1) % k + k - 1) % k = j := by
  by_cases hlt : j + 1 < k
  · rw [Nat.mod_eq_of_lt hlt, show j + 1 + k - 1 = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have heq : j + 1 = k := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem global_product_conservation_core {q k v₀ : ℕ} {v A : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hk : 1 ≤ k)
    (hApos : ∀ j < k, 0 < A j) (hAeven : ∀ j < k, 2 ∣ A j)
    (hstep : ∀ j < k, v j = v₀ → q * A j = 2 ^ v₀ * A ((j + 1) % k)) :
    let isStart : ℕ → Bool := fun j => !(v ((j + k - 1) % k) == v₀) && (v j == v₀)
    let isExit : ℕ → Bool := fun j => (v ((j + k - 1) % k) == v₀) && !(v j == v₀)
    let N := countFilt (fun j => v j == v₀) k
    let R := countFilt isStart k
    let P_start := prodFilt isStart A k
    let P_exit := prodFilt isExit A k
    R = countFilt isExit k ∧
    q ^ N * P_start = 2 ^ (v₀ * N) * P_exit ∧
    2 ^ (v₀ * N + R) ∣ P_start ∧
    2 ^ R * q ^ N ∣ P_exit ∧
    twoVal P_start = v₀ * N + twoVal P_exit := by
  intro isStart isExit N R P_start P_exit
  let P_cur : ℕ → Bool := fun j => v j == v₀
  let P_prev : ℕ → Bool := fun j => v ((j + k - 1) % k) == v₀
  -- Step 1: `countFilt P_cur k = countFilt P_prev k`, hence `R = countFilt isExit k`!
  have hcount_eq : countFilt P_cur k = countFilt P_prev k := by
    have hsum_eq : sumFilt (fun _ => true) (fun j => if P_prev ((j + 1) % k) then 1 else 0) k =
        sumFilt (fun _ => true) (fun j => if P_prev j then 1 else 0) k :=
      sumAll_cyclic_shift hk (fun j => if P_prev j then 1 else 0)
    have hto_count : ∀ (Q : ℕ → Bool) n, sumFilt (fun _ => true) (fun j => if Q j then 1 else 0) n = countFilt Q n := by
      intro Q n; induction n with
      | zero => rfl
      | succ n ih => simp only [sumFilt, countFilt, ↓reduceIte, ih]
    rw [hto_count P_prev k] at hsum_eq
    rw [← hsum_eq, ← hto_count P_cur k]
    exact sumFilt_congr k (fun _ _ => rfl) (fun j hj _ => by
      simp only [P_cur, P_prev, pred_succ_mod_loc hk hj])
  have hsplit_c1 := countFilt_split P_cur P_prev k
  have hsplit_c2 := countFilt_split P_prev P_cur k
  have hint_c : countFilt (fun j => P_cur j && P_prev j) k = countFilt (fun j => P_prev j && P_cur j) k :=
    countFilt_congr k (fun j _ => Bool.and_comm (P_cur j) (P_prev j))
  have hstart_c : countFilt (fun j => P_cur j && !P_prev j) k = R :=
    countFilt_congr k (fun j _ => Bool.and_comm (P_cur j) (!P_prev j))
  have hexit_c : countFilt (fun j => P_prev j && !P_cur j) k = countFilt isExit k := rfl
  have hR_eq : R = countFilt isExit k := by omega
  -- Step 2: Multiply `q * A j = 2 ^ v₀ * A ((j + 1) % k)` over all `j < k` with `v j = v₀`!
  have hprod_eq : q ^ N * prodFilt P_cur A k = 2 ^ (v₀ * N) * prodFilt P_cur (fun j => A ((j + 1) % k)) k := by
    have h1 : prodFilt P_cur (fun j => q * A j) k = prodFilt P_cur (fun j => 2 ^ v₀ * A ((j + 1) % k)) k :=
      prodFilt_congr k (fun _ _ => rfl) (fun j hj hp => hstep j hj (beq_iff_eq.mp hp))
    rw [prodFilt_mul_fn, prodFilt_mul_fn, prodFilt_const, prodFilt_const, ← pow_mul] at h1
    exact h1
  -- Step 3: Cyclic shift `prodFilt P_cur (fun j => A ((j + 1) % k)) k = prodFilt P_prev A k`!
  have hshift_prod : prodFilt P_cur (fun j => A ((j + 1) % k)) k = prodFilt P_prev A k := by
    have hto_all : ∀ (Q : ℕ → Bool) (f : ℕ → ℕ) n,
        prodFilt (fun _ => true) (fun j => if Q j then f j else 1) n = prodFilt Q f n := by
      intro Q f n; induction n with
      | zero => rfl
      | succ n ih => simp only [prodFilt, ↓reduceIte, ih]
    have hcs := prodAll_cyclic_shift hk (fun j => if P_prev j then A j else 1)
    rw [hto_all P_prev A k] at hcs
    rw [← hcs, ← hto_all P_cur (fun j => A ((j + 1) % k)) k]
    exact prodFilt_congr k (fun _ _ => rfl) (fun j hj _ => by
      simp only [P_cur, P_prev, pred_succ_mod_loc hk hj])
  rw [hshift_prod] at hprod_eq
  -- Step 4: Split both `prodFilt P_cur A k` and `prodFilt P_prev A k` along the interior `P_cur && P_prev` and cancel!
  have hsp1 := prodFilt_split P_cur P_prev A k
  have hsp2 := prodFilt_split P_prev P_cur A k
  have hint_p : prodFilt (fun j => P_cur j && P_prev j) A k = prodFilt (fun j => P_prev j && P_cur j) A k :=
    prodFilt_congr k (fun j _ => Bool.and_comm (P_cur j) (P_prev j)) (fun _ _ _ => rfl)
  have hstart_p : prodFilt (fun j => P_cur j && !P_prev j) A k = P_start :=
    prodFilt_congr k (fun j _ => Bool.and_comm (P_cur j) (!P_prev j)) (fun _ _ _ => rfl)
  rw [hsp1, hsp2, hint_p, hstart_p] at hprod_eq
  have hint_pos : 0 < prodFilt (fun j => P_prev j && P_cur j) A k :=
    prodFilt_pos k (fun j hj _ => hApos j hj)
  have hpeig : q ^ N * P_start = 2 ^ (v₀ * N) * P_exit := by
    have hrearr : (q ^ N * P_start) * prodFilt (fun j => P_prev j && P_cur j) A k =
        (2 ^ (v₀ * N) * P_exit) * prodFilt (fun j => P_prev j && P_cur j) A k := by
      dsimp only [P_exit, isExit]; linarith [hprod_eq]
    exact Nat.eq_of_mul_eq_mul_right hint_pos hrearr
  -- Step 5: Simultaneous boosted global `(2, q)`-adic divisibility & exact product valuation drift!
  have h2R_dvd_exit : 2 ^ R ∣ P_exit := by
    rw [hR_eq]
    exact two_pow_count_dvd_prodFilt k (fun j hj _ => hAeven j hj)
  obtain ⟨m, hm⟩ := h2R_dvd_exit
  have hqN_odd : q ^ N % 2 = 1 := odd_pow_of_odd hqodd N
  have hcop_2_qN : Nat.Coprime 2 (q ^ N) := coprime_two_of_odd hqN_odd
  have hcop_pow : ∀ e, Nat.Coprime (2 ^ e) (q ^ N) := fun e => hcop_2_qN.pow_left e
  have hdvd_start : 2 ^ (v₀ * N + R) ∣ P_start := by
    have hmul_dvd : 2 ^ (v₀ * N + R) ∣ q ^ N * P_start := by
      refine ⟨m, ?_⟩
      calc q ^ N * P_start = 2 ^ (v₀ * N) * P_exit := hpeig
        _ = 2 ^ (v₀ * N) * (2 ^ R * m) := by rw [hm]
        _ = 2 ^ (v₀ * N + R) * m := by rw [pow_add, mul_assoc]
    exact (hcop_pow (v₀ * N + R)).dvd_of_dvd_mul_left hmul_dvd
  have hdvd_exit : 2 ^ R * q ^ N ∣ P_exit := by
    have hqN_dvd : q ^ N ∣ P_exit :=
      (hcop_pow (v₀ * N)).symm.dvd_of_dvd_mul_left ⟨P_start, hpeig.symm⟩
    exact (hcop_pow R).mul_dvd_of_dvd_of_dvd ⟨m, hm⟩ hqN_dvd
  have hPs_pos : 0 < P_start := prodFilt_pos k (fun j hj _ => hApos j hj)
  have hPe_pos : 0 < P_exit := prodFilt_pos k (fun j hj _ => hApos j hj)
  have hdrift : twoVal P_start = v₀ * N + twoVal P_exit := by
    have hl := twoVal_mul_odd_left hqN_odd hPs_pos
    have hr := twoVal_mul_two_pow_left (e := v₀ * N) hPe_pos
    rw [← hl, hpeig, hr]
  exact ⟨hR_eq, hpeig, hdvd_start, hdvd_exit, hdrift⟩

/-- **UNIVERSAL GLOBAL `v₀`-RUN PRODUCT `(2, q)`-ADIC EIGENFUNCTION CONSERVATION THEOREM (`∀ q, c` Odd, `∀ v₀ ≥ 1`, `∀ k ≥ 1`, BOTH `q x + c` & `q x - c`)**:
On EVERY `k`-step `q x ± c` cycle (`x k = x 0`) not identically constant at `v₀` (`∃ i < k, v i ≠ v₀`):
- Let `A j := |(2 ^ v₀ - q) * x j ∓ c|`, `N := #{j < k : v j = v₀}`, `R := #{j < k : v_{j-1} ≠ v₀ ∧ v_j = v₀}`
  (number of maximal `v₀`-runs), `P_start := ∏_{start} A j`, and `P_exit := ∏_{exit} A j`.
Then:
1. `R = #{j < k : v_{j-1} = v₀ ∧ v_j ≠ v₀}`,
2. **Exact Global Product Eigenfunction Identity**: **`q ^ N * P_start = 2 ^ (v₀ * N) * P_exit`**,
3. **Simultaneous Boosted Global `(2, q)`-Adic Divisibilities**:
   **`2 ^ (v₀ * N + R) ∣ P_start`** AND **`2 ^ R * q ^ N ∣ P_exit`**,
4. **Exact Global Product `2`-Adic Valuation Drift**: **`twoVal P_start = v₀ * N + twoVal P_exit`**! -/
theorem universal_global_v0_run_product_eigenfunction_conservation :
    (∀ {q c k v₀ : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → 1 ≤ v₀ →
      CyclePlusChain q c x v k → x k = x 0 → (∃ i < k, v i ≠ v₀) →
      let A : ℕ → ℕ := fun j => (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) - (c : ℤ)).natAbs
      let isStart : ℕ → Bool := fun j => !(v ((j + k - 1) % k) == v₀) && (v j == v₀)
      let isExit : ℕ → Bool := fun j => (v ((j + k - 1) % k) == v₀) && !(v j == v₀)
      let N := countFilt (fun j => v j == v₀) k
      let R := countFilt isStart k
      let P_start := prodFilt isStart A k
      let P_exit := prodFilt isExit A k
      R = countFilt isExit k ∧
      q ^ N * P_start = 2 ^ (v₀ * N) * P_exit ∧
      2 ^ (v₀ * N + R) ∣ P_start ∧
      2 ^ R * q ^ N ∣ P_exit ∧
      twoVal P_start = v₀ * N + twoVal P_exit) ∧
    (∀ {q c k v₀ : ℕ} {x v : ℕ → ℕ},
      3 ≤ q → q % 2 = 1 → c % 2 = 1 → 1 ≤ k → 1 ≤ v₀ →
      CycleMinusChain q c x v k → x k = x 0 → (∃ i < k, v i ≠ v₀) →
      let A : ℕ → ℕ := fun j => (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) + (c : ℤ)).natAbs
      let isStart : ℕ → Bool := fun j => !(v ((j + k - 1) % k) == v₀) && (v j == v₀)
      let isExit : ℕ → Bool := fun j => (v ((j + k - 1) % k) == v₀) && !(v j == v₀)
      let N := countFilt (fun j => v j == v₀) k
      let R := countFilt isStart k
      let P_start := prodFilt isStart A k
      let P_exit := prodFilt isExit A k
      R = countFilt isExit k ∧
      q ^ N * P_start = 2 ^ (v₀ * N) * P_exit ∧
      2 ^ (v₀ * N + R) ∣ P_start ∧
      2 ^ R * q ^ N ∣ P_exit ∧
      twoVal P_start = v₀ * N + twoVal P_exit) := by
  have heven_A : ∀ {q c v₀ y : ℕ}, q % 2 = 1 → c % 2 = 1 → 1 ≤ v₀ → y % 2 = 1 →
      2 ∣ (((2 : ℤ) ^ v₀ - (q : ℤ)) * (y : ℤ) - (c : ℤ)).natAbs ∧
      2 ∣ (((2 : ℤ) ^ v₀ - (q : ℤ)) * (y : ℤ) + (c : ℤ)).natAbs := by
    intro q c v₀ y hqodd hcodd hv₀ hyodd
    have h2ev : ((2 : ℤ) ^ v₀) % 2 = 0 := by exact_mod_cast two_pow_even_of_pos hv₀
    have hq_z : (q : ℤ) % 2 = 1 := by exact_mod_cast hqodd
    have hc_z : (c : ℤ) % 2 = 1 := by exact_mod_cast hcodd
    have hy_z : (y : ℤ) % 2 = 1 := by exact_mod_cast hyodd
    have hmul : (((2 : ℤ) ^ v₀ - (q : ℤ)) * (y : ℤ)) % 2 = 1 := by
      rw [Int.mul_emod, Int.sub_emod, h2ev, hq_z, hy_z]; decide
    have hmod_dvd : ∀ Z : ℤ, Z % 2 = 0 → 2 ∣ Z.natAbs := by
      intro Z hZ
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, Z = 2 * m := ⟨Z / 2, by omega⟩
      exact ⟨m.natAbs, by rw [Int.natAbs_mul]; norm_num⟩
    exact ⟨hmod_dvd _ (by omega), hmod_dvd _ (by omega)⟩
  refine ⟨?_, ?_⟩
  · intro q c k v₀ x v hq hqodd hcodd hk hv₀ hch hcyc hne_const
    have hnf := non_constant_implies_all_nonfixed_plus hq hqodd hcodd hk hv₀ hch hcyc hne_const
    apply global_product_conservation_core hqodd hk
    · intro j hj; exact Nat.pos_of_ne_zero (hnf j hj)
    · intro j hj; exact (heven_A hqodd hcodd hv₀ (hch.1 j (le_of_lt hj)).2).1
    · intro j hj hvj
      have hunw := unwrap_cyclic_plus_chain_loc (s := j) (M := 1) hk hch hcyc
      have hst := (hunw.2 0 (by decide)).2
      have hy'_odd := (hunw.1 1 le_rfl).2
      have hid := ((one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd).1 hst).1
      have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
      have hN0 : cycNum q (rotSeq (fun _ => v₀) 1 (0 % 1)) 1 = 1 := by simp [cycNum, qShiftSum]
      dsimp only at hid; rw [hS, hN0, pow_one, mul_one, Nat.add_zero, Nat.mod_eq_of_lt hj, hvj] at hid
      have hid' : (q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) - (c : ℤ)) =
          (2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + 1) % k) : ℤ) - (c : ℤ)) := by
        rw [hid]; ring
      have := congrArg Int.natAbs hid'
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at this; simpa using this
  · intro q c k v₀ x v hq hqodd hcodd hk hv₀ hch hcyc hne_const
    have hnf := non_constant_implies_all_nonfixed_minus hq hqodd hcodd hk hv₀ hch hcyc hne_const
    apply global_product_conservation_core hqodd hk
    · intro j hj; exact Nat.pos_of_ne_zero (hnf j hj)
    · intro j hj; exact (heven_A hqodd hcodd hv₀ (hch.1 j (le_of_lt hj)).2).2
    · intro j hj hvj
      have hunw := unwrap_cyclic_minus_chain_loc (s := j) (M := 1) hk hch hcyc
      have hlt := (hunw.2 0 (by decide)).2.1
      have hst := (hunw.2 0 (by decide)).2.2
      have hy'_odd := (hunw.1 1 le_rfl).2
      have hid := ((one_step_block_shift_comparison (L₀ := 1) (i := 0) (w := fun _ => v₀)
        hq hqodd hcodd le_rfl (fun _ _ => hv₀) hy'_odd).2 hlt hst).1
      have hS : qShiftSum (fun _ => v₀) 1 = v₀ := by simp [qShiftSum]
      have hN0 : cycNum q (rotSeq (fun _ => v₀) 1 (0 % 1)) 1 = 1 := by simp [cycNum, qShiftSum]
      dsimp only at hid; rw [hS, hN0, pow_one, mul_one, Nat.add_zero, Nat.mod_eq_of_lt hj, hvj] at hid
      have hid' : (q : ℤ) * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x j : ℤ) + (c : ℤ)) =
          (2 : ℤ) ^ v₀ * (((2 : ℤ) ^ v₀ - (q : ℤ)) * (x ((j + 1) % k) : ℤ) + (c : ℤ)) := by
        rw [hid]; ring
      have := congrArg Int.natAbs hid'
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at this; simpa using this

end GlobalValuationJumpAndProductConservation

/-! ## §5. Mandatory Triple Falsification (`3x - 1`, ALL 3 Genuine `5x + 1` Cycles, & `ℤ_{(2)}` Rational / Affine Cycles) -/

section TripleFalsification

/-- **TRIPLE FALSIFICATION 1 — `3x - 1` (`{5, 7}` & `{17..91}` MULTI-RUN `R = 2` PRODUCT CONSERVATION)**:
- On `{5, 7}` (`v = (1, 2)`): exact inverse decoder `(twoVal 4 - 1)/1 = 1`, `(twoVal 8 - 1)/2 = 1`,
  razor-edge `2 ^ (2 + 1) < 3 ^ 2`, global jump conservation `twoVal (5 - 1) = 1 * 1 + 1`.
- On `{17, 25, 37, 55, 41, 61, 91}` (`v = (1, 1, 1, 2, 1, 1, 4)`, `N₁ = 5`, **`R₁ = 2` MAXIMAL `v₀ = 1` RUNS**!):
  * Run 1 (`17 → 55`, `r = 3`): `twoVal 16 = 4`, `(4 - 1) / 1 = 3`; Run 2 (`41 → 91`, `r = 2`): `twoVal 40 = 3`, `(3 - 1) / 1 = 2`,
  * Global jump conservation (`v₀ = 1`): `twoVal 40 + twoVal 16 = 5 + (1 + 1)`,
  * **Exact `R = 2` Global Product Eigenfunction Law**:
    `3 ^ 5 * ((17 - 1) * (41 - 1)) = 2 ^ 5 * ((55 - 1) * (91 - 1))`,
    `2 ^ (5 + 2) ∣ ((17 - 1) * (41 - 1))`, `2 ^ 2 * 3 ^ 5 ∣ ((55 - 1) * (91 - 1))`,
    `twoVal ((17 - 1) * (41 - 1)) = 5 + twoVal ((55 - 1) * (91 - 1))`! -/
theorem falsification_three_x_minus_one_multi_run_decoder_and_global_product :
    syracuseMinusIter 2 5 = 5 ∧
    (twoVal (5 - 1) = 1 * 1 + min 1 2 ∧ (twoVal (5 - 1) - 1) / 1 = 1 ∧
      twoVal (7 + 1) = 2 * 1 + min 2 1 ∧ (twoVal (7 + 1) - 1) / 2 = 1 ∧ 2 ^ (2 + 1) < 3 ^ 2) ∧
    syracuseMinusIter 7 17 = 17 ∧
    (twoVal (17 - 1) = 1 * 3 + 1 ∧ twoVal (41 - 1) = 1 * 2 + 1 ∧
      twoVal (41 - 1) + twoVal (17 - 1) = 1 * 5 + (min 1 2 + min 1 4) ∧
      3 ^ 5 * ((17 - 1) * (41 - 1)) = 2 ^ 5 * ((55 - 1) * (91 - 1)) ∧
      2 ^ (5 + 2) ∣ ((17 - 1) * (41 - 1)) ∧
      2 ^ 2 * 3 ^ 5 ∣ ((55 - 1) * (91 - 1)) ∧
      twoVal ((17 - 1) * (41 - 1)) = 5 + twoVal ((55 - 1) * (91 - 1))) := by
  decide

/-- **TRIPLE FALSIFICATION 2 — ALL 3 GENUINE `5x + 1` CYCLES (`L₀ = 1` & `L₀ = 2` FIRST-DIVERGENCE + GLOBAL LAWS)**:
- `{1, 3}` (`v = (1, 4)`): `twoVal (3 * 1 + 1) = 2 = 1 * 1 + min 1 4`, global `5 ^ 1 * 4 = 2 ^ 1 * 10`.
- `{13, 33, 83}` (`v = (1, 1, 5)`): `twoVal (3 * 13 + 1) = 3 = 1 * 2 + min 1 5`, global `5 ^ 2 * 40 = 2 ^ 2 * 250`.
- `{17, 43, 27}` (`v = (1, 3, 3)`):
  * `v₀ = 3, r = 2` (`43 → 27 → 17`, exiting at `v = 1`): `twoVal (3 * 43 - 1) = 7 = 3 * 2 + min 3 1`,
    EXACT inverse decoder `(7 - 1) / 3 = 2` AND `(7 - 1) % 3 + 1 = 1 = v_e` (recovers BOTH `r = 2` AND `v_e = 1`!),
    global product `5 ^ 2 * 128 = 2 ^ 6 * 50`, `2 ^ (6 + 1) ∣ 128`, `2 ^ 1 * 5 ^ 2 ∣ 50`,
  * **`L₀ = 2` block `w = (1, 3)` (`S₀ = 4, N₀ = 7, Δ = -9`) starting at `17`**:
    matches `t = 2` steps `(1, 3)` and first diverges at `v_2 = 3 ≠ 1 = w_0` ⇒
    `twoVal (9 * 17 + 7) = 5 = 4 * 1 + 0 + min 1 3`! -/
theorem falsification_five_x_plus_one_first_divergence_decoder_and_L2_block :
    syracuseFiveIter 2 1 = 1 ∧
    (twoVal (3 * 1 + 1) = 1 * 1 + min 1 4 ∧ 5 ^ 1 * (3 * 1 + 1) = 2 ^ 1 * (3 * 3 + 1)) ∧
    syracuseFiveIter 3 13 = 13 ∧
    (twoVal (3 * 13 + 1) = 1 * 2 + min 1 5 ∧ 5 ^ 2 * (3 * 13 + 1) = 2 ^ 2 * (3 * 83 + 1)) ∧
    syracuseFiveIter 3 17 = 17 ∧
    (twoVal (3 * 43 - 1) = 3 * 2 + min 3 1 ∧
      (twoVal (3 * 43 - 1) - 1) / 3 = 2 ∧ (twoVal (3 * 43 - 1) - 1) % 3 + 1 = 1 ∧
      5 ^ 2 * (3 * 43 - 1) = 2 ^ (3 * 2) * (3 * 17 - 1) ∧
      2 ^ (3 * 2 + 1) ∣ (3 * 43 - 1) ∧ 2 ^ 1 * 5 ^ 2 ∣ (3 * 17 - 1) ∧
      twoVal (9 * 17 + 7) = 4 * 1 + 0 + min 1 3) := by
  decide

/-- **TRIPLE FALSIFICATION 3 — `ℤ_{(2)}` `3x + 269` `v = (2, 2, 3, 1, 1)` BREAKING EXIT-`v ≥ 3` `2 * 2 ^ (k + r) < 3 ^ k` + `L₀ = 2` FIRST-DIVERGENCE**:
1. **`3x + 269` `v = (2, 2, 3, 1, 1)` `{973, 797, 665, 283, 559}` (`k = 5, r = 2` of `v₀ = 2` exiting to `v_e = 3`)**:
   - Exact first-divergence valuation `twoVal (973 - 269) = 6 = 2 * 2 + min 2 3` (EVEN!),
   - Exit valuation `twoVal (665 - 269) = 2 = min 2 3`, inverse decoder `(6 - 1) / 2 = 2` & `(6 - 1) % 2 + 1 = 2`,
   - Exact global product `3 ^ 2 * (973 - 269) = 2 ^ 4 * (665 - 269)`,
   - **STRICTLY BREAKS** the integral `c = 1` exit-`v ≥ 3` ceiling `2 * 2 ^ (k + r) < 3 ^ k` (`2 * 2 ^ 7 = 256 > 243 = 3 ^ 5`)
     AND `4 * 4 ^ (k + r) < 9 ^ k` (`65536 > 59049`)!
2. **`3x + 269` `v = (1, 3, 1, 3, 1)` `{631, 1081, 439, 793, 331}` with `L₀ = 2` block `w = (1, 3)` (`S₀ = 4, N₀ = 5, Δ = 7`)**:
   - Matches `t = 5` steps `(1, 3, 1, 3, 1)` (`t / 2 = 2`, `t % 2 = 1`), first diverges at `t = 5` (`v_0 = 1 ≠ 3 = w_1`) ⇒
     `twoVal (7 * 631 - 5 * 269) = 10 = 4 * 2 + 1 + min 3 1`! -/
theorem falsification_z2_rational_exit_v3_break_and_L2_first_divergence :
    (2 ^ 2 * 797 = 3 * 973 + 269 ∧ 2 ^ 2 * 665 = 3 * 797 + 269 ∧
      2 ^ 3 * 283 = 3 * 665 + 269 ∧ 2 ^ 1 * 559 = 3 * 283 + 269 ∧ 2 ^ 1 * 973 = 3 * 559 + 269 ∧
      twoVal (973 - 269) = 2 * 2 + min 2 3 ∧ twoVal (665 - 269) = min 2 3 ∧
      (twoVal (973 - 269) - 1) / 2 = 2 ∧ (twoVal (973 - 269) - 1) % 2 + 1 = 2 ∧
      3 ^ 2 * (973 - 269) = 2 ^ (2 * 2) * (665 - 269) ∧
      3 ^ 5 < 2 * 2 ^ (5 + 2) ∧ 9 ^ 5 < 4 * 4 ^ (5 + 2)) ∧
    (2 ^ 1 * 1081 = 3 * 631 + 269 ∧ 2 ^ 3 * 439 = 3 * 1081 + 269 ∧
      2 ^ 1 * 793 = 3 * 439 + 269 ∧ 2 ^ 3 * 331 = 3 * 793 + 269 ∧ 2 ^ 1 * 631 = 3 * 331 + 269 ∧
      twoVal (7 * 631 - 5 * 269) = 4 * (5 / 2) + 1 + min 3 1) := by
  decide

end TripleFalsification

end UniversalMaximalRunFirstDivergenceAndProductConservation

end
