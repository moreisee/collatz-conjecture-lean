module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 30: Unconditional `log₂(9/4) ≈ 1.170 k` Trailing-Zero Entropy Theorem (`4^k · 2^{v₂(x-1)} < 4·9^k`) + Dual `3x - 1` Sharp Razor-Edge Bound + Complete Universal All-Odd-`q` (`∀ q ≥ 3` Odd, `∀ k ≥ 1`) `q x ± 1` Run-Entropy, Fermat-`q` Trailing-Ones, & Zero-Baker Magnitude Theory

This 100% pure-theory, BST-free standalone module proves two major pure-`ℕ/ℤ` breakthroughs
(ZERO valley sieves, ZERO `2^{71}`, ZERO Baker/Rhin/PNT, ZERO `Real.log`, ZERO odd-integer census):

1. **Unconditional `log₂(9/4) ≈ 1.170 k` Trailing-Zero Entropy Theorem for ALL Nontrivial `3x + 1`
   Cycles (`§1`, `∀ k ≥ 1`)**:
   - **Breaking `2k` by `41.5%` down to `log₂(9/4) · k` (`collatz_cycle_trailing_zeros_nine_fourths_entropy`)**:
     In EVERY nontrivial positive odd `k`-step `3x + 1` cycle (`k ≥ 1`, `x_k = x_0`, `x_j > 1`),
     EVERY node `x_j` satisfies:
     * `4 ^ k * 2 ^ twoVal (x_j - 1) < 4 * 9 ^ k` (`v₂(x_j - 1) < k log₂(9/4) + 2 ≈ 1.170 k + 2`),
     * **Even-parity zero-constant bound**: `2 ∣ twoVal (x_j - 1) → 4 ^ k * 2 ^ twoVal (x_j - 1) < 9 ^ k`
       (`v₂(x_j - 1) < k log₂(9/4)`!),
     * `twoVal (x_j - 1) ≤ 2 * k - 1` (`∀ k ≥ 1`).
   - **Exact Dual `3x - 1` Trailing-Ones `log₂(9/4)` Theorem (`collatz_minus_cycle_trailing_ones_nine_fourths_entropy`)**:
     In EVERY positive odd `k`-step `3x - 1` cycle (`k ≥ 1`), EVERY node `x_j` satisfies the EVEN
     SHARPER bound **`4 ^ k * 2 ^ twoVal (x_j + 1) < 2 * 9 ^ k`** (and `< 9 ^ k` when even!) —
     attained at the **EXACT RAZOR EDGE** by `7 = 2^3 - 1` in `{5, 7}` (`k = 2`: `a = 3` gives
     `2^{k + ⌊a/2⌋} = 8 < 9 = 3^k`, while `a = 4` is killed since `4^2 · 2^4 = 256 ≥ 81 = 9^2`!)!

2. **Complete Universal All-Odd-`q` (`∀ q ≥ 3` Odd, `∀ k ≥ 1`) `q x ± 1` Run-Entropy, Fermat-`q`
   Trailing-Ones, & Zero-Baker Magnitude Dichotomy (`§2`)**:
   - **`all_odd_q_plus_cycle_one_run_pow2_lt_qpowk`**: Every `1`-run `r` anywhere in ANY positive odd
     `k`-step `q x + 1` cycle satisfies **`2 ^ r < q ^ k`** (`r ≤ ⌊k log₂ q⌋`).
   - **`all_odd_q_plus_cycle_zero_run_pow2_lt_qsucc_powk`**: Every internal `0`-run `z` in ANY
     positive odd `k`-step `q x + 1` cycle satisfies **`2 ^ z < (q + 1) ^ k`** (generalizing
     `z ≤ 2k - 1` at `q = 3` to ALL odd `q ≥ 3`!).
   - **`all_odd_q_minus_cycle_zero_run_pow2_lt_qpowk`**: Dual `q x - 1` law: every internal `0`-run
     `z` satisfies **`2 ^ z < q ^ k`**.
   - **`all_odd_q_plus_cycle_zero_baker_magnitude`**: Exact all-`q` telescoping identity
     `(q - 2) * C_j ≤ 2^{V_j - j} (q^j - 2^j)` proving unconditionally
     **`(q - 2) * 2 ^ k * x_j < 2 * q ^ (2 * k)`**!
   - **`fermat_q_trailing_ones_le_sk`**: For EVERY Fermat-type `q = 2^s + 1` (`s ≥ 1`: `3, 5, 9, 17, ...`)
     and EVERY positive odd `k`-step `q x + 1` cycle (`k ≥ 1`), **`twoVal (x_j + 1) ≤ s * k`**!

3. **Mandatory Double + Multi-`q` Falsification (`§3`)**:
   - `3x - 1` cycles `{5, 7}` (`7 = 2^3 - 1` hitting the exact `8 < 9` razor edge!) & `{17..91}`,
   - **ALL THREE genuine positive integral `5x + 1` cycles** (`{1, 3}` [`k = 2`], `{13, 33, 83}` [`k = 3`],
     `{17, 43, 27}` [`k = 3`]) verifying every all-odd-`q` theorem (`2^r < 5^k`, `2^z < 6^k`,
     `twoVal (x + 1) ≤ 2k`, `3 · 2^k · x < 2 · 25^k`),
   - Primitive positive `ℤ_{(2)}` rational `3x + 1` cycles (`5/7`, `1/5`, `19/23`).
-/

@[expose] public section

namespace UniversalNineFourthsAndAllOddQEntropy

/-! ## §0. Self-Contained `twoVal`, `stripTwos`, `bitLen`, & Generalized `q x ± 1` Chains -/

section Primitives

def twoValAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + twoValAux fuel (n / 2) else 0

def twoVal (n : ℕ) : ℕ := twoValAux n n

def stripTwosAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwosAux fuel (n / 2) else n

def stripTwos (n : ℕ) : ℕ := stripTwosAux n n

private theorem twoValAux_mul_stripTwosAux :
    ∀ (f n : ℕ), 0 < n → n ≤ f →
      2 ^ twoValAux f n * stripTwosAux f n = n ∧ stripTwosAux f n % 2 = 1 := by
  intro f; induction f with
  | zero => intro n hn hle; omega
  | succ f ih =>
    intro n hn hle
    simp only [twoValAux, stripTwosAux]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      obtain ⟨hpm, hso⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨?_, hso⟩
      rw [pow_add, pow_one, mul_assoc, hpm]; omega
    · simp only [hev, ↓reduceIte]
      exact ⟨by simp, by omega⟩

theorem twoVal_mul_stripTwos {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * stripTwos n = n ∧ stripTwos n % 2 = 1 :=
  twoValAux_mul_stripTwosAux n n hn le_rfl

theorem twoVal_unique {n e m : ℕ} (hm : m % 2 = 1) (heq : 2 ^ e * m = n) :
    twoVal n = e ∧ stripTwos n = m := by
  have hmpos : 0 < m := by omega
  have hnpos : 0 < n := by rw [← heq]; exact Nat.mul_pos (Nat.pow_pos (by decide)) hmpos
  obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos hnpos
  have hpm' : 2 ^ twoVal n * stripTwos n = 2 ^ e * m := hpm.trans heq.symm
  have he_eq : twoVal n = e := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show twoVal n + 1 ≤ e by omega)
      have h1 : stripTwos n = 2 ^ (1 + d) * m := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := 2) (n := twoVal n) (by decide))
        rw [hpm', hd, show twoVal n + 1 + d = twoVal n + (1 + d) by omega, pow_add, mul_assoc]
      rw [show 1 + d = d + 1 by omega, pow_succ', mul_assoc] at h1; omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show e + 1 ≤ twoVal n by omega)
      have h1 : m = 2 ^ (1 + d) * stripTwos n := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := 2) (n := e) (by decide))
        rw [← hpm', hd, show e + 1 + d = e + (1 + d) by omega, pow_add, mul_assoc]
      rw [show 1 + d = d + 1 by omega, pow_succ', mul_assoc] at h1; omega
  rw [he_eq] at hpm'
  exact ⟨he_eq, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hpm'⟩

def bitLenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + bitLenAux fuel (n / 2)

def bitLen (n : ℕ) : ℕ := bitLenAux n n

private theorem bitLenAux_zero (f : ℕ) : bitLenAux f 0 = 0 := by
  cases f <;> simp [bitLenAux]

private theorem bitLenAux_eq : ∀ {f₁ f₂ n : ℕ}, n ≤ f₁ → n ≤ f₂ → bitLenAux f₁ n = bitLenAux f₂ n := by
  intro f₁; induction f₁ with
  | zero => intro f₂ n h1 _; have : n = 0 := by omega
            subst this; exact (bitLenAux_zero f₂).symm
  | succ f₁ ih =>
    intro f₂ n h1 h2
    cases f₂ with
    | zero => have : n = 0 := by omega
              subst this; exact bitLenAux_zero (f₁ + 1)
    | succ f₂ =>
      simp only [bitLenAux]
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]
      · simp only [hn, ↓reduceIte]; exact congrArg (1 + ·) (ih (by omega) (by omega))

theorem bitLen_zero : bitLen 0 = 0 := rfl

theorem bitLen_pos_rec {n : ℕ} (hn : 0 < n) : bitLen n = 1 + bitLen (n / 2) := by
  unfold bitLen
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = f + 1 by omega]
  simp only [bitLenAux, show f + 1 ≠ 0 by omega, ↓reduceIte]
  exact congrArg (1 + ·) (bitLenAux_eq (by omega) le_rfl)

theorem bitLen_bounds : ∀ {n : ℕ}, 0 < n →
    1 ≤ bitLen n ∧ 2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ bitLen n := by
  have hall : ∀ (m n : ℕ), n ≤ m → 0 < n → 1 ≤ bitLen n ∧ 2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ bitLen n := by
    intro m; induction m with
    | zero => intro n hle hn; omega
    | succ m ih =>
      intro n hle hn
      rw [bitLen_pos_rec hn]
      by_cases hq : n / 2 = 0
      · rw [hq, bitLen_zero]; simp; omega
      · obtain ⟨hb1, hlo, hhi⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨by omega, ?_, ?_⟩
        · have hexp : 1 + bitLen (n / 2) - 1 = (bitLen (n / 2) - 1) + 1 := by omega
          rw [hexp, pow_succ']; omega
        · rw [show 1 + bitLen (n / 2) = bitLen (n / 2) + 1 by omega, pow_succ']; omega
  intro n hn; exact hall n n le_rfl hn

/-- Positive odd `k`-step `q x + 1` Syracuse chain over `ℕ` (`2^{v_j} x_{j+1} = q x_j + 1`). -/
def PosQSyrChain (q : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ j ≤ k, 0 < x j ∧ x j % 2 = 1) ∧
  (∀ j < k, 1 ≤ v j ∧ 2 ^ v j * x (j + 1) = q * x j + 1)

/-- Positive odd `k`-step `q x - 1` Syracuse chain over `ℕ` (`2^{v_j} x_{j+1} = q x_j - 1`). -/
def PosQSyrMinusChain (q : ℕ) (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ j ≤ k, 0 < x j ∧ x j % 2 = 1) ∧
  (∀ j < k, 1 ≤ v j ∧ 2 ^ v j * x (j + 1) = q * x j - 1)

private theorem posQSyrChain_rotate {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 2 ≤ k) (hjlt : j < k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0) :
    let y : ℕ → ℕ := fun i => x ((j + i) % k)
    let u : ℕ → ℕ := fun i => v ((j + i) % k)
    PosQSyrChain q y u k ∧ y k = y 0 ∧ x ((j + 0) % k) = x j := by
  have hk1 : 1 ≤ k := by omega
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i _; exact hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ hk1))
  · intro i hik
    have hlt_m : (j + i) % k < k := Nat.mod_lt _ hk1
    obtain ⟨hv1, hstep⟩ := hchain.2 ((j + i) % k) hlt_m
    refine ⟨hv1, ?_⟩
    have hnext : x ((j + (i + 1)) % k) = x ((j + i) % k + 1) := by
      have h1 : j + (i + 1) = (j + i) + 1 := by omega
      by_cases hwrap : (j + i) % k + 1 = k
      · have hmod0 : (j + (i + 1)) % k = 0 := by
          rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), hwrap, Nat.mod_self]
        rw [hmod0, hwrap, hcyc]
      · have hlt2 : (j + i) % k + 1 < k := by omega
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt hlt2]
    dsimp only; rw [hnext]; exact hstep
  · rw [Nat.add_mod_right, add_zero]
  · rw [add_zero, Nat.mod_eq_of_lt hjlt]

private theorem posQSyrMinusChain_rotate {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 2 ≤ k) (hjlt : j < k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0) :
    let y : ℕ → ℕ := fun i => x ((j + i) % k)
    let u : ℕ → ℕ := fun i => v ((j + i) % k)
    PosQSyrMinusChain q y u k ∧ y k = y 0 ∧ x ((j + 0) % k) = x j := by
  have hk1 : 1 ≤ k := by omega
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i _; exact hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ hk1))
  · intro i hik
    have hlt_m : (j + i) % k < k := Nat.mod_lt _ hk1
    obtain ⟨hv1, hstep⟩ := hchain.2 ((j + i) % k) hlt_m
    refine ⟨hv1, ?_⟩
    have hnext : x ((j + (i + 1)) % k) = x ((j + i) % k + 1) := by
      have h1 : j + (i + 1) = (j + i) + 1 := by omega
      by_cases hwrap : (j + i) % k + 1 = k
      · have hmod0 : (j + (i + 1)) % k = 0 := by
          rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), hwrap, Nat.mod_self]
        rw [hmod0, hwrap, hcyc]
      · have hlt2 : (j + i) % k + 1 < k := by omega
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt hlt2]
    dsimp only; rw [hnext]; exact hstep
  · rw [Nat.add_mod_right, add_zero]
  · rw [add_zero, Nat.mod_eq_of_lt hjlt]

end Primitives

/-! ## §1. Unconditional `log₂(9/4) ≈ 1.170 k` Trailing-Zero Entropy for `3x + 1` & Dual `3x - 1` Sharp Bound -/

section NineFourthsTrailingEntropy

/-- Pure `ℕ` upper telescoping bound along any `r`-step `3x + 1` chain:
`2^r * x (m + r) ≤ 3^r * x m + (3^r - 2^r)`. -/
private theorem syr_plus_step_upper {k : ℕ} {x v : ℕ → ℕ} (hchain : PosQSyrChain 3 x v k) :
    ∀ m r, m + r ≤ k →
      2 ^ r * x (m + r) ≤ 3 ^ r * x m + (3 ^ r - 2 ^ r) := by
  intro m r; induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hmr
    have hprev := ih (by omega)
    obtain ⟨hv1, hstep⟩ := hchain.2 (m + r) (by omega)
    have h2le : 2 ≤ 2 ^ v (m + r) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
    have hstep2 : 2 * x (m + r + 1) ≤ 3 * x (m + r) + 1 := by
      have := Nat.mul_le_mul_right (x (m + r + 1)) h2le; omega
    have h2le3 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
    have h2le3' : 2 ^ (r + 1) ≤ 3 ^ (r + 1) := Nat.pow_le_pow_left (by decide) (r + 1)
    have hmul : 2 ^ (r + 1) * x (m + (r + 1)) ≤ 3 * (2 ^ r * x (m + r)) + 2 ^ r := by
      rw [show m + (r + 1) = m + r + 1 by omega, pow_succ, mul_assoc]
      have := Nat.mul_le_mul_left (2 ^ r) hstep2
      have hcomm : 2 ^ r * (3 * x (m + r) + 1) = 3 * (2 ^ r * x (m + r)) + 2 ^ r := by ring
      omega
    have hmul3 := Nat.mul_le_mul_left 3 hprev
    have hident : 3 * (3 ^ r * x m + (3 ^ r - 2 ^ r)) + 2 ^ r = 3 ^ (r + 1) * x m + (3 ^ (r + 1) - 2 ^ (r + 1)) := by
      zify [h2le3, h2le3']; rw [pow_succ', pow_succ']; ring
    omega

/-- Pure `ℕ` strict upper telescoping bound along any `r`-step `3x - 1` chain (`r ≥ 1`):
`2^r * x (m + r) < 3^r * x m` (ZERO additive constant because `- 1` subtracts!). -/
private theorem syr_minus_step_upper {k : ℕ} {x v : ℕ → ℕ} (hchain : PosQSyrMinusChain 3 x v k) :
    ∀ m r, 1 ≤ r → m + r ≤ k →
      2 ^ r * x (m + r) < 3 ^ r * x m := by
  intro m r; induction r with
  | zero => intro h0 _; omega
  | succ r ih =>
    intro _ hmr
    obtain ⟨hv1, hstep⟩ := hchain.2 (m + r) (by omega)
    have h2le : 2 ≤ 2 ^ v (m + r) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
    have hstep2 : 2 * x (m + r + 1) ≤ 3 * x (m + r) - 1 := by
      have := Nat.mul_le_mul_right (x (m + r + 1)) h2le; omega
    have hpos : 0 < x (m + r) := (hchain.1 (m + r) (by omega)).1
    have hstrict : 2 * x (m + r + 1) < 3 * x (m + r) := by omega
    cases r with
    | zero => simpa using hstrict
    | succ r' =>
      have hprev := ih (by omega) (by omega)
      calc 2 ^ (r' + 1 + 1) * x (m + (r' + 1 + 1))
          = 2 ^ (r' + 1) * (2 * x (m + (r' + 1) + 1)) := by
              rw [show m + (r' + 1 + 1) = m + (r' + 1) + 1 by omega, pow_succ]; ring
        _ < 2 ^ (r' + 1) * (3 * x (m + (r' + 1))) :=
              Nat.mul_lt_mul_of_pos_left hstrict (Nat.pow_pos (by decide))
        _ = 3 * (2 ^ (r' + 1) * x (m + (r' + 1))) := by ring
        _ < 3 * (3 ^ (r' + 1) * x m) := Nat.mul_lt_mul_of_pos_left hprev (by decide)
        _ = 3 ^ (r' + 1 + 1) * x m := by rw [pow_succ']; ring

/-- Helper: running `t` initial `v = 2` steps from `x 0 = 1 + 2^a * B₀` whenever `2 * t < a`. -/
private theorem syr_plus_initial_v2_steps {k a B₀ : ℕ} {x v : ℕ → ℕ}
    (hchain : PosQSyrChain 3 x v k) (hx0 : x 0 = 1 + 2 ^ a * B₀) :
    ∀ j, j ≤ k → 2 * j < a → x j = 1 + 2 ^ (a - 2 * j) * (3 ^ j * B₀) := by
  intro j; induction j with
  | zero => intro _ _; simpa using hx0
  | succ j ih =>
    intro hjk h2j
    have hxj := ih (by omega) (by omega)
    obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
    have hx_next_odd := (hchain.1 (j + 1) hjk).2
    set target := 1 + 2 ^ (a - 2 * (j + 1)) * (3 ^ (j + 1) * B₀)
    have htarget_odd : target % 2 = 1 := by
      dsimp only [target]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a - 2 * (j + 1) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have h3x1 : 3 * x j + 1 = 2 ^ 2 * target := by
      have hexp : 2 ^ 2 * 2 ^ (a - 2 * (j + 1)) = 2 ^ (a - 2 * j) := by rw [← pow_add]; congr 1; omega
      dsimp only [target]
      calc 3 * x j + 1 = 4 + 2 ^ (a - 2 * j) * (3 * (3 ^ j * B₀)) := by rw [hxj]; ring
        _ = 4 + (2 ^ 2 * 2 ^ (a - 2 * (j + 1))) * (3 ^ (j + 1) * B₀) := by rw [hexp, pow_succ']; ring
        _ = 2 ^ 2 * (1 + 2 ^ (a - 2 * (j + 1)) * (3 ^ (j + 1) * B₀)) := by ring
    rw [h3x1] at hx_step
    have h1 := twoVal_unique hx_next_odd hx_step
    have h2 := twoVal_unique htarget_odd (rfl : 2 ^ 2 * target = 2 ^ 2 * target)
    rw [← h1.2, h2.2]

/-- **UNCONDITIONAL `log₂(9/4) ≈ 1.170 k` TRAILING-ZERO ENTROPY THEOREM FOR ALL NONTRIVIAL `3x + 1` CYCLES (`∀ k ≥ 1`)**:
For EVERY nontrivial positive odd `k`-step `3x + 1` cycle (`k ≥ 1`, `x k = x 0`, `∀ j ≤ k, 1 < x j`)
and EVERY node `x j` (`j ≤ k`):
1. **`twoVal (x j - 1) ≤ 2 * k - 1`**,
2. **Even-parity zero-constant bound**: `twoVal (x j - 1) % 2 = 0 → 4 ^ k * 2 ^ twoVal (x j - 1) < 9 ^ k`,
3. **General `log₂(9/4)` bound**: **`4 ^ k * 2 ^ twoVal (x j - 1) < 4 * 9 ^ k`**!
(Beats Wave 28's `2k - 1` by `41.5%` asymptotically — `1.170 k` vs `2 k` — ZERO Baker/Rhin/PNT/log!) -/
theorem collatz_cycle_trailing_zeros_nine_fourths_entropy {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0)
    (hnontriv : ∀ j ≤ k, 1 < x j) :
    ∀ j ≤ k,
      twoVal (x j - 1) ≤ 2 * k - 1 ∧
      (twoVal (x j - 1) % 2 = 0 → 4 ^ k * 2 ^ twoVal (x j - 1) < 9 ^ k) ∧
      4 ^ k * 2 ^ twoVal (x j - 1) < 4 * 9 ^ k := by
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrChain 3 y u k → y k = y 0 → 1 < y 0 →
      twoVal (y 0 - 1) ≤ 2 * k - 1 ∧
      (twoVal (y 0 - 1) % 2 = 0 → 4 ^ k * 2 ^ twoVal (y 0 - 1) < 9 ^ k) ∧
      4 ^ k * 2 ^ twoVal (y 0 - 1) < 4 * 9 ^ k := by
    intro y u hch hyc hygt1
    obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos (show 0 < y 0 - 1 by omega)
    set a := twoVal (y 0 - 1)
    set B₀ := stripTwos (y 0 - 1)
    have hBpos : 0 < B₀ := by omega
    have hy0_eq : y 0 = 1 + 2 ^ a * B₀ := by omega
    have ha1 : 1 ≤ a := by
      have hy0_odd := (hch.1 0 (Nat.zero_le k)).2
      by_contra h0; have ha0 : a = 0 := by omega
      rw [ha0, pow_zero, one_mul] at hpm; omega
    -- Part 1: `a ≤ 2 * k - 1`
    have ha_le : a ≤ 2 * k - 1 := by
      by_contra hgt; push Not at hgt
      have hkm1 : y (k - 1) = 1 + 2 ^ (a - 2 * (k - 1)) * (3 ^ (k - 1) * B₀) :=
        syr_plus_initial_v2_steps hch hy0_eq (k - 1) (by omega) (by omega)
      obtain ⟨_, hstep⟩ := hch.2 (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, hyc] at hstep
      have h3x1 : 3 * y (k - 1) + 1 = 4 * (1 + 2 ^ (a - 2 * k) * (3 ^ k * B₀)) := by
        have hexp : 4 * 2 ^ (a - 2 * k) = 2 ^ (a - 2 * (k - 1)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
        have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        calc 3 * y (k - 1) + 1
            = 4 + 2 ^ (a - 2 * (k - 1)) * (3 * 3 ^ (k - 1) * B₀) := by rw [hkm1]; ring
          _ = 4 + (4 * 2 ^ (a - 2 * k)) * (3 ^ k * B₀) := by rw [hexp, h3k]
          _ = 4 * (1 + 2 ^ (a - 2 * k) * (3 ^ k * B₀)) := by ring
      rw [h3x1] at hstep
      have hv2 : 2 ≤ u (k - 1) := by
        have hy0_odd := (hch.1 0 (Nat.zero_le k)).2
        by_contra hlt; have hv1 : u (k - 1) = 1 := by have := (hch.2 (k - 1) (by omega)).1; omega
        rw [hv1, pow_one] at hstep; omega
      have h4le : 4 ≤ 2 ^ u (k - 1) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv2)
      have hmul : 4 * y 0 ≤ 4 * (1 + 2 ^ (a - 2 * k) * (3 ^ k * B₀)) :=
        le_trans (Nat.mul_le_mul_right _ h4le) (le_of_eq hstep)
      have hy0_le : y 0 ≤ 1 + 2 ^ (a - 2 * k) * (3 ^ k * B₀) := Nat.le_of_mul_le_mul_left hmul (by decide)
      have h3lt4 : 3 ^ k < 4 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
      have hpow : 2 ^ (a - 2 * k) * 4 ^ k = 2 ^ a := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]; congr 1; omega
      have hstrict : 2 ^ (a - 2 * k) * (3 ^ k * B₀) < 2 ^ a * B₀ := by
        calc 2 ^ (a - 2 * k) * (3 ^ k * B₀) = (2 ^ (a - 2 * k) * 3 ^ k) * B₀ := by ring
          _ < (2 ^ (a - 2 * k) * 4 ^ k) * B₀ :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h3lt4 (Nat.pow_pos (by decide))) hBpos
          _ = 2 ^ a * B₀ := by rw [hpow]
      omega
    -- Part 2: Even `a = 2 * m` ⇒ `4^k * 2^a < 9^k`
    have heven : a % 2 = 0 → 4 ^ k * 2 ^ a < 9 ^ k := by
      intro haev
      set m := a / 2
      have ha2m : a = 2 * m := by omega
      have hm1 : 1 ≤ m := by omega
      have hmk : m < k := by omega
      by_contra hge; push Not at hge
      have h4km : 4 ^ k * 2 ^ a = (2 ^ (k + m)) ^ 2 := by
        rw [ha2m, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
      have h9k : 9 ^ k = (3 ^ k) ^ 2 := by rw [show (9 : ℕ) = 3 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; omega
      have h3le2 : 3 ^ k ≤ 2 ^ (k + m) := by
        by_contra hlt; push Not at hlt
        have hsq : (2 ^ (k + m)) ^ 2 < (3 ^ k) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        omega
      -- Run `m - 1` steps of `v = 2`, then step `m - 1 → m` has `v ≥ 3` so `2 * y m ≤ 1 + 3^m * B₀`!
      have hym1 : y (m - 1) = 1 + 2 ^ 2 * (3 ^ (m - 1) * B₀) := by
        have h := syr_plus_initial_v2_steps hch hy0_eq (m - 1) (by omega) (by omega)
        rwa [show a - 2 * (m - 1) = 2 by omega] at h
      obtain ⟨_, hstep⟩ := hch.2 (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at hstep
      have h3m_eq : 3 * y (m - 1) + 1 = 4 * (1 + 3 ^ m * B₀) := by
        have h3m : 3 * 3 ^ (m - 1) = 3 ^ m := by
          have : m = (m - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        calc 3 * y (m - 1) + 1 = 4 + 4 * (3 * 3 ^ (m - 1) * B₀) := by rw [hym1]; ring
          _ = 4 * (1 + 3 ^ m * B₀) := by rw [h3m]; ring
      rw [h3m_eq] at hstep
      have hv3 : 3 ≤ u (m - 1) := by
        have hym_odd := (hch.1 m (by omega)).2
        have h3B_odd : (3 ^ m * B₀) % 2 = 1 := by
          have : 3 ^ m % 2 = 1 := by rw [Nat.pow_mod]; simp
          rw [Nat.mul_mod, this, hBodd]
        by_contra hlt
        have hu1 := (hch.2 (m - 1) (by omega)).1
        have hcases : u (m - 1) = 1 ∨ u (m - 1) = 2 := by omega
        rcases hcases with h1 | h2
        · rw [h1, pow_one] at hstep; omega
        · rw [h2] at hstep; omega
      have h8le : 8 ≤ 2 ^ u (m - 1) := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv3)
      have h2ym : 2 * y m ≤ 1 + 3 ^ m * B₀ := by
        have h1 : 8 * y m ≤ 4 * (1 + 3 ^ m * B₀) := le_trans (Nat.mul_le_mul_right _ h8le) (le_of_eq hstep)
        omega
      -- Remaining `k - m` steps from `m` to `k`!
      have hrem := syr_plus_step_upper hch m (k - m) (by omega)
      rw [show m + (k - m) = k by omega, hyc] at hrem
      have h2le3 : 2 ^ (k - m) ≤ 3 ^ (k - m) := Nat.pow_le_pow_left (by decide) (k - m)
      have h3pow : 3 ^ (k - m) * 3 ^ m = 3 ^ k := by rw [← pow_add, show k - m + m = k by omega]
      have h2pow : 2 * 2 ^ (k - m) * 2 ^ a = 2 ^ (k + m + 1) := by
        rw [ha2m, show 2 * 2 ^ (k - m) = 2 ^ (k - m + 1) by rw [pow_succ'], ← pow_add]; congr 1; omega
      have h3km : 3 * 3 ^ (k - m) ≤ 3 ^ k := by
        have : 3 * 3 ^ (k - m) = 3 ^ (k - m + 1) := by rw [pow_succ']
        rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hupper : 2 * (2 ^ (k - m) * y 0) + 2 * 2 ^ (k - m) ≤ 3 * 3 ^ (k - m) + 3 ^ k * B₀ := by
        have h1 := Nat.mul_le_mul_left 2 hrem
        have h2 := Nat.mul_le_mul_left (3 ^ (k - m)) h2ym
        have h3 : 2 * (3 ^ (k - m) * y m) = 3 ^ (k - m) * (2 * y m) := by ring
        have h4 : 3 ^ (k - m) * (1 + 3 ^ m * B₀) = 3 ^ (k - m) + 3 ^ k * B₀ := by
          rw [Nat.mul_add, mul_one, ← mul_assoc, h3pow]
        omega
      have hlower : 2 * (2 ^ (k - m) * y 0) = 2 * 2 ^ (k - m) + 2 ^ (k + m + 1) * B₀ := by
        calc 2 * (2 ^ (k - m) * y 0)
            = 2 * 2 ^ (k - m) + (2 * 2 ^ (k - m) * 2 ^ a) * B₀ := by rw [hy0_eq]; ring
          _ = 2 * 2 ^ (k - m) + 2 ^ (k + m + 1) * B₀ := by rw [h2pow]
      have h2km1 : 2 ^ (k + m + 1) = 2 * 2 ^ (k + m) := by rw [pow_succ']
      have hBmul : (3 ^ k + 3 * 3 ^ (k - m)) * B₀ ≤ 2 ^ (k + m + 1) * B₀ :=
        Nat.mul_le_mul_right B₀ (by omega)
      have h1B : 3 * 3 ^ (k - m) ≤ 3 * 3 ^ (k - m) * B₀ := Nat.le_mul_of_pos_right _ hBpos
      have h2pos : 1 ≤ 2 ^ (k - m) := Nat.one_le_pow _ 2 (by decide)
      rw [Nat.add_mul] at hBmul; omega
    -- Part 3: General `4^k * 2^a < 4 * 9^k`
    have hgen : 4 ^ k * 2 ^ a < 4 * 9 ^ k := by
      by_cases haev : a % 2 = 0
      · have := heven haev; omega
      · set m := a / 2
        have ha2m1 : a = 2 * m + 1 := by omega
        by_contra hge; push Not at hge
        have h4km : 4 ^ k * 2 ^ a = 2 * (2 ^ (k + m)) ^ 2 := by
          calc 4 ^ k * 2 ^ a = (2 ^ 2) ^ k * (2 ^ (2 * m) * 2) := by rw [ha2m1, pow_succ]; rfl
            _ = 2 * (2 ^ (2 * k) * 2 ^ (2 * m)) := by rw [← pow_mul]; ring
            _ = 2 * (2 ^ (k + m)) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 2; omega
        have h9k : 9 ^ k = (3 ^ k) ^ 2 := by rw [show (9 : ℕ) = 3 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; omega
        have h2sq : 2 * (3 ^ k) ^ 2 ≤ (2 ^ (k + m)) ^ 2 := by omega
        have hm1 : 1 ≤ m := by
          by_contra h0; have hm0 : m = 0 := by omega
          rw [hm0, add_zero] at h2sq
          have h2lt3 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
          have hsq : (2 ^ k) ^ 2 < (3 ^ k) ^ 2 := Nat.pow_lt_pow_left h2lt3 (by decide)
          omega
        have hmk : m < k := by omega
        have h43 : 4 * 3 ^ k < 3 * 2 ^ (k + m) := by
          by_contra hle; push Not at hle
          have hsq0 : (3 * 2 ^ (k + m)) ^ 2 ≤ (4 * 3 ^ k) ^ 2 := Nat.pow_le_pow_left hle 2
          have hsq1 : (3 * 2 ^ (k + m)) ^ 2 = 9 * (2 ^ (k + m)) ^ 2 := by ring
          have hsq2 : (4 * 3 ^ k) ^ 2 = 16 * (3 ^ k) ^ 2 := by ring
          rw [hsq1, hsq2] at hsq0
          have h3pos : 1 ≤ (3 ^ k) ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow k 3 (by decide))
          omega
        -- Run `m` steps of `v = 2`: `y m = 1 + 2 * 3^m * B₀`
        have hym : y m = 1 + 2 * (3 ^ m * B₀) := by
          have h := syr_plus_initial_v2_steps hch hy0_eq m (by omega) (by omega)
          rwa [show a - 2 * m = 1 by omega, pow_one] at h
        have hrem := syr_plus_step_upper hch m (k - m) (by omega)
        rw [show m + (k - m) = k by omega, hyc] at hrem
        have h2le3 : 2 ^ (k - m) ≤ 3 ^ (k - m) := Nat.pow_le_pow_left (by decide) (k - m)
        have h3pow : 3 ^ (k - m) * 3 ^ m = 3 ^ k := by rw [← pow_add, show k - m + m = k by omega]
        have h2pow : 2 ^ (k - m) * 2 ^ a = 2 * 2 ^ (k + m) := by
          rw [ha2m1, pow_succ', ← mul_assoc, Nat.mul_comm (2 ^ (k - m)) 2, mul_assoc, ← pow_add]
          congr 2; omega
        have h3km : 3 * 3 ^ (k - m) ≤ 3 ^ k := by
          have : 3 * 3 ^ (k - m) = 3 ^ (k - m + 1) := by rw [pow_succ']
          rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hupper : 2 ^ (k - m) * y 0 + 2 ^ (k - m) ≤ 2 * 3 ^ (k - m) + 2 * 3 ^ k * B₀ := by
          have h1 : 3 ^ (k - m) * y m = 3 ^ (k - m) + 2 * 3 ^ k * B₀ := by
            calc 3 ^ (k - m) * y m = 3 ^ (k - m) * (1 + 2 * (3 ^ m * B₀)) := by rw [hym]
              _ = 3 ^ (k - m) + 2 * (3 ^ (k - m) * 3 ^ m) * B₀ := by ring
              _ = 3 ^ (k - m) + 2 * 3 ^ k * B₀ := by rw [h3pow]
          omega
        have hlower : 2 ^ (k - m) * y 0 = 2 ^ (k - m) + 2 * 2 ^ (k + m) * B₀ := by
          calc 2 ^ (k - m) * y 0 = 2 ^ (k - m) + (2 ^ (k - m) * 2 ^ a) * B₀ := by rw [hy0_eq]; ring
            _ = 2 ^ (k - m) + 2 * 2 ^ (k + m) * B₀ := by rw [h2pow]
        have hgap : 3 ^ (k - m) + 3 ^ k ≤ 2 ^ (k + m) := by omega
        have hBmul : (2 * 3 ^ (k - m) + 2 * 3 ^ k) * B₀ ≤ 2 * 2 ^ (k + m) * B₀ :=
          Nat.mul_le_mul_right B₀ (by omega)
        have h1B : 2 * 3 ^ (k - m) ≤ 2 * 3 ^ (k - m) * B₀ := Nat.le_mul_of_pos_right _ hBpos
        have h2pos : 1 ≤ 2 ^ (k - m) := Nat.one_le_pow _ 2 (by decide)
        rw [Nat.add_mul] at hBmul; omega
    exact ⟨ha_le, heven, hgen⟩
  intro j hjk
  by_cases hjeq : j = k
  · rw [hjeq, hcyc]; exact hzero x v hchain hcyc (hnontriv 0 (Nat.zero_le k))
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc (hnontriv 0 (Nat.zero_le k))
    · obtain ⟨hrot_ch, hrot_cyc, hrot_0⟩ := posQSyrChain_rotate (j := j) (by omega) (by omega) hchain hcyc
      have hres := hzero _ _ hrot_ch hrot_cyc (by rw [hrot_0]; exact hnontriv j hjk)
      rw [hrot_0] at hres; exact hres

/-- Helper: running `t` initial `v = 2` steps under `3x - 1` from `x 0 + 1 = 2^a * B₀` whenever `2 * t < a`. -/
private theorem syr_minus_initial_v2_steps {k a B₀ : ℕ} {x v : ℕ → ℕ}
    (hchain : PosQSyrMinusChain 3 x v k) (hBpos : 0 < B₀) (hx0 : x 0 + 1 = 2 ^ a * B₀) :
    ∀ j, j ≤ k → 2 * j < a → x j + 1 = 2 ^ (a - 2 * j) * (3 ^ j * B₀) := by
  intro j; induction j with
  | zero => intro _ _; simpa using hx0
  | succ j ih =>
    intro hjk h2j
    have hxj := ih (by omega) (by omega)
    obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
    have hx_next_odd := (hchain.1 (j + 1) hjk).2
    have hge1 : 1 ≤ 2 ^ (a - 2 * (j + 1)) * (3 ^ (j + 1) * B₀) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hBpos)
    set target := 2 ^ (a - 2 * (j + 1)) * (3 ^ (j + 1) * B₀) - 1
    have htarget_odd : target % 2 = 1 := by
      dsimp only [target]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a - 2 * (j + 1) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hge1 ⊢; omega
    have h3x1 : 3 * x j - 1 = 2 ^ 2 * target := by
      have hexp : 4 * 2 ^ (a - 2 * (j + 1)) = 2 ^ (a - 2 * j) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
      have h1 : 3 * (x j + 1) = 4 * (2 ^ (a - 2 * (j + 1)) * (3 ^ (j + 1) * B₀)) := by
        rw [hxj, ← hexp, pow_succ']; ring
      dsimp only [target]; omega
    rw [h3x1] at hx_step
    have h1 := twoVal_unique hx_next_odd hx_step
    have h2 := twoVal_unique htarget_odd (rfl : 2 ^ 2 * target = 2 ^ 2 * target)
    have hxeq : x (j + 1) = target := by rw [← h1.2, h2.2]
    rw [hxeq]; dsimp only [target]; omega

/-- **SHARP DUAL `3x - 1` TRAILING-ONES `log₂(9/4)` ENTROPY THEOREM (`∀ k ≥ 1`)**:
In EVERY positive odd `k`-step `3x - 1` cycle (`k ≥ 1`, `x k = x 0`) and EVERY node `x j` (`j ≤ k`):
1. `twoVal (x j + 1) ≤ 2 * k - 1`,
2. **Even-parity bound**: `twoVal (x j + 1) % 2 = 0 → 4 ^ k * 2 ^ twoVal (x j + 1) < 9 ^ k`,
3. **Sharp razor-edge bound**: **`4 ^ k * 2 ^ twoVal (x j + 1) < 2 * 9 ^ k`**!
(Hit at the exact razor edge `8 < 9` by `7 = 2^3 - 1` in `{5, 7}` at `k = 2`!) -/
theorem collatz_minus_cycle_trailing_ones_nine_fourths_entropy {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrMinusChain 3 x v k) (hcyc : x k = x 0) :
    ∀ j ≤ k,
      twoVal (x j + 1) ≤ 2 * k - 1 ∧
      (twoVal (x j + 1) % 2 = 0 → 4 ^ k * 2 ^ twoVal (x j + 1) < 9 ^ k) ∧
      4 ^ k * 2 ^ twoVal (x j + 1) < 2 * 9 ^ k := by
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrMinusChain 3 y u k → y k = y 0 →
      twoVal (y 0 + 1) ≤ 2 * k - 1 ∧
      (twoVal (y 0 + 1) % 2 = 0 → 4 ^ k * 2 ^ twoVal (y 0 + 1) < 9 ^ k) ∧
      4 ^ k * 2 ^ twoVal (y 0 + 1) < 2 * 9 ^ k := by
    intro y u hch hyc
    obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos (show 0 < y 0 + 1 by omega)
    set a := twoVal (y 0 + 1)
    set B₀ := stripTwos (y 0 + 1)
    have hBpos : 0 < B₀ := by omega
    have hy0_eq : y 0 + 1 = 2 ^ a * B₀ := hpm.symm
    have ha1 : 1 ≤ a := by
      have hy0_odd := (hch.1 0 (Nat.zero_le k)).2
      by_contra h0; have ha0 : a = 0 := by omega
      rw [ha0, pow_zero, one_mul] at hpm; omega
    have ha_le : a ≤ 2 * k - 1 := by
      by_contra hgt; push Not at hgt
      have hkm1 := syr_minus_initial_v2_steps hch hBpos hy0_eq (k - 1) (by omega) (by omega)
      obtain ⟨_, hstep⟩ := hch.2 (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, hyc] at hstep
      have hge1 : 1 ≤ 2 ^ (a - 2 * k) * (3 ^ k * B₀) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hBpos)
      have h3x1 : 3 * y (k - 1) - 1 = 4 * (2 ^ (a - 2 * k) * (3 ^ k * B₀) - 1) := by
        have hexp : 4 * 2 ^ (a - 2 * k) = 2 ^ (a - 2 * (k - 1)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
        have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by
          have : k = (k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        have h1 : 3 * (y (k - 1) + 1) = 4 * (2 ^ (a - 2 * k) * (3 ^ k * B₀)) := by
          rw [hkm1, ← hexp, ← h3k]; ring
        omega
      rw [h3x1] at hstep
      have hv2 : 2 ≤ u (k - 1) := by
        have hy0_odd := (hch.1 0 (Nat.zero_le k)).2
        by_contra hlt; have hv1 : u (k - 1) = 1 := by have := (hch.2 (k - 1) (by omega)).1; omega
        rw [hv1, pow_one] at hstep; omega
      have h4le : 4 ≤ 2 ^ u (k - 1) := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv2)
      have hy0_le : y 0 ≤ 2 ^ (a - 2 * k) * (3 ^ k * B₀) - 1 :=
        Nat.le_of_mul_le_mul_left (le_trans (Nat.mul_le_mul_right _ h4le) (le_of_eq hstep)) (by decide)
      have h3lt4 : 3 ^ k < 4 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
      have hpow : 2 ^ (a - 2 * k) * 4 ^ k = 2 ^ a := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]; congr 1; omega
      have hstrict : 2 ^ (a - 2 * k) * (3 ^ k * B₀) < 2 ^ a * B₀ := by
        calc 2 ^ (a - 2 * k) * (3 ^ k * B₀) = (2 ^ (a - 2 * k) * 3 ^ k) * B₀ := by ring
          _ < (2 ^ (a - 2 * k) * 4 ^ k) * B₀ :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h3lt4 (Nat.pow_pos (by decide))) hBpos
          _ = 2 ^ a * B₀ := by rw [hpow]
      omega
    have heven : a % 2 = 0 → 4 ^ k * 2 ^ a < 9 ^ k := by
      intro haev
      set m := a / 2
      have ha2m : a = 2 * m := by omega
      have hm1 : 1 ≤ m := by omega
      have hmk : m < k := by omega
      by_contra hge; push Not at hge
      have h4km : 4 ^ k * 2 ^ a = (2 ^ (k + m)) ^ 2 := by
        rw [ha2m, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
      have h9k : 9 ^ k = (3 ^ k) ^ 2 := by rw [show (9 : ℕ) = 3 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; omega
      have h3le2 : 3 ^ k ≤ 2 ^ (k + m) := by
        by_contra hlt; push Not at hlt
        have : (2 ^ (k + m)) ^ 2 < (3 ^ k) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        omega
      have hym1 := syr_minus_initial_v2_steps hch hBpos hy0_eq (m - 1) (by omega) (by omega)
      rw [show a - 2 * (m - 1) = 2 by omega] at hym1
      obtain ⟨_, hstep⟩ := hch.2 (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at hstep
      have h3m_ge1 : 1 ≤ 3 ^ m * B₀ := Nat.mul_pos (Nat.pow_pos (by decide)) hBpos
      have h3m_eq : 3 * y (m - 1) - 1 = 4 * (3 ^ m * B₀ - 1) := by
        have h3m : 3 * 3 ^ (m - 1) = 3 ^ m := by
          have : m = (m - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        have h1 : 3 * (y (m - 1) + 1) = 4 * (3 ^ m * B₀) := by rw [hym1, ← h3m]; ring
        omega
      rw [h3m_eq] at hstep
      have hv3 : 3 ≤ u (m - 1) := by
        have hym_odd := (hch.1 m (by omega)).2
        have h3B_odd : (3 ^ m * B₀) % 2 = 1 := by
          have : 3 ^ m % 2 = 1 := by rw [Nat.pow_mod]; simp
          rw [Nat.mul_mod, this, hBodd]
        by_contra hlt
        have hu1 := (hch.2 (m - 1) (by omega)).1
        have hcases : u (m - 1) = 1 ∨ u (m - 1) = 2 := by omega
        rcases hcases with h1 | h2
        · rw [h1, pow_one] at hstep; omega
        · rw [h2] at hstep; omega
      have h8le : 8 ≤ 2 ^ u (m - 1) := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv3)
      have h2ym : 2 * y m ≤ 3 ^ m * B₀ - 1 := by
        have h1 : 8 * y m ≤ 4 * (3 ^ m * B₀ - 1) := le_trans (Nat.mul_le_mul_right _ h8le) (le_of_eq hstep)
        omega
      have hrem := syr_minus_step_upper hch m (k - m) (by omega) (by omega)
      rw [show m + (k - m) = k by omega, hyc] at hrem
      have h3pow : 3 ^ (k - m) * 3 ^ m = 3 ^ k := by rw [← pow_add, show k - m + m = k by omega]
      have h2pow : 2 * 2 ^ (k - m) * 2 ^ a = 2 ^ (k + m + 1) := by
        rw [ha2m, show 2 * 2 ^ (k - m) = 2 ^ (k - m + 1) by rw [pow_succ'], ← pow_add]; congr 1; omega
      have hupper : 2 * (2 ^ (k - m) * y 0) < 3 ^ k * B₀ := by
        have h1 : 2 * (2 ^ (k - m) * y 0) < 3 ^ (k - m) * (2 * y m) := by linarith
        have h2 : 3 ^ (k - m) * (2 * y m) ≤ 3 ^ k * B₀ := by
          calc 3 ^ (k - m) * (2 * y m) ≤ 3 ^ (k - m) * (3 ^ m * B₀) := Nat.mul_le_mul_left _ (by omega)
            _ = (3 ^ (k - m) * 3 ^ m) * B₀ := by ring
            _ = 3 ^ k * B₀ := by rw [h3pow]
        omega
      have hlower : 2 * (2 ^ (k - m) * y 0) + 2 * 2 ^ (k - m) = 2 ^ (k + m + 1) * B₀ := by
        have h1 : 2 * 2 ^ (k - m) * (y 0 + 1) = 2 * (2 ^ (k - m) * y 0) + 2 * 2 ^ (k - m) := by ring
        rw [← h1, hy0_eq, ← mul_assoc, h2pow]
      have h2km1 : 2 ^ (k + m + 1) = 2 * 2 ^ (k + m) := by rw [pow_succ']
      have h2le3k : 2 * 2 ^ (k - m) ≤ 3 ^ k := by
        have h1 : 2 ^ (k - m) ≤ 3 ^ (k - m) := Nat.pow_le_pow_left (by decide) (k - m)
        have h2 : 3 * 3 ^ (k - m) = 3 ^ (k - m + 1) := by rw [pow_succ']
        have h3 : 3 ^ (k - m + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hBmul : 2 * (3 ^ k * B₀) ≤ 2 ^ (k + m + 1) * B₀ := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right B₀ (by omega)
      have h1B : 3 ^ k ≤ 3 ^ k * B₀ := Nat.le_mul_of_pos_right _ hBpos
      omega
    have hgen : 4 ^ k * 2 ^ a < 2 * 9 ^ k := by
      by_cases haev : a % 2 = 0
      · have := heven haev; omega
      · set m := a / 2
        have ha2m1 : a = 2 * m + 1 := by omega
        have hmk : m < k := by omega
        by_contra hge; push Not at hge
        have h4km : 4 ^ k * 2 ^ a = 2 * (2 ^ (k + m)) ^ 2 := by
          calc 4 ^ k * 2 ^ a = (2 ^ 2) ^ k * (2 ^ (2 * m) * 2) := by rw [ha2m1, pow_succ]; rfl
            _ = 2 * (2 ^ (2 * k) * 2 ^ (2 * m)) := by rw [← pow_mul]; ring
            _ = 2 * (2 ^ (k + m)) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 2; omega
        have h9k : 9 ^ k = (3 ^ k) ^ 2 := by rw [show (9 : ℕ) = 3 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; omega
        have h3le2 : 3 ^ k ≤ 2 ^ (k + m) := by
          by_contra hlt; push Not at hlt
          have : (2 ^ (k + m)) ^ 2 < (3 ^ k) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
          omega
        have hym := syr_minus_initial_v2_steps hch hBpos hy0_eq m (by omega) (by omega)
        rw [show a - 2 * m = 1 by omega, pow_one] at hym
        have hrem := syr_minus_step_upper hch m (k - m) (by omega) (by omega)
        rw [show m + (k - m) = k by omega, hyc] at hrem
        have h3pow : 3 ^ (k - m) * 3 ^ m = 3 ^ k := by rw [← pow_add, show k - m + m = k by omega]
        have h2pow : 2 ^ (k - m) * 2 ^ a = 2 * 2 ^ (k + m) := by
          rw [ha2m1, pow_succ', ← mul_assoc, Nat.mul_comm (2 ^ (k - m)) 2, mul_assoc, ← pow_add]
          congr 2; omega
        have hupper : 2 ^ (k - m) * y 0 + 3 ^ (k - m) < 2 * 3 ^ k * B₀ := by
          have h1 : 3 ^ (k - m) * (y m + 1) = 2 * 3 ^ k * B₀ := by
            rw [hym]; calc 3 ^ (k - m) * (2 * (3 ^ m * B₀)) = 2 * (3 ^ (k - m) * 3 ^ m) * B₀ := by ring
              _ = 2 * 3 ^ k * B₀ := by rw [h3pow]
          rw [Nat.mul_add, mul_one] at h1; omega
        have hlower : 2 ^ (k - m) * y 0 + 2 ^ (k - m) = 2 * 2 ^ (k + m) * B₀ := by
          have h1 : 2 ^ (k - m) * (y 0 + 1) = 2 ^ (k - m) * y 0 + 2 ^ (k - m) := by ring
          rw [← h1, hy0_eq, ← mul_assoc, h2pow]
        have h2lt3 : 2 ^ (k - m) < 3 ^ (k - m) := Nat.pow_lt_pow_left (by decide) (by omega)
        have hBmul : 2 * 3 ^ k * B₀ ≤ 2 * 2 ^ (k + m) * B₀ := Nat.mul_le_mul_right B₀ (by omega)
        omega
    exact ⟨ha_le, heven, hgen⟩
  intro j hjk
  by_cases hjeq : j = k
  · rw [hjeq, hcyc]; exact hzero x v hchain hcyc
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc
    · obtain ⟨hrot_ch, hrot_cyc, hrot_0⟩ := posQSyrMinusChain_rotate (j := j) (by omega) (by omega) hchain hcyc
      have hres := hzero _ _ hrot_ch hrot_cyc
      rw [hrot_0] at hres; exact hres

end NineFourthsTrailingEntropy

/-! ## §2. Complete Universal All-Odd-`q` (`∀ q ≥ 3` Odd, `∀ k ≥ 1`) `q x ± 1` Run-Entropy, Fermat-`q` Trailing-Ones, & Zero-Baker Magnitude Dichotomy -/

section AllOddQEntropyTheory

def negQLowerOrbit (q : ℕ) (A'₀ : ℤ) : ℕ → ℤ
  | 0 => A'₀
  | j + 1 =>
    let a := negQLowerOrbit q A'₀ j
    ((q : ℤ) * a + 1) / ((2 ^ twoVal ((q : ℤ) * a + 1).natAbs : ℕ) : ℤ)

def negQLowerShift (q : ℕ) (A'₀ : ℤ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => negQLowerShift q A'₀ j + twoVal ((q : ℤ) * negQLowerOrbit q A'₀ j + 1).natAbs

private theorem negQLowerOrbit_step {q : ℕ} (hq : 3 ≤ q) (hqodd : q % 2 = 1) (A'₀ : ℤ) (j : ℕ)
    (hneg : negQLowerOrbit q A'₀ j ≤ -1) (hodd : negQLowerOrbit q A'₀ j % 2 ≠ 0) :
    let vA := twoVal ((q : ℤ) * negQLowerOrbit q A'₀ j + 1).natAbs
    1 ≤ vA ∧
    ((2 ^ vA : ℕ) : ℤ) * negQLowerOrbit q A'₀ (j + 1) = (q : ℤ) * negQLowerOrbit q A'₀ j + 1 ∧
    negQLowerOrbit q A'₀ (j + 1) ≤ -1 ∧
    negQLowerOrbit q A'₀ (j + 1) % 2 ≠ 0 ∧
    2 ^ vA * (negQLowerOrbit q A'₀ (j + 1)).natAbs = q * (negQLowerOrbit q A'₀ j).natAbs - 1 := by
  set a := negQLowerOrbit q A'₀ j
  have hqa1_neg : (q : ℤ) * a + 1 ≤ -2 := by nlinarith
  have hpos : 0 < ((q : ℤ) * a + 1).natAbs := by omega
  obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos hpos
  set vA := twoVal ((q : ℤ) * a + 1).natAbs
  have hqa1_ev : ((q : ℤ) * a + 1) % 2 = 0 := by
    have hqmod : ((q : ℤ) % 2) = 1 := by omega
    have hamod : a % 2 = 1 := by omega
    rw [Int.add_emod, Int.mul_emod, hqmod, hamod]; decide
  have hvA1 : 1 ≤ vA := by
    by_contra h0; have hv0 : vA = 0 := by omega
    rw [hv0, pow_zero, one_mul] at hpm
    have hev : ((q : ℤ) * a + 1).natAbs % 2 = 0 := by omega
    omega
  have hdvd : ((2 ^ vA : ℕ) : ℤ) ∣ ((q : ℤ) * a + 1) :=
    Int.natCast_dvd.mpr ⟨stripTwos ((q : ℤ) * a + 1).natAbs, hpm.symm⟩
  have hmul : ((2 ^ vA : ℕ) : ℤ) * negQLowerOrbit q A'₀ (j + 1) = (q : ℤ) * a + 1 := Int.mul_ediv_cancel' hdvd
  have hnext_neg : negQLowerOrbit q A'₀ (j + 1) ≤ -1 := by
    have h2pos : (0 : ℤ) < ((2 ^ vA : ℕ) : ℤ) := by positivity
    by_contra hge
    have h0 : 0 ≤ negQLowerOrbit q A'₀ (j + 1) := by omega
    have := mul_nonneg (le_of_lt h2pos) h0
    linarith
  have habs : 2 ^ vA * (negQLowerOrbit q A'₀ (j + 1)).natAbs = ((q : ℤ) * a + 1).natAbs := by
    have h1 : (((2 ^ vA : ℕ) : ℤ) * negQLowerOrbit q A'₀ (j + 1)).natAbs =
        2 ^ vA * (negQLowerOrbit q A'₀ (j + 1)).natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← h1, hmul]
  have hnext_odd : negQLowerOrbit q A'₀ (j + 1) % 2 ≠ 0 := by
    have heq : (negQLowerOrbit q A'₀ (j + 1)).natAbs = stripTwos ((q : ℤ) * a + 1).natAbs :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (habs.trans hpm.symm)
    omega
  have hqa1_abs : ((q : ℤ) * a + 1).natAbs = q * a.natAbs - 1 := by
    have ha_eq : a = -((a.natAbs : ℕ) : ℤ) := by omega
    have h1 : (q : ℤ) * a + 1 = -(((q * a.natAbs - 1 : ℕ) : ℤ)) := by
      have hge1 : 1 ≤ q * a.natAbs := Nat.mul_pos (by omega) (by omega)
      conv_lhs => rw [ha_eq]
      rw [Nat.cast_sub hge1, Nat.cast_mul]; ring
    rw [h1, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hqa1_abs] at habs
  exact ⟨hvA1, hmul, hnext_neg, hnext_odd, habs⟩

/-- **UNIVERSAL ALL-ODD-`q` `1`-RUN ENTROPY BOUND (`∀ q ≥ 3` Odd, `∀ k ≥ 1`)**:
In EVERY positive odd `k`-step `q x + 1` cycle (`k ≥ 1`, `x k = x 0`), EVERY consecutive run of `r`
`1`-bits ANYWHERE inside `x 0` (trailing, internal, OR leading!) MUST satisfy **`2 ^ r < q ^ k`**! -/
theorem all_odd_q_plus_cycle_one_run_pow2_lt_qpowk {q k b₀ r A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hk : 1 ≤ k)
    (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    (hA0lt : A₀ < 2 ^ b₀) (hA0par : b₀ = 0 ∨ A₀ % 2 = 1)
    (hx0 : x 0 = A₀ + 2 ^ b₀ * (2 ^ r - 1) + 2 ^ (b₀ + r) * B₀) :
    2 ^ r < q ^ k := by
  by_contra hge; push Not at hge
  have hr_strict : q ^ k < 2 ^ r := by
    have hne : q ^ k ≠ 2 ^ r := by
      intro heq
      have hodd : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
      by_cases hr0 : r = 0
      · rw [hr0] at heq; have : 3 ≤ q ^ k := le_trans (by rw [pow_one]; omega : 3 ≤ q ^ 1) (Nat.pow_le_pow_right (by omega) hk); omega
      · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ'] at heq; omega
    omega
  set A'₀ : ℤ := (A₀ : ℤ) - (2 : ℤ) ^ b₀
  have hA'0_neg : A'₀ ≤ -1 := by
    have hlt : (A₀ : ℤ) < (2 : ℤ) ^ b₀ := by exact_mod_cast hA0lt
    dsimp only [A'₀]; linarith
  have hA'0_odd : A'₀ % 2 ≠ 0 := by
    rcases hA0par with rfl | hodd
    · have : A₀ = 0 := by omega
      subst this; dsimp only [A'₀]; decide
    · have hb1 : 1 ≤ b₀ := by
        by_contra h0
        have hb0 : b₀ = 0 := by omega
        simp only [hb0, pow_zero] at hA0lt; omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hb1
      dsimp only [A'₀]; rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
  have hA'0_abs : A'₀.natAbs ≤ 2 ^ b₀ := by
    have h2 : ((2 ^ b₀ : ℕ) : ℤ) = (2 : ℤ) ^ b₀ := by push_cast; rfl
    have h1 : (A₀ : ℤ) - ((2 ^ b₀ : ℕ) : ℤ) = -(((2 ^ b₀ - A₀ : ℕ) : ℤ)) := by
      rw [Nat.cast_sub (le_of_lt hA0lt)]; ring
    dsimp only [A'₀]; rw [← h2, h1, Int.natAbs_neg, Int.natAbs_natCast]; omega
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt; have hr1 : r ≤ 1 := by omega
    have h2le2 : 2 ^ r ≤ 2 := le_trans (Nat.pow_le_pow_right (by decide) hr1) (by decide)
    have hqge3 : 3 ≤ q ^ k := le_trans (by rw [pow_one]; omega : 3 ≤ q ^ 1) (Nat.pow_le_pow_right (by omega) hk)
    omega
  have hx0_z : (x 0 : ℤ) = A'₀ + (2 : ℤ) ^ (b₀ + r) * ((B₀ + 1 : ℕ) : ℤ) := by
    have h1r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hcast : ((x 0 : ℕ) : ℤ) = ((A₀ + 2 ^ b₀ * (2 ^ r - 1) + 2 ^ (b₀ + r) * B₀ : ℕ) : ℤ) := by exact_mod_cast hx0
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1r] at hcast
    push_cast at hcast ⊢; dsimp only [A'₀]; rw [hcast, pow_add]; ring
  have hmain : ∀ j ≤ k,
      negQLowerOrbit q A'₀ j ≤ -1 ∧
      negQLowerOrbit q A'₀ j % 2 ≠ 0 ∧
      2 ^ negQLowerShift q A'₀ j * (negQLowerOrbit q A'₀ j).natAbs ≤ q ^ j * 2 ^ b₀ ∧
      (1 ≤ j → 2 ^ negQLowerShift q A'₀ j * (negQLowerOrbit q A'₀ j).natAbs < q ^ j * 2 ^ b₀) ∧
      negQLowerShift q A'₀ j < b₀ + r ∧
      (x j : ℤ) = negQLowerOrbit q A'₀ j +
        (2 : ℤ) ^ (b₀ + r - negQLowerShift q A'₀ j) * ((q : ℤ) ^ j * ((B₀ + 1 : ℕ) : ℤ)) := by
    intro j; induction j with
    | zero =>
      intro _
      simp only [negQLowerOrbit, negQLowerShift, pow_zero, one_mul, Nat.sub_zero]
      exact ⟨hA'0_neg, hA'0_odd, hA'0_abs, fun h => by omega, by omega, hx0_z⟩
    | succ j ih =>
      intro hjk
      obtain ⟨hAj_neg, hAj_odd, hAj_bd, _, hVj_lt, hxj_eq⟩ := ih (by omega)
      obtain ⟨hvA1, hA_step, hAj1_neg, hAj1_odd, hAj1_abs⟩ := negQLowerOrbit_step hq hqodd A'₀ j hAj_neg hAj_odd
      set vA := twoVal ((q : ℤ) * negQLowerOrbit q A'₀ j + 1).natAbs
      have hAj_abs1 : 1 ≤ (negQLowerOrbit q A'₀ j).natAbs := by omega
      have hAj1_strict : 2 ^ negQLowerShift q A'₀ (j + 1) * (negQLowerOrbit q A'₀ (j + 1)).natAbs < q ^ (j + 1) * 2 ^ b₀ := by
        change 2 ^ (negQLowerShift q A'₀ j + vA) * (negQLowerOrbit q A'₀ (j + 1)).natAbs < _
        rw [pow_add, mul_assoc, hAj1_abs, pow_succ']
        have h1 : q * (negQLowerOrbit q A'₀ j).natAbs - 1 < q * (negQLowerOrbit q A'₀ j).natAbs := by
          have : 1 ≤ q * (negQLowerOrbit q A'₀ j).natAbs := Nat.mul_pos (by omega) hAj_abs1; omega
        have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (a := 2) (n := negQLowerShift q A'₀ j) (by decide))
        have h3 : 2 ^ negQLowerShift q A'₀ j * (q * (negQLowerOrbit q A'₀ j).natAbs) =
            q * (2 ^ negQLowerShift q A'₀ j * (negQLowerOrbit q A'₀ j).natAbs) := by ring
        have h4 := Nat.mul_le_mul_left q hAj_bd
        have h5 : q * (q ^ j * 2 ^ b₀) = q * q ^ j * 2 ^ b₀ := by ring
        omega
      have hAj1_abs1 : 1 ≤ (negQLowerOrbit q A'₀ (j + 1)).natAbs := by omega
      have hVj1_lt : negQLowerShift q A'₀ (j + 1) < b₀ + r := by
        have hqle : q ^ (j + 1) ≤ q ^ k := Nat.pow_le_pow_right (by omega) hjk
        have hpow_lt : 2 ^ negQLowerShift q A'₀ (j + 1) < 2 ^ (b₀ + r) := by
          calc 2 ^ negQLowerShift q A'₀ (j + 1)
              ≤ 2 ^ negQLowerShift q A'₀ (j + 1) * (negQLowerOrbit q A'₀ (j + 1)).natAbs := Nat.le_mul_of_pos_right _ hAj1_abs1
            _ < q ^ (j + 1) * 2 ^ b₀ := hAj1_strict
            _ ≤ q ^ k * 2 ^ b₀ := Nat.mul_le_mul_right _ hqle
            _ < 2 ^ r * 2 ^ b₀ := Nat.mul_lt_mul_of_pos_right hr_strict (Nat.pow_pos (by decide))
            _ = 2 ^ (b₀ + r) := by rw [Nat.mul_comm, ← pow_add]
        by_contra hge2
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show b₀ + r ≤ negQLowerShift q A'₀ (j + 1) by omega)
        omega
      set rhs : ℤ := negQLowerOrbit q A'₀ (j + 1) +
        (2 : ℤ) ^ (b₀ + r - negQLowerShift q A'₀ (j + 1)) * ((q : ℤ) ^ (j + 1) * ((B₀ + 1 : ℕ) : ℤ))
      have hqxj1 : (q : ℤ) * (x j : ℤ) + 1 = ((2 ^ vA : ℕ) : ℤ) * rhs := by
        have hexp : ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (b₀ + r - negQLowerShift q A'₀ (j + 1)) =
            (2 : ℤ) ^ (b₀ + r - negQLowerShift q A'₀ j) := by
          have hcast : ((2 ^ vA : ℕ) : ℤ) = (2 : ℤ) ^ vA := by push_cast; rfl
          rw [hcast, ← pow_add]; congr 1
          change vA + (b₀ + r - (negQLowerShift q A'₀ j + vA)) = _
          change negQLowerShift q A'₀ j + vA < b₀ + r at hVj1_lt; omega
        dsimp only [rhs]
        calc (q : ℤ) * (x j : ℤ) + 1
            = ((q : ℤ) * negQLowerOrbit q A'₀ j + 1) +
                (2 : ℤ) ^ (b₀ + r - negQLowerShift q A'₀ j) * ((q : ℤ) * ((q : ℤ) ^ j * ((B₀ + 1 : ℕ) : ℤ))) := by
                rw [hxj_eq]; ring
          _ = ((2 ^ vA : ℕ) : ℤ) * negQLowerOrbit q A'₀ (j + 1) +
                ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (b₀ + r - negQLowerShift q A'₀ (j + 1)) *
                  ((q : ℤ) ^ (j + 1) * ((B₀ + 1 : ℕ) : ℤ)) := by
                rw [← hA_step, ← hexp, pow_succ']; ring
          _ = ((2 ^ vA : ℕ) : ℤ) * (negQLowerOrbit q A'₀ (j + 1) +
                (2 : ℤ) ^ (b₀ + r - negQLowerShift q A'₀ (j + 1)) * ((q : ℤ) ^ (j + 1) * ((B₀ + 1 : ℕ) : ℤ))) := by ring
      have hrhs_odd : rhs % 2 ≠ 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b₀ + r - negQLowerShift q A'₀ (j + 1) by omega)
        dsimp only [rhs]; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
      have hx_step_z : ((2 ^ v j : ℕ) : ℤ) * (x (j + 1) : ℤ) = (q : ℤ) * (x j : ℤ) + 1 := by exact_mod_cast hx_step
      have hx_next_odd : (x (j + 1) : ℤ) % 2 ≠ 0 := by have := (hchain.1 (j + 1) hjk).2; omega
      have hstep_eq : ((2 ^ v j : ℕ) : ℤ) * (x (j + 1) : ℤ) = ((2 ^ vA : ℕ) : ℤ) * rhs := by rw [hx_step_z, hqxj1]
      have hv_eq : v j = vA := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show v j + 1 ≤ vA by omega)
          have h2eq : (x (j + 1) : ℤ) = (2 : ℤ) ^ (1 + d) * rhs := by
            apply mul_left_cancel₀ (show ((2 ^ v j : ℕ) : ℤ) ≠ 0 by positivity)
            have hpow : ((2 ^ vA : ℕ) : ℤ) = ((2 ^ v j : ℕ) : ℤ) * (2 : ℤ) ^ (1 + d) := by
              rw [hd, show v j + 1 + d = v j + (1 + d) by omega, pow_add]; push_cast; rfl
            rw [hstep_eq, hpow]; ring
          rw [show 1 + d = d + 1 by omega, pow_succ', mul_assoc] at h2eq; omega
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show vA + 1 ≤ v j by omega)
          have h2eq : rhs = (2 : ℤ) ^ (1 + d) * (x (j + 1) : ℤ) := by
            apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
            have hpow : ((2 ^ v j : ℕ) : ℤ) = ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (1 + d) := by
              rw [hd, show vA + 1 + d = vA + (1 + d) by omega, pow_add]; push_cast; rfl
            rw [← hstep_eq, hpow]; ring
          rw [show 1 + d = d + 1 by omega, pow_succ', mul_assoc] at h2eq; omega
      have hxj1_eq : (x (j + 1) : ℤ) = rhs := by
        apply mul_left_cancel₀ (show ((2 ^ vA : ℕ) : ℤ) ≠ 0 by positivity)
        rw [hv_eq] at hstep_eq; exact hstep_eq
      exact ⟨hAj1_neg, hAj1_odd, le_of_lt hAj1_strict, fun _ => hAj1_strict, hVj1_lt, hxj1_eq⟩
  obtain ⟨hAk_neg, _, _, hAk_strict_fn, hVk_lt, hxk_eq⟩ := hmain k le_rfl
  have hAk_strict := hAk_strict_fn hk
  set Ak : ℤ := negQLowerOrbit q A'₀ k
  set Vk : ℕ := negQLowerShift q A'₀ k
  have hVk_ge1 : 1 ≤ Vk := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hprev := hmain (k - 1) (by omega)
    have hv1 := (negQLowerOrbit_step hq hqodd A'₀ (k - 1) hprev.1 hprev.2.1).1
    dsimp only [Vk]; rw [hk1]; simp only [negQLowerShift]; omega
  have hAk_lt : Ak.natAbs < 2 ^ (b₀ + r - Vk) := by
    have hmul : 2 ^ Vk * Ak.natAbs < 2 ^ Vk * 2 ^ (b₀ + r - Vk) := by
      have hpow : 2 ^ Vk * 2 ^ (b₀ + r - Vk) = 2 ^ r * 2 ^ b₀ := by
        rw [← pow_add, show Vk + (b₀ + r - Vk) = b₀ + r by omega, pow_add, Nat.mul_comm]
      calc 2 ^ Vk * Ak.natAbs < q ^ k * 2 ^ b₀ := hAk_strict
        _ < 2 ^ r * 2 ^ b₀ := Nat.mul_lt_mul_of_pos_right hr_strict (Nat.pow_pos (by decide))
        _ = 2 ^ Vk * 2 ^ (b₀ + r - Vk) := hpow.symm
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiff_eq : (2 : ℤ) ^ (b₀ + r - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * ((B₀ + 1 : ℕ) : ℤ)) = A'₀ - Ak := by
    have hpow : (2 : ℤ) ^ (b₀ + r - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ (b₀ + r) := by
      rw [← pow_add, show b₀ + r - Vk + Vk = b₀ + r by omega]
    have hxk0 : Ak + (2 : ℤ) ^ (b₀ + r - Vk) * ((q : ℤ) ^ k * ((B₀ + 1 : ℕ) : ℤ)) =
        A'₀ + (2 : ℤ) ^ (b₀ + r) * ((B₀ + 1 : ℕ) : ℤ) := by rw [← hxk_eq, hcyc, hx0_z]
    calc (2 : ℤ) ^ (b₀ + r - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * ((B₀ + 1 : ℕ) : ℤ))
        = (2 : ℤ) ^ (b₀ + r - Vk) * ((q : ℤ) ^ k * ((B₀ + 1 : ℕ) : ℤ)) -
            ((2 : ℤ) ^ (b₀ + r - Vk) * (2 : ℤ) ^ Vk) * ((B₀ + 1 : ℕ) : ℤ) := by ring
      _ = (2 : ℤ) ^ (b₀ + r - Vk) * ((q : ℤ) ^ k * ((B₀ + 1 : ℕ) : ℤ)) -
            (2 : ℤ) ^ (b₀ + r) * ((B₀ + 1 : ℕ) : ℤ) := by rw [hpow]
      _ = A'₀ - Ak := by linarith
  have hdiff_abs : 2 ^ (b₀ + r - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * (B₀ + 1)) = (A'₀ - Ak).natAbs := by
    have hnatB : ((B₀ + 1 : ℕ) : ℤ).natAbs = B₀ + 1 := Int.natAbs_natCast (B₀ + 1)
    have := congrArg Int.natAbs hdiff_eq
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, hnatB] at this; simpa using this
  by_cases hVk_le : Vk ≤ r
  · have hoddq : ((q : ℤ) ^ k) % 2 ≠ 0 := by
      have : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
      have : ((q ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
      simpa using (show ((q ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
    have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hVk_ge1
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
    have hge1 : 1 ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := Int.natAbs_pos.mpr (by intro h0; omega)
    have hlhs : 2 ^ (b₀ + r - Vk) ≤ (A'₀ - Ak).natAbs := by
      rw [← hdiff_abs]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hge1 (Nat.succ_pos B₀))
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + r - Vk) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have h2r_le : 2 ^ r ≤ 2 ^ (Vk - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2Vk : 2 ^ Vk = 2 * 2 ^ (Vk - 1) := by
      have : Vk = (Vk - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiff_ge : 2 ^ (Vk - 1) ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
      have hlt_z : (q : ℤ) ^ k < (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast lt_of_lt_of_le hr_strict h2r_le
      have h2Vk_z : (2 : ℤ) ^ Vk = 2 * (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast h2Vk
      have hsub : (2 : ℤ) ^ (Vk - 1) ≤ (2 : ℤ) ^ Vk - (q : ℤ) ^ k := by linarith
      have habs_eq : ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs = ((2 : ℤ) ^ Vk - (q : ℤ) ^ k).natAbs := by
        rw [← Int.natAbs_neg]; congr 1; ring
      have hnat : ((2 ^ (Vk - 1) : ℕ) : ℤ) ≤ (2 : ℤ) ^ Vk - (q : ℤ) ^ k := by simpa using hsub
      rw [habs_eq]; omega
    have hpow_cancel : 2 ^ (b₀ + r - Vk) * 2 ^ (Vk - 1) = 2 ^ (b₀ + r - 1) := by rw [← pow_add]; congr 1; omega
    have hlhs : 2 ^ (b₀ + r - 1) ≤ (A'₀ - Ak).natAbs := by
      rw [← hdiff_abs, ← hpow_cancel]
      exact Nat.mul_le_mul_left _ (le_trans hdiff_ge (Nat.le_mul_of_pos_right _ (Nat.succ_pos B₀)))
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (b₀ + r - Vk) ≤ 2 ^ (b₀ + r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

def posQLowerOrbit (q A₀ : ℕ) : ℕ → ℕ
  | 0 => A₀
  | j + 1 => stripTwos (q * posQLowerOrbit q A₀ j + 1)

def posQLowerShift (q A₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => posQLowerShift q A₀ j + twoVal (q * posQLowerOrbit q A₀ j + 1)

/-- **UNIVERSAL ALL-ODD-`q` `0`-RUN ENTROPY BOUND (`∀ q ≥ 3` Odd, `∀ k ≥ 1`)**:
In EVERY positive odd `k`-step `q x + 1` cycle (`k ≥ 1`, `x k = x 0`), EVERY internal binary `0`-run
`z₀` (`x 0 = A₀ + 2^{bitLen A₀ + z₀} * B₀`) MUST satisfy **`2 ^ z₀ < (q + 1) ^ k`**!
(Specializes to `z₀ ≤ 2k - 1` at `q = 3`, `2^{z₀} < 6^k` at `q = 5`, etc.!) -/
theorem all_odd_q_plus_cycle_zero_run_pow2_lt_qsucc_powk {q k z₀ A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hk : 1 ≤ k)
    (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    (hA0pos : 0 < A₀) (hA0odd : A₀ % 2 = 1) (hB0pos : 0 < B₀)
    (hx0 : x 0 = A₀ + 2 ^ (bitLen A₀ + z₀) * B₀) :
    2 ^ z₀ < (q + 1) ^ k := by
  by_contra hge; push Not at hge
  set b₀ := bitLen A₀
  have hA0lt : A₀ < 2 ^ b₀ := (bitLen_bounds hA0pos).2.2
  have hz_ge2 : 2 ≤ z₀ := by
    by_contra hlt; have hz1 : z₀ ≤ 1 := by omega
    have h2le2 : 2 ^ z₀ ≤ 2 := le_trans (Nat.pow_le_pow_right (by decide) hz1) (by decide)
    have hqge4 : 4 ≤ (q + 1) ^ k := le_trans (by rw [pow_one]; omega : 4 ≤ (q + 1) ^ 1) (Nat.pow_le_pow_right (by omega) hk)
    omega
  have hmain : ∀ j ≤ k,
      0 < posQLowerOrbit q A₀ j ∧ posQLowerOrbit q A₀ j % 2 = 1 ∧
      2 ^ posQLowerShift q A₀ j * posQLowerOrbit q A₀ j < (q + 1) ^ j * 2 ^ b₀ ∧
      posQLowerShift q A₀ j < b₀ + z₀ ∧
      x j = posQLowerOrbit q A₀ j + 2 ^ (b₀ + z₀ - posQLowerShift q A₀ j) * (q ^ j * B₀) := by
    intro j; induction j with
    | zero =>
      intro _
      simp only [posQLowerOrbit, posQLowerShift, pow_zero, one_mul, Nat.sub_zero]
      exact ⟨hA0pos, hA0odd, hA0lt, by omega, hx0⟩
    | succ j ih =>
      intro hjk
      obtain ⟨hAj_pos, hAj_odd, hAj_lt, hVj_lt, hxj_eq⟩ := ih (by omega)
      set a := posQLowerOrbit q A₀ j
      obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (show 0 < q * a + 1 by omega)
      set vA := twoVal (q * a + 1)
      change 2 ^ vA * posQLowerOrbit q A₀ (j + 1) = q * a + 1 at hpm
      change posQLowerOrbit q A₀ (j + 1) % 2 = 1 at hso
      have ha1_pos : 0 < posQLowerOrbit q A₀ (j + 1) := by omega
      have hAj1_lt : 2 ^ posQLowerShift q A₀ (j + 1) * posQLowerOrbit q A₀ (j + 1) < (q + 1) ^ (j + 1) * 2 ^ b₀ := by
        change 2 ^ (posQLowerShift q A₀ j + vA) * posQLowerOrbit q A₀ (j + 1) < _
        rw [pow_add, mul_assoc, hpm, pow_succ']
        have h1 : q * a + 1 ≤ (q + 1) * a := by nlinarith
        have h2 := Nat.mul_le_mul_left (2 ^ posQLowerShift q A₀ j) h1
        have h3 : 2 ^ posQLowerShift q A₀ j * ((q + 1) * a) = (q + 1) * (2 ^ posQLowerShift q A₀ j * a) := by ring
        have h4 := Nat.mul_lt_mul_of_pos_left hAj_lt (by omega : 0 < q + 1)
        have h5 : (q + 1) * ((q + 1) ^ j * 2 ^ b₀) = (q + 1) * (q + 1) ^ j * 2 ^ b₀ := by ring
        omega
      have hVj1_lt : posQLowerShift q A₀ (j + 1) < b₀ + z₀ := by
        have hqle : (q + 1) ^ (j + 1) ≤ (q + 1) ^ k := Nat.pow_le_pow_right (by omega) hjk
        have hpow_lt : 2 ^ posQLowerShift q A₀ (j + 1) < 2 ^ (b₀ + z₀) := by
          calc 2 ^ posQLowerShift q A₀ (j + 1)
              ≤ 2 ^ posQLowerShift q A₀ (j + 1) * posQLowerOrbit q A₀ (j + 1) := Nat.le_mul_of_pos_right _ ha1_pos
            _ < (q + 1) ^ (j + 1) * 2 ^ b₀ := hAj1_lt
            _ ≤ (q + 1) ^ k * 2 ^ b₀ := Nat.mul_le_mul_right _ hqle
            _ ≤ 2 ^ z₀ * 2 ^ b₀ := Nat.mul_le_mul_right _ hge
            _ = 2 ^ (b₀ + z₀) := by rw [Nat.mul_comm, ← pow_add]
        by_contra hge2
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show b₀ + z₀ ≤ posQLowerShift q A₀ (j + 1) by omega)
        omega
      set rhs := posQLowerOrbit q A₀ (j + 1) + 2 ^ (b₀ + z₀ - posQLowerShift q A₀ (j + 1)) * (q ^ (j + 1) * B₀)
      have hqxj1 : q * x j + 1 = 2 ^ vA * rhs := by
        have hexp : 2 ^ vA * 2 ^ (b₀ + z₀ - posQLowerShift q A₀ (j + 1)) = 2 ^ (b₀ + z₀ - posQLowerShift q A₀ j) := by
          rw [← pow_add]; congr 1
          change vA + (b₀ + z₀ - (posQLowerShift q A₀ j + vA)) = _
          change posQLowerShift q A₀ j + vA < b₀ + z₀ at hVj1_lt; omega
        dsimp only [rhs]
        calc q * x j + 1
            = (q * a + 1) + 2 ^ (b₀ + z₀ - posQLowerShift q A₀ j) * (q * (q ^ j * B₀)) := by rw [hxj_eq]; ring
          _ = 2 ^ vA * posQLowerOrbit q A₀ (j + 1) +
                2 ^ vA * 2 ^ (b₀ + z₀ - posQLowerShift q A₀ (j + 1)) * (q ^ (j + 1) * B₀) := by
                rw [← hpm, ← hexp, pow_succ']; ring
          _ = 2 ^ vA * (posQLowerOrbit q A₀ (j + 1) +
                2 ^ (b₀ + z₀ - posQLowerShift q A₀ (j + 1)) * (q ^ (j + 1) * B₀)) := by ring
      have hrhs_odd : rhs % 2 = 1 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b₀ + z₀ - posQLowerShift q A₀ (j + 1) by omega)
        dsimp only [rhs]; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
      have hx_next_odd := (hchain.1 (j + 1) hjk).2
      rw [hqxj1] at hx_step
      have h1 := twoVal_unique hx_next_odd hx_step
      have h2 := twoVal_unique hrhs_odd (rfl : 2 ^ vA * rhs = 2 ^ vA * rhs)
      have hxj1_eq : x (j + 1) = rhs := by rw [← h1.2, h2.2]
      exact ⟨ha1_pos, hso, hAj1_lt, hVj1_lt, hxj1_eq⟩
  obtain ⟨hAk_pos, _, hAk_strict, hVk_lt, hxk_eq⟩ := hmain k le_rfl
  set Ak := posQLowerOrbit q A₀ k
  set Vk := posQLowerShift q A₀ k
  have hVk_ge1 : 1 ≤ Vk := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hprev := hmain (k - 1) (by omega)
    set a := posQLowerOrbit q A₀ (k - 1)
    obtain ⟨hpm, _⟩ := twoVal_mul_stripTwos (show 0 < q * a + 1 by omega)
    have hv1 : 1 ≤ twoVal (q * a + 1) := by
      have hqev : (q * a + 1) % 2 = 0 := by rw [Nat.add_mod, Nat.mul_mod, hqodd, hprev.2.1]
      by_contra h0; have hv0 : twoVal (q * a + 1) = 0 := by omega
      rw [hv0, pow_zero, one_mul] at hpm; omega
    dsimp only [Vk]; rw [hk1]; simp only [posQLowerShift]
    change 1 ≤ posQLowerShift q A₀ (k - 1) + twoVal (q * a + 1); omega
  have hAk_lt : Ak < 2 ^ (b₀ + z₀ - Vk) := by
    have hmul : 2 ^ Vk * Ak < 2 ^ Vk * 2 ^ (b₀ + z₀ - Vk) := by
      have hpow : 2 ^ Vk * 2 ^ (b₀ + z₀ - Vk) = 2 ^ z₀ * 2 ^ b₀ := by
        rw [← pow_add, show Vk + (b₀ + z₀ - Vk) = b₀ + z₀ by omega, pow_add, Nat.mul_comm]
      calc 2 ^ Vk * Ak < (q + 1) ^ k * 2 ^ b₀ := hAk_strict
        _ ≤ 2 ^ z₀ * 2 ^ b₀ := Nat.mul_le_mul_right _ hge
        _ = 2 ^ Vk * 2 ^ (b₀ + z₀ - Vk) := hpow.symm
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiff_eq : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ)) = (A₀ : ℤ) - (Ak : ℤ) := by
    have hpow : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ (b₀ + z₀) := by
      rw [← pow_add, show b₀ + z₀ - Vk + Vk = b₀ + z₀ by omega]
    have hxk0_nat : Ak + 2 ^ (b₀ + z₀ - Vk) * (q ^ k * B₀) = A₀ + 2 ^ (b₀ + z₀) * B₀ := by rw [← hxk_eq, hcyc, hx0]
    have hxk0 : (Ak : ℤ) + (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) = (A₀ : ℤ) + (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by
      exact_mod_cast hxk0_nat
    calc (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ))
        = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - ((2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk) * (B₀ : ℤ) := by ring
      _ = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by rw [hpow]
      _ = (A₀ : ℤ) - (Ak : ℤ) := by linarith
  have hdiff_abs : 2 ^ (b₀ + z₀ - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀) = ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
    have := congrArg Int.natAbs hdiff_eq
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at this; simpa using this
  by_cases hVk_le : Vk ≤ z₀
  · have hoddq : ((q : ℤ) ^ k) % 2 ≠ 0 := by
      have : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
      have : ((q ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
      simpa using (show ((q ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
    have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hVk_ge1
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
    have hge1 : 1 ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := Int.natAbs_pos.mpr (by intro h0; omega)
    have hlhs : 2 ^ (b₀ + z₀ - Vk) ≤ ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
      rw [← hdiff_abs]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hge1 hB0pos)
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - Vk) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hqlt : q ^ k < (q + 1) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    have h2z_le : 2 ^ z₀ ≤ 2 ^ (Vk - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2Vk : 2 ^ Vk = 2 * 2 ^ (Vk - 1) := by
      have : Vk = (Vk - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiff_ge : 2 ^ (Vk - 1) ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
      have hlt_z : (q : ℤ) ^ k < (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hqlt hge) h2z_le
      have h2Vk_z : (2 : ℤ) ^ Vk = 2 * (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast h2Vk
      have hsub : (2 : ℤ) ^ (Vk - 1) ≤ (2 : ℤ) ^ Vk - (q : ℤ) ^ k := by linarith
      have habs_eq : ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs = ((2 : ℤ) ^ Vk - (q : ℤ) ^ k).natAbs := by
        rw [← Int.natAbs_neg]; congr 1; ring
      have hnat : ((2 ^ (Vk - 1) : ℕ) : ℤ) ≤ (2 : ℤ) ^ Vk - (q : ℤ) ^ k := by simpa using hsub
      rw [habs_eq]; omega
    have hpow_cancel : 2 ^ (b₀ + z₀ - Vk) * 2 ^ (Vk - 1) = 2 ^ (b₀ + z₀ - 1) := by rw [← pow_add]; congr 1; omega
    have hlhs : 2 ^ (b₀ + z₀ - 1) ≤ ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
      rw [← hdiff_abs, ← hpow_cancel]
      exact Nat.mul_le_mul_left _ (le_trans hdiff_ge (Nat.le_mul_of_pos_right _ hB0pos))
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (b₀ + z₀ - Vk) ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

def minusQLowerOrbit (q A₀ : ℕ) : ℕ → ℕ
  | 0 => A₀
  | j + 1 => stripTwos (q * minusQLowerOrbit q A₀ j - 1)

def minusQLowerShift (q A₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => minusQLowerShift q A₀ j + twoVal (q * minusQLowerOrbit q A₀ j - 1)

/-- **UNIVERSAL ALL-ODD-`q` DUAL `q x - 1` `0`-RUN ENTROPY BOUND (`∀ q ≥ 3` Odd, `∀ k ≥ 1`)**:
In EVERY positive odd `k`-step `q x - 1` cycle (`k ≥ 1`, `x k = x 0`), EVERY internal `0`-run `z₀`
satisfies **`2 ^ z₀ < q ^ k`**! -/
theorem all_odd_q_minus_cycle_zero_run_pow2_lt_qpowk {q k z₀ A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hk : 1 ≤ k)
    (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0)
    (hA0pos : 0 < A₀) (hA0odd : A₀ % 2 = 1) (hB0pos : 0 < B₀)
    (hx0 : x 0 = A₀ + 2 ^ (bitLen A₀ + z₀) * B₀) :
    2 ^ z₀ < q ^ k := by
  by_contra hge; push Not at hge
  have hz_strict : q ^ k < 2 ^ z₀ := by
    have hne : q ^ k ≠ 2 ^ z₀ := by
      intro heq
      have hodd : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
      by_cases hz0 : z₀ = 0
      · rw [hz0] at heq; have : 3 ≤ q ^ k := le_trans (by rw [pow_one]; omega : 3 ≤ q ^ 1) (Nat.pow_le_pow_right (by omega) hk); omega
      · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ z₀ by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ'] at heq; omega
    omega
  set b₀ := bitLen A₀
  have hA0lt : A₀ < 2 ^ b₀ := (bitLen_bounds hA0pos).2.2
  have hz_ge2 : 2 ≤ z₀ := by
    by_contra hlt; have hz1 : z₀ ≤ 1 := by omega
    have h2le2 : 2 ^ z₀ ≤ 2 := le_trans (Nat.pow_le_pow_right (by decide) hz1) (by decide)
    have hqge3 : 3 ≤ q ^ k := le_trans (by rw [pow_one]; omega : 3 ≤ q ^ 1) (Nat.pow_le_pow_right (by omega) hk)
    omega
  have hmain : ∀ j ≤ k,
      0 < minusQLowerOrbit q A₀ j ∧ minusQLowerOrbit q A₀ j % 2 = 1 ∧
      2 ^ minusQLowerShift q A₀ j * minusQLowerOrbit q A₀ j < q ^ j * 2 ^ b₀ ∧
      minusQLowerShift q A₀ j < b₀ + z₀ ∧
      x j = minusQLowerOrbit q A₀ j + 2 ^ (b₀ + z₀ - minusQLowerShift q A₀ j) * (q ^ j * B₀) := by
    intro j; induction j with
    | zero =>
      intro _
      simp only [minusQLowerOrbit, minusQLowerShift, pow_zero, one_mul, Nat.sub_zero]
      exact ⟨hA0pos, hA0odd, hA0lt, by omega, hx0⟩
    | succ j ih =>
      intro hjk
      obtain ⟨hAj_pos, hAj_odd, hAj_lt, hVj_lt, hxj_eq⟩ := ih (by omega)
      set a := minusQLowerOrbit q A₀ j
      have hqa_ge3 : 3 ≤ q * a := by nlinarith
      obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (show 0 < q * a - 1 by omega)
      set vA := twoVal (q * a - 1)
      change 2 ^ vA * minusQLowerOrbit q A₀ (j + 1) = q * a - 1 at hpm
      change minusQLowerOrbit q A₀ (j + 1) % 2 = 1 at hso
      have ha1_pos : 0 < minusQLowerOrbit q A₀ (j + 1) := by omega
      have hAj1_lt : 2 ^ minusQLowerShift q A₀ (j + 1) * minusQLowerOrbit q A₀ (j + 1) < q ^ (j + 1) * 2 ^ b₀ := by
        change 2 ^ (minusQLowerShift q A₀ j + vA) * minusQLowerOrbit q A₀ (j + 1) < _
        rw [pow_add, mul_assoc, hpm, pow_succ']
        have h1 : q * a - 1 < q * a := by omega
        have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (a := 2) (n := minusQLowerShift q A₀ j) (by decide))
        have h3 : 2 ^ minusQLowerShift q A₀ j * (q * a) = q * (2 ^ minusQLowerShift q A₀ j * a) := by ring
        have h4 := Nat.mul_lt_mul_of_pos_left hAj_lt (by omega : 0 < q)
        have h5 : q * (q ^ j * 2 ^ b₀) = q * q ^ j * 2 ^ b₀ := by ring
        omega
      have hVj1_lt : minusQLowerShift q A₀ (j + 1) < b₀ + z₀ := by
        have hqle : q ^ (j + 1) ≤ q ^ k := Nat.pow_le_pow_right (by omega) hjk
        have hpow_lt : 2 ^ minusQLowerShift q A₀ (j + 1) < 2 ^ (b₀ + z₀) := by
          calc 2 ^ minusQLowerShift q A₀ (j + 1)
              ≤ 2 ^ minusQLowerShift q A₀ (j + 1) * minusQLowerOrbit q A₀ (j + 1) := Nat.le_mul_of_pos_right _ ha1_pos
            _ < q ^ (j + 1) * 2 ^ b₀ := hAj1_lt
            _ ≤ q ^ k * 2 ^ b₀ := Nat.mul_le_mul_right _ hqle
            _ < 2 ^ z₀ * 2 ^ b₀ := Nat.mul_lt_mul_of_pos_right hz_strict (Nat.pow_pos (by decide))
            _ = 2 ^ (b₀ + z₀) := by rw [Nat.mul_comm, ← pow_add]
        by_contra hge2
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show b₀ + z₀ ≤ minusQLowerShift q A₀ (j + 1) by omega)
        omega
      set rhs := minusQLowerOrbit q A₀ (j + 1) + 2 ^ (b₀ + z₀ - minusQLowerShift q A₀ (j + 1)) * (q ^ (j + 1) * B₀)
      have hqxj1 : q * x j - 1 = 2 ^ vA * rhs := by
        have hexp : 2 ^ vA * 2 ^ (b₀ + z₀ - minusQLowerShift q A₀ (j + 1)) = 2 ^ (b₀ + z₀ - minusQLowerShift q A₀ j) := by
          rw [← pow_add]; congr 1
          change vA + (b₀ + z₀ - (minusQLowerShift q A₀ j + vA)) = _
          change minusQLowerShift q A₀ j + vA < b₀ + z₀ at hVj1_lt; omega
        have hmulq : q * (2 ^ (b₀ + z₀ - minusQLowerShift q A₀ j) * (q ^ j * B₀)) =
            2 ^ (b₀ + z₀ - minusQLowerShift q A₀ j) * (q * (q ^ j * B₀)) := by ring
        dsimp only [rhs]
        calc q * x j - 1
            = (q * a - 1) + 2 ^ (b₀ + z₀ - minusQLowerShift q A₀ j) * (q * (q ^ j * B₀)) := by
                rw [hxj_eq, Nat.mul_add, hmulq]; omega
          _ = 2 ^ vA * minusQLowerOrbit q A₀ (j + 1) +
                2 ^ vA * 2 ^ (b₀ + z₀ - minusQLowerShift q A₀ (j + 1)) * (q ^ (j + 1) * B₀) := by
                rw [← hpm, ← hexp, pow_succ']; ring
          _ = 2 ^ vA * (minusQLowerOrbit q A₀ (j + 1) +
                2 ^ (b₀ + z₀ - minusQLowerShift q A₀ (j + 1)) * (q ^ (j + 1) * B₀)) := by ring
      have hrhs_odd : rhs % 2 = 1 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b₀ + z₀ - minusQLowerShift q A₀ (j + 1) by omega)
        dsimp only [rhs]; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
      have hx_next_odd := (hchain.1 (j + 1) hjk).2
      rw [hqxj1] at hx_step
      have h1 := twoVal_unique hx_next_odd hx_step
      have h2 := twoVal_unique hrhs_odd (rfl : 2 ^ vA * rhs = 2 ^ vA * rhs)
      have hxj1_eq : x (j + 1) = rhs := by rw [← h1.2, h2.2]
      exact ⟨ha1_pos, hso, hAj1_lt, hVj1_lt, hxj1_eq⟩
  obtain ⟨hAk_pos, _, hAk_strict, hVk_lt, hxk_eq⟩ := hmain k le_rfl
  set Ak := minusQLowerOrbit q A₀ k
  set Vk := minusQLowerShift q A₀ k
  have hVk_ge1 : 1 ≤ Vk := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hprev := hmain (k - 1) (by omega)
    set a := minusQLowerOrbit q A₀ (k - 1)
    have hqa_ge3 : 3 ≤ q * a := by nlinarith [hprev.1]
    obtain ⟨hpm, _⟩ := twoVal_mul_stripTwos (show 0 < q * a - 1 by omega)
    have hv1 : 1 ≤ twoVal (q * a - 1) := by
      have hqodd_a : (q * a) % 2 = 1 := by rw [Nat.mul_mod, hqodd, hprev.2.1]
      by_contra h0; have hv0 : twoVal (q * a - 1) = 0 := by omega
      rw [hv0, pow_zero, one_mul] at hpm; omega
    dsimp only [Vk]; rw [hk1]; simp only [minusQLowerShift]
    change 1 ≤ minusQLowerShift q A₀ (k - 1) + twoVal (q * a - 1); omega
  have hAk_lt : Ak < 2 ^ (b₀ + z₀ - Vk) := by
    have hmul : 2 ^ Vk * Ak < 2 ^ Vk * 2 ^ (b₀ + z₀ - Vk) := by
      have hpow : 2 ^ Vk * 2 ^ (b₀ + z₀ - Vk) = 2 ^ z₀ * 2 ^ b₀ := by
        rw [← pow_add, show Vk + (b₀ + z₀ - Vk) = b₀ + z₀ by omega, pow_add, Nat.mul_comm]
      calc 2 ^ Vk * Ak < q ^ k * 2 ^ b₀ := hAk_strict
        _ < 2 ^ z₀ * 2 ^ b₀ := Nat.mul_lt_mul_of_pos_right hz_strict (Nat.pow_pos (by decide))
        _ = 2 ^ Vk * 2 ^ (b₀ + z₀ - Vk) := hpow.symm
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiff_eq : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ)) = (A₀ : ℤ) - (Ak : ℤ) := by
    have hpow : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ (b₀ + z₀) := by
      rw [← pow_add, show b₀ + z₀ - Vk + Vk = b₀ + z₀ by omega]
    have hxk0_nat : Ak + 2 ^ (b₀ + z₀ - Vk) * (q ^ k * B₀) = A₀ + 2 ^ (b₀ + z₀) * B₀ := by rw [← hxk_eq, hcyc, hx0]
    have hxk0 : (Ak : ℤ) + (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) = (A₀ : ℤ) + (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by
      exact_mod_cast hxk0_nat
    calc (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ))
        = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - ((2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk) * (B₀ : ℤ) := by ring
      _ = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by rw [hpow]
      _ = (A₀ : ℤ) - (Ak : ℤ) := by linarith
  have hdiff_abs : 2 ^ (b₀ + z₀ - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀) = ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
    have := congrArg Int.natAbs hdiff_eq
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at this; simpa using this
  by_cases hVk_le : Vk ≤ z₀
  · have hoddq : ((q : ℤ) ^ k) % 2 ≠ 0 := by
      have : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
      have : ((q ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
      simpa using (show ((q ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
    have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hVk_ge1
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
    have hge1 : 1 ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := Int.natAbs_pos.mpr (by intro h0; omega)
    have hlhs : 2 ^ (b₀ + z₀ - Vk) ≤ ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
      rw [← hdiff_abs]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hge1 hB0pos)
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - Vk) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have h2z_le : 2 ^ z₀ ≤ 2 ^ (Vk - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2Vk : 2 ^ Vk = 2 * 2 ^ (Vk - 1) := by
      have : Vk = (Vk - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiff_ge : 2 ^ (Vk - 1) ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
      have hlt_z : (q : ℤ) ^ k < (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast lt_of_lt_of_le hz_strict h2z_le
      have h2Vk_z : (2 : ℤ) ^ Vk = 2 * (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast h2Vk
      have hsub : (2 : ℤ) ^ (Vk - 1) ≤ (2 : ℤ) ^ Vk - (q : ℤ) ^ k := by linarith
      have habs_eq : ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs = ((2 : ℤ) ^ Vk - (q : ℤ) ^ k).natAbs := by
        rw [← Int.natAbs_neg]; congr 1; ring
      have hnat : ((2 ^ (Vk - 1) : ℕ) : ℤ) ≤ (2 : ℤ) ^ Vk - (q : ℤ) ^ k := by simpa using hsub
      rw [habs_eq]; omega
    have hpow_cancel : 2 ^ (b₀ + z₀ - Vk) * 2 ^ (Vk - 1) = 2 ^ (b₀ + z₀ - 1) := by rw [← pow_add]; congr 1; omega
    have hlhs : 2 ^ (b₀ + z₀ - 1) ≤ ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
      rw [← hdiff_abs, ← hpow_cancel]
      exact Nat.mul_le_mul_left _ (le_trans hdiff_ge (Nat.le_mul_of_pos_right _ hB0pos))
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (b₀ + z₀ - Vk) ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

def qShiftSum (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => qShiftSum v j + v j

def qConst (q : ℕ) (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => q * qConst q v j + 2 ^ qShiftSum v j

/-- **UNIVERSAL ALL-ODD-`q` ZERO-BAKER CYCLE MAGNITUDE BOUND (`∀ q ≥ 3` Odd, `∀ k ≥ 1`)**:
In EVERY positive odd `k`-step `q x + 1` cycle (`k ≥ 1`, `x k = x 0`) and EVERY node `x j` (`j ≤ k`):
$$(q - 2) \cdot 2 ^ k \cdot x_j \;<\; 2 \cdot q ^ {2 k}!!$$ -/
theorem all_odd_q_plus_cycle_zero_baker_magnitude {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0) :
    ∀ j ≤ k, (q - 2) * 2 ^ k * x j < 2 * q ^ (2 * k) := by
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrChain q y u k → y k = y 0 →
      (q - 2) * 2 ^ k * y 0 < 2 * q ^ (2 * k) := by
    intro y u hch hyc
    have htel : ∀ j ≤ k,
        j ≤ qShiftSum u j ∧
        2 ^ qShiftSum u j * y j = q ^ j * y 0 + qConst q u j ∧
        (1 ≤ j → 0 < qConst q u j) ∧
        (q - 2) * qConst q u j ≤ 2 ^ (qShiftSum u j - j) * (q ^ j - 2 ^ j) := by
      intro j; induction j with
      | zero => intro _; simp [qShiftSum, qConst]
      | succ j ih =>
        intro hjk
        obtain ⟨hjle, heq, _, hCle⟩ := ih (by omega)
        obtain ⟨hv1, hstep⟩ := hch.2 j (by omega)
        have h2leq : 2 ^ j ≤ q ^ j := Nat.pow_le_pow_left (by omega) j
        have h2leq' : 2 ^ (j + 1) ≤ q ^ (j + 1) := Nat.pow_le_pow_left (by omega) (j + 1)
        refine ⟨by simp only [qShiftSum]; omega, ?_, ?_, ?_⟩
        · simp only [qShiftSum, qConst]
          calc 2 ^ (qShiftSum u j + u j) * y (j + 1)
              = 2 ^ qShiftSum u j * (2 ^ u j * y (j + 1)) := by rw [pow_add, mul_assoc]
            _ = 2 ^ qShiftSum u j * (q * y j + 1) := by rw [hstep]
            _ = q * (2 ^ qShiftSum u j * y j) + 2 ^ qShiftSum u j := by ring
            _ = q * (q ^ j * y 0 + qConst q u j) + 2 ^ qShiftSum u j := by rw [heq]
            _ = q ^ (j + 1) * y 0 + (q * qConst q u j + 2 ^ qShiftSum u j) := by rw [pow_succ']; ring
        · intro _; simp only [qConst]; have := Nat.pow_pos (a := 2) (n := qShiftSum u j) (by decide); omega
        · simp only [qConst]
          have hpowV : 2 ^ qShiftSum u j = 2 ^ (qShiftSum u j - j) * 2 ^ j := by
            rw [← pow_add, show qShiftSum u j - j + j = qShiftSum u j by omega]
          have hmid : (q - 2) * (q * qConst q u j + 2 ^ qShiftSum u j) ≤
              2 ^ (qShiftSum u j - j) * (q ^ (j + 1) - 2 ^ (j + 1)) := by
            have h1 : (q - 2) * (q * qConst q u j + 2 ^ qShiftSum u j) =
                q * ((q - 2) * qConst q u j) + (q - 2) * (2 ^ (qShiftSum u j - j) * 2 ^ j) := by
              rw [hpowV]; ring
            have h2 := Nat.mul_le_mul_left q hCle
            have hident : q * (2 ^ (qShiftSum u j - j) * (q ^ j - 2 ^ j)) + (q - 2) * (2 ^ (qShiftSum u j - j) * 2 ^ j) =
                2 ^ (qShiftSum u j - j) * (q ^ (j + 1) - 2 ^ (j + 1)) := by
              zify [show 2 ≤ q by omega, h2leq, h2leq']; rw [pow_succ', pow_succ']; ring
            omega
          have hmono : 2 ^ (qShiftSum u j - j) ≤ 2 ^ (qShiftSum u (j + 1) - (j + 1)) :=
            Nat.pow_le_pow_right (by decide) (by simp only [qShiftSum]; omega)
          exact le_trans hmid (Nat.mul_le_mul_right _ hmono)
    obtain ⟨hkV, heq, hCpos_fn, hCle⟩ := htel k le_rfl
    have hCpos : 0 < qConst q u k := hCpos_fn hk
    rw [hyc] at heq
    set Vk := qShiftSum u k
    set Ck := qConst q u k
    have hy0pos : 0 < y 0 := (hch.1 0 (Nat.zero_le k)).1
    have hqlt2V : q ^ k < 2 ^ Vk := by
      by_contra hle; push Not at hle
      have : 2 ^ Vk * y 0 ≤ q ^ k * y 0 := Nat.mul_le_mul_right _ hle
      omega
    have hdiff_eq : (2 ^ Vk - q ^ k) * y 0 = Ck := by
      have h1 : (2 ^ Vk - q ^ k) * y 0 + q ^ k * y 0 = 2 ^ Vk * y 0 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hqlt2V)]
      omega
    have h2powV : 2 ^ k * 2 ^ (Vk - k) = 2 ^ Vk := by rw [← pow_add, show k + (Vk - k) = Vk by omega]
    have hqsq : q ^ k * q ^ k = q ^ (2 * k) := by rw [← pow_add]; congr 1; omega
    have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    by_cases hbig : 2 * q ^ k ≤ 2 ^ Vk
    · have h2Vk : 2 ^ Vk = 2 * 2 ^ (Vk - 1) := by
        have : Vk = (Vk - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hdiff_big : 2 ^ (Vk - 1) ≤ 2 ^ Vk - q ^ k := by omega
      have hmul1 : 2 ^ (Vk - 1) * ((q - 2) * y 0) ≤ 2 ^ (Vk - k) * (q ^ k - 2 ^ k) := by
        calc 2 ^ (Vk - 1) * ((q - 2) * y 0)
            = (q - 2) * (2 ^ (Vk - 1) * y 0) := by ring
          _ ≤ (q - 2) * ((2 ^ Vk - q ^ k) * y 0) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdiff_big)
          _ = (q - 2) * Ck := by rw [hdiff_eq]
          _ ≤ 2 ^ (Vk - k) * (q ^ k - 2 ^ k) := hCle
      have hmul2 : 2 ^ (Vk - 1) * ((q - 2) * 2 ^ k * y 0) ≤ 2 ^ (Vk - 1) * (2 * (q ^ k - 2 ^ k)) := by
        calc 2 ^ (Vk - 1) * ((q - 2) * 2 ^ k * y 0)
            = 2 ^ k * (2 ^ (Vk - 1) * ((q - 2) * y 0)) := by ring
          _ ≤ 2 ^ k * (2 ^ (Vk - k) * (q ^ k - 2 ^ k)) := Nat.mul_le_mul_left _ hmul1
          _ = (2 ^ k * 2 ^ (Vk - k)) * (q ^ k - 2 ^ k) := by ring
          _ = 2 ^ Vk * (q ^ k - 2 ^ k) := by rw [h2powV]
          _ = 2 ^ (Vk - 1) * (2 * (q ^ k - 2 ^ k)) := by rw [h2Vk]; ring
      have hle_small : (q - 2) * 2 ^ k * y 0 ≤ 2 * (q ^ k - 2 ^ k) :=
        Nat.le_of_mul_le_mul_left hmul2 (Nat.pow_pos (by decide))
      have hqk_le : q ^ k ≤ q ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
    · have hy_le : (q - 2) * y 0 ≤ 2 ^ (Vk - k) * (q ^ k - 2 ^ k) := by
        calc (q - 2) * y 0 ≤ (q - 2) * ((2 ^ Vk - q ^ k) * y 0) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
          _ = (q - 2) * Ck := by rw [hdiff_eq]
          _ ≤ 2 ^ (Vk - k) * (q ^ k - 2 ^ k) := hCle
      calc (q - 2) * 2 ^ k * y 0
          = 2 ^ k * ((q - 2) * y 0) := by ring
        _ ≤ 2 ^ k * (2 ^ (Vk - k) * (q ^ k - 2 ^ k)) := Nat.mul_le_mul_left _ hy_le
        _ = (2 ^ k * 2 ^ (Vk - k)) * (q ^ k - 2 ^ k) := by ring
        _ = 2 ^ Vk * (q ^ k - 2 ^ k) := by rw [h2powV]
        _ ≤ 2 ^ Vk * q ^ k := Nat.mul_le_mul_left _ (Nat.sub_le (q ^ k) (2 ^ k))
        _ < (2 * q ^ k) * q ^ k := Nat.mul_lt_mul_of_pos_right (by omega) hqk_pos
        _ = 2 * q ^ (2 * k) := by rw [mul_assoc, hqsq]
  intro j hjk
  by_cases hjeq : j = k
  · rw [hjeq, hcyc]; exact hzero x v hchain hcyc
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc
    · obtain ⟨hrot_ch, hrot_cyc, hrot_0⟩ := posQSyrChain_rotate (j := j) (by omega) (by omega) hchain hcyc
      have hres := hzero _ _ hrot_ch hrot_cyc
      rw [hrot_0] at hres; exact hres

/-- **UNIVERSAL FERMAT-`q` (`q = 2^s + 1`, `s ≥ 1`) TRAILING-ONES BOUND (`∀ s ≥ 1, ∀ k ≥ 1`)**:
For EVERY Fermat-type multiplier `q = 2^s + 1` (`3, 5, 9, 17, 33, ...`) and EVERY positive odd
`k`-step `q x + 1` cycle (`k ≥ 1`, `x k = x 0`), EVERY node `x j` satisfies **`twoVal (x j + 1) ≤ s * k`**! -/
theorem fermat_q_trailing_ones_le_sk {s k : ℕ} {x v : ℕ → ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hchain : PosQSyrChain (2 ^ s + 1) x v k) (hcyc : x k = x 0) :
    ∀ j ≤ k, twoVal (x j + 1) ≤ s * k := by
  set q := 2 ^ s + 1
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrChain q y u k → y k = y 0 → twoVal (y 0 + 1) ≤ s * k := by
    intro y u hch hyc
    by_contra hgt; push Not at hgt
    obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (show 0 < y 0 + 1 by omega)
    set m := 2 ^ (twoVal (y 0 + 1) - (s * k + 1)) * stripTwos (y 0 + 1)
    have hmpos : 0 < m := by dsimp only [m]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hy0_m : y 0 + 1 = 2 ^ (s * k + 1) * m := by
      dsimp only [m]
      rw [← mul_assoc, ← pow_add, show s * k + 1 + (twoVal (y 0 + 1) - (s * k + 1)) = twoVal (y 0 + 1) by omega]
      exact hpm.symm
    have hall : ∀ j ≤ k, y j + 1 = 2 ^ (s * k + 1 - s * j) * (q ^ j * m) := by
      intro j; induction j with
      | zero => intro _; simpa using hy0_m
      | succ j ih =>
        intro hjk
        have hyj := ih (by omega)
        obtain ⟨_, hy_step⟩ := hch.2 j (by omega)
        have hy_next_odd := (hch.1 (j + 1) hjk).2
        have hpow : 2 ^ (s * k + 1 - s * j) = 2 ^ s * 2 ^ (s * k + 1 - s * (j + 1)) := by
          rw [← pow_add]; congr 1
          have h1 : s * (j + 1) ≤ s * k := Nat.mul_le_mul_left s hjk
          rw [Nat.mul_succ] at h1 ⊢; omega
        have hge1 : 1 ≤ 2 ^ (s * k + 1 - s * (j + 1)) * (q ^ (j + 1) * m) :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by dsimp only [q]; exact Nat.succ_pos _)) hmpos)
        set target := 2 ^ (s * k + 1 - s * (j + 1)) * (q ^ (j + 1) * m) - 1
        have htarget_odd : target % 2 = 1 := by
          have hrem1 : 1 ≤ s * k + 1 - s * (j + 1) := by
            have := Nat.mul_le_mul_left s hjk; omega
          dsimp only [target]
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hrem1
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hge1 ⊢; omega
        have hqy1 : q * y j + 1 = 2 ^ s * target := by
          have h1 : q * (y j + 1) = 2 ^ s * (2 ^ (s * k + 1 - s * (j + 1)) * (q ^ (j + 1) * m)) := by
            rw [hyj, hpow, pow_succ']; ring
          have h2 : q * (y j + 1) = (q * y j + 1) + 2 ^ s := by dsimp only [q]; ring
          dsimp only [target]
          have h3 : 2 ^ s * (2 ^ (s * k + 1 - s * (j + 1)) * (q ^ (j + 1) * m) - 1) + 2 ^ s =
              2 ^ s * (2 ^ (s * k + 1 - s * (j + 1)) * (q ^ (j + 1) * m)) := by
            have := Nat.mul_sub_left_distrib (2 ^ s) (2 ^ (s * k + 1 - s * (j + 1)) * (q ^ (j + 1) * m)) 1
            rw [mul_one] at this
            have hle : 2 ^ s ≤ 2 ^ s * (2 ^ (s * k + 1 - s * (j + 1)) * (q ^ (j + 1) * m)) :=
              Nat.le_mul_of_pos_right _ hge1
            omega
          omega
        rw [hqy1] at hy_step
        have h1 := twoVal_unique hy_next_odd hy_step
        have h2 := twoVal_unique htarget_odd (rfl : 2 ^ s * target = 2 ^ s * target)
        have hyeq : y (j + 1) = target := by rw [← h1.2, h2.2]
        rw [hyeq]; dsimp only [target]; omega
    have hyk := hall k le_rfl
    rw [hyc, hy0_m, Nat.add_sub_cancel_left, pow_one, pow_succ] at hyk
    have hqeq : (2 ^ s) ^ k = q ^ k := by
      have h1 : (2 * m) * (2 ^ s) ^ k = (2 * m) * q ^ k := by
        rw [← pow_mul]; linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hlt : (2 ^ s) ^ k < q ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  intro j hjk
  by_cases hjeq : j = k
  · rw [hjeq, hcyc]; exact hzero x v hchain hcyc
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc
    · obtain ⟨hrot_ch, hrot_cyc, hrot_0⟩ := posQSyrChain_rotate (j := j) (by omega) (by omega) hchain hcyc
      have hres := hzero _ _ hrot_ch hrot_cyc
      rw [hrot_0] at hres; exact hres

end AllOddQEntropyTheory

/-! ## §3. Mandatory Double + Multi-`q` Falsification (`3x - 1`, ALL 3 Genuine `5x + 1` Cycles, & `ℤ_{(2)}`) -/

section DoubleAndMultiQFalsification

def syracuseMinusStep (x : ℕ) : ℕ := stripTwos (3 * x - 1)
def syracuseMinusIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => syracuseMinusIter k (syracuseMinusStep x)

def syracuseFiveStep (x : ℕ) : ℕ := stripTwos (5 * x + 1)
def syracuseFiveIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => syracuseFiveIter k (syracuseFiveStep x)

/-- **Falsification 1 (`3x - 1` Razor-Edge Tightness of `4^k · 2^{v₂(x+1)} < 2 · 9^k`)**:
In `{5, 7}` (`k = 2`), `7 = 2^3 - 1` hits `a = 3` (`4^2 · 2^3 = 128 < 162 = 2 · 9^2`, while `a = 4`
gives `256 ≥ 81 = 9^2` — LITERALLY AT THE `2^{k + ⌊a/2⌋} = 8 < 9 = 3^k` RAZOR EDGE!), and `{17..91}`
(`k = 7`) obeys the exact bound on all 7 nodes! -/
theorem falsification_three_x_minus_one_razor_edge_nine_fourths :
    (syracuseMinusIter 2 5 = 5 ∧ syracuseMinusIter 7 17 = 17) ∧
    (twoVal (7 + 1) = 3 ∧ 4 ^ 2 * 2 ^ 3 < 2 * 9 ^ 2 ∧ 9 ^ 2 ≤ 4 ^ 2 * 2 ^ 4) ∧
    (∀ x ∈ [5, 7], 4 ^ 2 * 2 ^ twoVal (x + 1) < 2 * 9 ^ 2) ∧
    (∀ x ∈ [17, 25, 37, 55, 41, 61, 91], 4 ^ 7 * 2 ^ twoVal (x + 1) < 2 * 9 ^ 7) := by
  decide

/-- **Falsification 2 (ALL THREE Genuine Positive Integral `5x + 1` Cycles — `{1, 3}`, `{13, 33, 83}`,
`{17, 43, 27}`)**:
Real positive integral cycles of `5x + 1` (`q = 5 = 2^2 + 1`, `s = 2`) exist in abundance and obey
EVERY all-odd-`q` theorem (`twoVal (x + 1) ≤ 2 * k`, `3 * 2^k * x < 2 * 25^k`, `2^z < 6^k`, `2^r < 5^k`),
confirming the bounds are sharp enough to hold on genuine nontrivial positive cycles! -/
theorem falsification_five_x_plus_one_genuine_positive_cycles :
    (syracuseFiveIter 2 1 = 1 ∧ syracuseFiveIter 3 13 = 13 ∧ syracuseFiveIter 3 17 = 17) ∧
    (∀ x ∈ [1, 3], twoVal (x + 1) ≤ 2 * 2 ∧ 3 * 2 ^ 2 * x < 2 * 5 ^ (2 * 2)) ∧
    (∀ x ∈ [13, 33, 83], twoVal (x + 1) ≤ 2 * 3 ∧ 3 * 2 ^ 3 * x < 2 * 5 ^ (2 * 3)) ∧
    (∀ x ∈ [17, 43, 27], twoVal (x + 1) ≤ 2 * 3 ∧ 3 * 2 ^ 3 * x < 2 * 5 ^ (2 * 3)) := by
  decide

/-- **Falsification 3 (Primitive Positive `ℤ_{(2)}` Rational `3x + 1` Cycles)**:
Primitive positive odd-denominator `ℤ_{(2)}` rational cycles (`5/7`, `1/5`, `19/23`) escape integral
cycle rigidity via odd denominator division `2^{V_k} - 3^k ∣ D`! -/
theorem falsification_rational_z2_positive_cycles :
    (3 * (5 : ℤ) + 7 = 2 ^ 1 * 11 ∧ 3 * (11 : ℤ) + 7 = 2 ^ 3 * 5 ∧ Nat.gcd 5 7 = 1 ∧ 2 ^ 4 - 3 ^ 2 = 7) ∧
    (3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ Nat.gcd 1 5 = 1 ∧ 2 ^ 3 - 3 ^ 1 = 5) ∧
    (3 * (19 : ℤ) + 23 = 2 ^ 4 * 5 ∧ 3 * (5 : ℤ) + 23 = 2 ^ 1 * 19 ∧ Nat.gcd 19 23 = 1 ∧ 2 ^ 5 - 3 ^ 2 = 23) := by
  decide

end DoubleAndMultiQFalsification

end UniversalNineFourthsAndAllOddQEntropy
end
