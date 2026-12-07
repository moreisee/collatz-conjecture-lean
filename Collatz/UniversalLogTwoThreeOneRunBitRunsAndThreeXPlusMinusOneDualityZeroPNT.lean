module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 29: Unconditional `log₂ 3` Binary `1`-Run Entropy Bound (`2^r < 3^k`), Sharp Trailing-Ones Bound (`v₂(x+1) ≤ k`), Global Binary Block-Complexity (`bitRuns`) Cycle Exclusion, & Exact `3x + 1 ↔ 3x - 1` Zero-Run/One-Run Duality (`∀ k ≥ 1`)

This 100% pure-theory, BST-free standalone module proves a sharp `log₂ 3` binary run-structure
theory for ALL Collatz cycles (`∀ k ≥ 1`, ZERO valley sieves, ZERO `2^{71}`, ZERO Baker/Rhin/PNT,
ZERO `Real.log`, ZERO odd-integer census):

1. **Unconditional `log₂ 3` Binary `1`-Run Entropy Bound (`§1`, `∀ k ≥ 1`)**:
   - **Negative-Sign Carry-Contraction Mechanism**: Rewriting ANY consecutive block of `r` `1`-bits
     (trailing, internal, OR leading!) `x_0 = A_0 + 2^{b_0} (2^r - 1) + 2^{b_0 + r} B_0` as
     `x_0 = A'_0 + 2^{b_0 + r} (B_0 + 1)` with `A'_0 := A_0 - 2^{b_0} ≤ -1` odd turns `3x + 1` into
     STRICT contraction `2^{v_j} |A'_{j+1}| = 3 |A'_j| - 1 < 3 |A'_j|` (pure `3^j`, ZERO `4^j` loss!)!
   - **`collatz_cycle_binary_one_run_pow2_lt_3powk` (`∀ k ≥ 1`)**: In EVERY positive odd `k`-step
     Syracuse cycle (`k ≥ 1`, `x_k = x_0`) and EVERY cycle node `x_j`, EVERY consecutive run of `r`
     `1`-bits ANYWHERE inside `x_j` MUST satisfy **`2 ^ r < 3 ^ k`** (`r ≤ ⌊k log₂ 3⌋ ≈ 1.585 k` —
     breaking Wave 28's `2k` barrier all the way down to the Collatz entropy slope `log₂ 3`!)!
   - **Sharp Trailing `1`-Run Bound (`collatz_cycle_trailing_ones_le_k`, `∀ k ≥ 1`)**:
     Every node `x_j` on ANY positive odd `k`-step Syracuse cycle satisfies **`twoVal (x_j + 1) ≤ k`**
     (attained sharply at `x = 1, k = 1`, with sharp `k`-step survival witness `2^{k+1} B_0 - 1`!).

2. **Global Binary Block-Complexity (`bitRuns`) Cycle Exclusion (`§2`, `∀ k ≥ 1`)**:
   - Let `bitRuns n` count the maximal blocks of consecutive `1`-bits in the binary expansion of `n`.
   - Fusing `twoVal (x_j + 1) ≤ k`, `2 ^ r < 3 ^ k` (for all remaining `1`-runs), and `z ≤ 2 * k - 1`
     (for all separating `0`-runs) proves unconditionally in pure `ℕ` (`collatz_cycle_bitRuns_magnitude_bound`):
     $$x_j \;<\; 2^{\mathrm{bitLen}(x_j)} \;\le\; 2^{k + (2k - 1)(\mathrm{bitRuns}(x_j) - 1)} \cdot 3^{k(\mathrm{bitRuns}(x_j) - 1)}!!$$
   - Strictly beats both Hamming-weight (`popcount`) and `wNAF_2` weight bounds on integers with long
     `1`-runs (e.g., `bitRuns = 1` immediately forces `x_j < 2^k` for ALL `k ≥ 1`!).

3. **Exact `3x + 1 ↔ 3x - 1` Zero-Run / One-Run Duality (`§3`, `∀ k ≥ 1`)**:
   - Under `3x - 1`, `3 |A| - 1 < 3 |A|` holds for POSITIVE `A_j`, swapping `0`-runs and `1`-runs!
   - **`collatz_minus_cycle_zero_run_pow2_lt_3powk` (`∀ k ≥ 1`)**: In EVERY positive odd `k`-step
     `3x - 1` cycle (`k ≥ 1`), EVERY internal binary `0`-run `z` satisfies **`2 ^ z < 3 ^ k`**, AND
     every nontrivial node (`x_j > 1`) satisfies **`twoVal (x_j - 1) ≤ k`**!

4. **Sharp Separation & Mandatory Double Falsification (`§4`)**:
   - **`3x - 1` Direct Separation**: The `k = 2` `3x - 1` cycle `{5, 7}` **DIRECTLY BREAKS** `3x + 1`'s
     trailing-ones bound (`twoVal (7 + 1) = 3 > 2 = k`!) while **EXACTLY ATTAINING** the dual `3x - 1`
     trailing-zeros bound (`twoVal (5 - 1) = 2 = k`!) and obeying `2^z < 3^k` (alongside `{17..91}`
     at `k = 7`)!
   - **`ℤ_{(2)}` Rational Falsification**: Primitive positive `ℤ_{(2)}` rational `3x + 1` cycles
     (`5/7`, `1/5`, `19/23`) escape via odd denominator division `2^{V_k} - 3^k ∣ D`.
-/

@[expose] public section

namespace UniversalOneRunBitRunsAndDuality

/-! ## §0. Self-Contained `twoVal`, `stripTwos`, `bitLen`, & `bitRuns` Primitives -/

section BinaryRunPrimitives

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

theorem bitLen_two_pow_sub_one : ∀ r : ℕ, bitLen (2 ^ r - 1) = r := by
  intro r; induction r with
  | zero => simp [bitLen_zero]
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hpos : 0 < 2 ^ (r + 1) - 1 := by rw [pow_succ']; omega
    have hdiv : (2 ^ (r + 1) - 1) / 2 = 2 ^ r - 1 := by rw [pow_succ']; omega
    rw [bitLen_pos_rec hpos, hdiv, ih]; omega

theorem bitLen_add_mul_two_pow :
    ∀ (s A B : ℕ), 0 < B → bitLen A ≤ s → bitLen (A + 2 ^ s * B) = s + bitLen B := by
  intro s; induction s with
  | zero =>
    intro A B hB hA
    have hA0 : A = 0 := by by_contra hne; have := (bitLen_bounds (show 0 < A by omega)).1; omega
    subst hA0; simp
  | succ s ih =>
    intro A B hB hA
    have hpos : 0 < A + 2 ^ (s + 1) * B := by
      have : 1 ≤ 2 ^ (s + 1) * B := Nat.mul_pos (Nat.one_le_pow _ 2 (by decide)) hB; omega
    have hpow : 2 ^ (s + 1) * B = 2 * (2 ^ s * B) := by rw [pow_succ', mul_assoc]
    have hdiv : (A + 2 ^ (s + 1) * B) / 2 = A / 2 + 2 ^ s * B := by rw [hpow]; omega
    have hAdiv_le : bitLen (A / 2) ≤ s := by
      by_cases hA0 : A = 0
      · subst hA0; simp [bitLen_zero]
      · rw [bitLen_pos_rec (show 0 < A by omega)] at hA; omega
    rw [bitLen_pos_rec hpos, hdiv, ih (A / 2) B hB hAdiv_le]; omega

/-- Number of maximal blocks of consecutive `1`-bits in the binary expansion of `n`. -/
def bitRunsAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else if n % 2 = 0 then bitRunsAux fuel (n / 2)
    else 1 + bitRunsAux fuel (stripTwos (n + 1) / 2)

def bitRuns (n : ℕ) : ℕ := bitRunsAux n n

private theorem stripTwos_succ_div2_lt {n : ℕ} (hodd : n % 2 = 1) :
    stripTwos (n + 1) / 2 < n := by
  obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (show 0 < n + 1 by omega)
  have hv1 : 1 ≤ twoVal (n + 1) := by
    by_contra h0; have hv0 : twoVal (n + 1) = 0 := by omega
    rw [hv0, pow_zero, one_mul] at hpm; omega
  have h2le : 2 ≤ 2 ^ twoVal (n + 1) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
  have hmul : 2 * stripTwos (n + 1) ≤ n + 1 := by
    calc 2 * stripTwos (n + 1) ≤ 2 ^ twoVal (n + 1) * stripTwos (n + 1) := Nat.mul_le_mul_right _ h2le
      _ = n + 1 := hpm
  omega

private theorem bitRunsAux_zero (f : ℕ) : bitRunsAux f 0 = 0 := by
  cases f <;> simp [bitRunsAux]

private theorem bitRunsAux_eq : ∀ {f₁ f₂ n : ℕ}, n ≤ f₁ → n ≤ f₂ → bitRunsAux f₁ n = bitRunsAux f₂ n := by
  intro f₁; induction f₁ with
  | zero => intro f₂ n h1 _; have : n = 0 := by omega
            subst this; exact (bitRunsAux_zero f₂).symm
  | succ f₁ ih =>
    intro f₂ n h1 h2
    cases f₂ with
    | zero => have : n = 0 := by omega
              subst this; exact bitRunsAux_zero (f₁ + 1)
    | succ f₂ =>
      simp only [bitRunsAux]
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]
      · simp only [hn, ↓reduceIte]
        by_cases hev : n % 2 = 0
        · simp only [hev, ↓reduceIte]; exact ih (by omega) (by omega)
        · simp only [hev, ↓reduceIte]
          have hlt := stripTwos_succ_div2_lt (show n % 2 = 1 by omega)
          exact congrArg (1 + ·) (ih (by omega) (by omega))

theorem bitRuns_zero : bitRuns 0 = 0 := rfl

theorem bitRuns_div2 {n : ℕ} (hev : n % 2 = 0) : bitRuns (n / 2) = bitRuns n := by
  by_cases hn : n = 0
  · subst hn; simp [bitRuns_zero]
  · unfold bitRuns
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    rw [show n = f + 1 by omega] at hev ⊢
    simp only [bitRunsAux, show f + 1 ≠ 0 by omega, hev, ↓reduceIte]
    exact bitRunsAux_eq le_rfl (by omega)

theorem bitRuns_odd {n : ℕ} (hodd : n % 2 = 1) :
    bitRuns n = 1 + bitRuns (stripTwos (n + 1) / 2) := by
  have hlt := stripTwos_succ_div2_lt hodd
  unfold bitRuns
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  rw [show n = f + 1 by omega] at hodd hlt ⊢
  simp only [bitRunsAux, show f + 1 ≠ 0 by omega, show (f + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  exact congrArg (1 + ·) (bitRunsAux_eq (by omega) le_rfl)

theorem bitRuns_mul_two_pow : ∀ (e y : ℕ), bitRuns (2 ^ e * y) = bitRuns y := by
  intro e; induction e with
  | zero => intro y; simp
  | succ e ih =>
    intro y
    have hev : (2 ^ (e + 1) * y) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : (2 ^ (e + 1) * y) / 2 = 2 ^ e * y := by rw [pow_succ', mul_assoc]; omega
    rw [← bitRuns_div2 hev, hdiv, ih]

theorem bitRuns_pos {n : ℕ} (hn : 0 < n) : 1 ≤ bitRuns n := by
  have hall : ∀ (m n : ℕ), n ≤ m → 0 < n → 1 ≤ bitRuns n := by
    intro m; induction m with
    | zero => intro n hle hn; omega
    | succ m ih =>
      intro n hle hn
      by_cases hev : n % 2 = 0
      · rw [← bitRuns_div2 hev]; exact ih (n / 2) (by omega) (by omega)
      · rw [bitRuns_odd (by omega)]; omega
  exact hall n n le_rfl hn

/-- Positive odd `k`-step Syracuse chain over `ℕ` (`2^{v_j} x_{j+1} = 3 x_j + 1`). -/
def PosSyrChain (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ j ≤ k, 0 < x j ∧ x j % 2 = 1) ∧
  (∀ j < k, 1 ≤ v j ∧ 2 ^ v j * x (j + 1) = 3 * x j + 1)

end BinaryRunPrimitives

/-! ## §1. Unconditional `log₂ 3` Binary `1`-Run Entropy Bound (`2^r < 3^k`) & Sharp Trailing-Ones Bound (`v₂(x+1) ≤ k`) -/

section LogTwoThreeOneRunEntropy

/-- Independent negative lower-chunk Syracuse orbit over `ℤ`: starting from `A'₀ ≤ -1` odd,
`2^{v_j} |A'_{j+1}| = 3 |A'_j| - 1 < 3 |A'_j|` stays strictly negative and contracts strictly below `3^j`! -/
def negLowerOrbit (A'₀ : ℤ) : ℕ → ℤ
  | 0 => A'₀
  | j + 1 =>
    let a := negLowerOrbit A'₀ j
    (3 * a + 1) / ((2 ^ twoVal (3 * a + 1).natAbs : ℕ) : ℤ)

def negLowerShift (A'₀ : ℤ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => negLowerShift A'₀ j + twoVal (3 * negLowerOrbit A'₀ j + 1).natAbs

private theorem negLowerOrbit_step (A'₀ : ℤ) (j : ℕ)
    (hneg : negLowerOrbit A'₀ j ≤ -1) (hodd : negLowerOrbit A'₀ j % 2 ≠ 0) :
    let vA := twoVal (3 * negLowerOrbit A'₀ j + 1).natAbs
    1 ≤ vA ∧
    ((2 ^ vA : ℕ) : ℤ) * negLowerOrbit A'₀ (j + 1) = 3 * negLowerOrbit A'₀ j + 1 ∧
    negLowerOrbit A'₀ (j + 1) ≤ -1 ∧
    negLowerOrbit A'₀ (j + 1) % 2 ≠ 0 ∧
    2 ^ vA * (negLowerOrbit A'₀ (j + 1)).natAbs = 3 * (negLowerOrbit A'₀ j).natAbs - 1 := by
  set a := negLowerOrbit A'₀ j
  have h3a1_neg : 3 * a + 1 ≤ -2 := by omega
  have hpos : 0 < (3 * a + 1).natAbs := by omega
  obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos hpos
  set vA := twoVal (3 * a + 1).natAbs
  have hvA1 : 1 ≤ vA := by
    by_contra h0; have hv0 : vA = 0 := by omega
    rw [hv0, pow_zero, one_mul] at hpm
    have hev : (3 * a + 1).natAbs % 2 = 0 := by omega
    omega
  have hdvd : ((2 ^ vA : ℕ) : ℤ) ∣ (3 * a + 1) :=
    Int.natCast_dvd.mpr ⟨stripTwos (3 * a + 1).natAbs, hpm.symm⟩
  have hmul : ((2 ^ vA : ℕ) : ℤ) * negLowerOrbit A'₀ (j + 1) = 3 * a + 1 := Int.mul_ediv_cancel' hdvd
  have hnext_neg : negLowerOrbit A'₀ (j + 1) ≤ -1 := by
    have h2pos : (0 : ℤ) < ((2 ^ vA : ℕ) : ℤ) := by positivity
    by_contra hge
    have h0 : 0 ≤ negLowerOrbit A'₀ (j + 1) := by omega
    have := mul_nonneg (le_of_lt h2pos) h0
    linarith
  have habs : 2 ^ vA * (negLowerOrbit A'₀ (j + 1)).natAbs = (3 * a + 1).natAbs := by
    have h1 : (((2 ^ vA : ℕ) : ℤ) * negLowerOrbit A'₀ (j + 1)).natAbs =
        2 ^ vA * (negLowerOrbit A'₀ (j + 1)).natAbs := by rw [Int.natAbs_mul]; rfl
    rw [← h1, hmul]
  have hnext_odd : negLowerOrbit A'₀ (j + 1) % 2 ≠ 0 := by
    have heq : (negLowerOrbit A'₀ (j + 1)).natAbs = stripTwos (3 * a + 1).natAbs :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (habs.trans hpm.symm)
    omega
  have h3a1_abs : (3 * a + 1).natAbs = 3 * a.natAbs - 1 := by omega
  rw [h3a1_abs] at habs
  exact ⟨hvA1, hmul, hnext_neg, hnext_odd, habs⟩

/-- **NEGATIVE-SIGN `k`-STEP `1`-RUN CARRY ISOLATION (`∀ k ≥ 1`, PURE `3^j` CONTRACTION!)**:
Whenever a positive odd integer `x 0 = A₀ + 2^{b₀} (2^r - 1) + 2^{b₀ + r} B₀` (`A₀ < 2^{b₀}`,
`b₀ = 0 ∨ A₀ % 2 = 1`, `B₀ : ℕ` arbitrary — covering trailing, internal, AND leading `1`-runs!)
has **`3 ^ k < 2 ^ r`**, rewriting `(x 0 : ℤ) = A'₀ + 2^{b₀ + r} (B₀ + 1)` (`A'₀ = A₀ - 2^{b₀} ≤ -1`)
preserves exact `k`-step isolation `(x j : ℤ) = A'_j + 2^{b₀ + r - V_j} * (3^j * (B₀ + 1))` with
STRICT contraction **`2^{V_j} * |A'_j| < 3^j * 2^{b₀}`** (`∀ 1 ≤ j ≤ k`)! -/
theorem one_run_k_step_isolation {k b₀ r A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hchain : PosSyrChain x v k)
    (hA0lt : A₀ < 2 ^ b₀) (hA0par : b₀ = 0 ∨ A₀ % 2 = 1)
    (hr : 3 ^ k < 2 ^ r)
    (hx0 : x 0 = A₀ + 2 ^ b₀ * (2 ^ r - 1) + 2 ^ (b₀ + r) * B₀) :
    let A'₀ : ℤ := (A₀ : ℤ) - (2 : ℤ) ^ b₀
    ∀ j ≤ k,
      negLowerOrbit A'₀ j ≤ -1 ∧
      negLowerOrbit A'₀ j % 2 ≠ 0 ∧
      2 ^ negLowerShift A'₀ j * (negLowerOrbit A'₀ j).natAbs ≤ 3 ^ j * 2 ^ b₀ ∧
      (1 ≤ j → 2 ^ negLowerShift A'₀ j * (negLowerOrbit A'₀ j).natAbs < 3 ^ j * 2 ^ b₀) ∧
      negLowerShift A'₀ j < b₀ + r ∧
      (x j : ℤ) = negLowerOrbit A'₀ j +
        (2 : ℤ) ^ (b₀ + r - negLowerShift A'₀ j) * ((3 : ℤ) ^ j * ((B₀ + 1 : ℕ) : ℤ)) := by
  set A'₀ : ℤ := (A₀ : ℤ) - (2 : ℤ) ^ b₀
  have hA'0_neg : A'₀ ≤ -1 := by
    have hlt : (A₀ : ℤ) < (2 : ℤ) ^ b₀ := by exact_mod_cast hA0lt
    dsimp only [A'₀]; linarith
  have hA'0_odd : A'₀ % 2 ≠ 0 := by
    rcases hA0par with rfl | hodd
    · have : A₀ = 0 := by omega
      subst this; dsimp only [A'₀]; decide
    · have hb1 : 1 ≤ b₀ := by
        by_contra h0; have hb0 : b₀ = 0 := by omega
        rw [hb0] at hA0lt; omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hb1
      dsimp only [A'₀]; rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
  have hA'0_abs : A'₀.natAbs ≤ 2 ^ b₀ := by
    have h2 : ((2 ^ b₀ : ℕ) : ℤ) = (2 : ℤ) ^ b₀ := by push_cast; rfl
    have h1 : (A₀ : ℤ) - ((2 ^ b₀ : ℕ) : ℤ) = -(((2 ^ b₀ - A₀ : ℕ) : ℤ)) := by
      rw [Nat.cast_sub (le_of_lt hA0lt)]; ring
    dsimp only [A'₀]; rw [← h2, h1, Int.natAbs_neg, Int.natAbs_natCast]; omega
  have hr_pos : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0] at hr; have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide); omega
  have hx0_z : (x 0 : ℤ) = A'₀ + (2 : ℤ) ^ (b₀ + r) * ((B₀ + 1 : ℕ) : ℤ) := by
    have h1r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hcast : ((x 0 : ℕ) : ℤ) = ((A₀ + 2 ^ b₀ * (2 ^ r - 1) + 2 ^ (b₀ + r) * B₀ : ℕ) : ℤ) := by
      exact_mod_cast hx0
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1r] at hcast
    push_cast at hcast ⊢
    dsimp only [A'₀]; rw [hcast, pow_add]; ring
  dsimp only
  intro j; induction j with
  | zero =>
    intro _
    simp only [negLowerOrbit, negLowerShift, pow_zero, one_mul, Nat.sub_zero]
    exact ⟨hA'0_neg, hA'0_odd, hA'0_abs, fun h => by omega, by omega, hx0_z⟩
  | succ j ih =>
    intro hjk
    obtain ⟨hAj_neg, hAj_odd, hAj_bd, _, hVj_lt, hxj_eq⟩ := ih (by omega)
    obtain ⟨hvA1, hA_step, hAj1_neg, hAj1_odd, hAj1_abs⟩ := negLowerOrbit_step A'₀ j hAj_neg hAj_odd
    set vA := twoVal (3 * negLowerOrbit A'₀ j + 1).natAbs
    have hAj_abs1 : 1 ≤ (negLowerOrbit A'₀ j).natAbs := by omega
    have hAj1_strict : 2 ^ negLowerShift A'₀ (j + 1) * (negLowerOrbit A'₀ (j + 1)).natAbs < 3 ^ (j + 1) * 2 ^ b₀ := by
      change 2 ^ (negLowerShift A'₀ j + vA) * (negLowerOrbit A'₀ (j + 1)).natAbs < _
      rw [pow_add, mul_assoc, hAj1_abs, pow_succ']
      have h1 : 3 * (negLowerOrbit A'₀ j).natAbs - 1 < 3 * (negLowerOrbit A'₀ j).natAbs := by omega
      have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (a := 2) (n := negLowerShift A'₀ j) (by decide))
      have h3 : 2 ^ negLowerShift A'₀ j * (3 * (negLowerOrbit A'₀ j).natAbs) =
          3 * (2 ^ negLowerShift A'₀ j * (negLowerOrbit A'₀ j).natAbs) := by ring
      have h4 := Nat.mul_le_mul_left 3 hAj_bd
      linarith [h2, h3, h4]
    have hAj1_abs1 : 1 ≤ (negLowerOrbit A'₀ (j + 1)).natAbs := by omega
    have hVj1_lt : negLowerShift A'₀ (j + 1) < b₀ + r := by
      have h3le : 3 ^ (j + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hjk
      have hpow_lt : 2 ^ negLowerShift A'₀ (j + 1) < 2 ^ (b₀ + r) := by
        calc 2 ^ negLowerShift A'₀ (j + 1)
            ≤ 2 ^ negLowerShift A'₀ (j + 1) * (negLowerOrbit A'₀ (j + 1)).natAbs :=
              Nat.le_mul_of_pos_right _ hAj1_abs1
          _ < 3 ^ (j + 1) * 2 ^ b₀ := hAj1_strict
          _ ≤ 3 ^ k * 2 ^ b₀ := Nat.mul_le_mul_right _ h3le
          _ < 2 ^ r * 2 ^ b₀ := Nat.mul_lt_mul_of_pos_right hr (Nat.pow_pos (by decide))
          _ = 2 ^ (b₀ + r) := by rw [Nat.mul_comm, ← pow_add]
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show b₀ + r ≤ negLowerShift A'₀ (j + 1) by omega)
      omega
    set rhs : ℤ := negLowerOrbit A'₀ (j + 1) +
      (2 : ℤ) ^ (b₀ + r - negLowerShift A'₀ (j + 1)) * ((3 : ℤ) ^ (j + 1) * ((B₀ + 1 : ℕ) : ℤ))
    have h3xj1 : 3 * (x j : ℤ) + 1 = ((2 ^ vA : ℕ) : ℤ) * rhs := by
      have hexp : ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (b₀ + r - negLowerShift A'₀ (j + 1)) =
          (2 : ℤ) ^ (b₀ + r - negLowerShift A'₀ j) := by
        have hcast : ((2 ^ vA : ℕ) : ℤ) = (2 : ℤ) ^ vA := by push_cast; rfl
        rw [hcast, ← pow_add]; congr 1
        change vA + (b₀ + r - (negLowerShift A'₀ j + vA)) = _
        change negLowerShift A'₀ j + vA < b₀ + r at hVj1_lt; omega
      dsimp only [rhs]
      calc 3 * (x j : ℤ) + 1
          = (3 * negLowerOrbit A'₀ j + 1) +
              (2 : ℤ) ^ (b₀ + r - negLowerShift A'₀ j) * (3 * ((3 : ℤ) ^ j * ((B₀ + 1 : ℕ) : ℤ))) := by
              rw [hxj_eq]; ring
        _ = ((2 ^ vA : ℕ) : ℤ) * negLowerOrbit A'₀ (j + 1) +
              ((2 ^ vA : ℕ) : ℤ) * (2 : ℤ) ^ (b₀ + r - negLowerShift A'₀ (j + 1)) *
                ((3 : ℤ) ^ (j + 1) * ((B₀ + 1 : ℕ) : ℤ)) := by
              rw [← hA_step, ← hexp, pow_succ']; ring
        _ = ((2 ^ vA : ℕ) : ℤ) * (negLowerOrbit A'₀ (j + 1) +
              (2 : ℤ) ^ (b₀ + r - negLowerShift A'₀ (j + 1)) * ((3 : ℤ) ^ (j + 1) * ((B₀ + 1 : ℕ) : ℤ))) := by ring
    have hrhs_odd : rhs % 2 ≠ 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b₀ + r - negLowerShift A'₀ (j + 1) by omega)
      dsimp only [rhs]; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
    have hx_step_z : ((2 ^ v j : ℕ) : ℤ) * (x (j + 1) : ℤ) = 3 * (x j : ℤ) + 1 := by exact_mod_cast hx_step
    have hx_next_odd : (x (j + 1) : ℤ) % 2 ≠ 0 := by have := (hchain.1 (j + 1) hjk).2; omega
    have hstep_eq : ((2 ^ v j : ℕ) : ℤ) * (x (j + 1) : ℤ) = ((2 ^ vA : ℕ) : ℤ) * rhs := by rw [hx_step_z, h3xj1]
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

/-- **UNCONDITIONAL `log₂ 3` BINARY `1`-RUN ENTROPY BOUND FOR ALL POSITIVE COLLATZ CYCLES (`∀ k ≥ 1`)**:
In EVERY positive odd `k`-step Syracuse cycle (`k ≥ 1`, `x k = x 0`), EVERY consecutive run of `r`
`1`-bits ANYWHERE inside `x 0` (trailing `b₀ = 0`, internal, OR leading `B₀ = 0`!) MUST satisfy:
$$2 ^ r \;<\; 3 ^ k \qquad (\text{i.e., } r \le \lfloor k \log_2 3 \rfloor)!!$$ -/
theorem collatz_cycle_binary_one_run_pow2_lt_3powk {k b₀ r A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosSyrChain x v k) (hcyc : x k = x 0)
    (hA0lt : A₀ < 2 ^ b₀) (hA0par : b₀ = 0 ∨ A₀ % 2 = 1)
    (hx0 : x 0 = A₀ + 2 ^ b₀ * (2 ^ r - 1) + 2 ^ (b₀ + r) * B₀) :
    2 ^ r < 3 ^ k := by
  by_contra hge
  push Not at hge
  have hr_strict : 3 ^ k < 2 ^ r := by
    have hne : 3 ^ k ≠ 2 ^ r := by
      intro heq
      have hodd : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; simp
      by_cases hr0 : r = 0
      · rw [hr0] at heq; have : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk); omega
      · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ'] at heq; omega
    omega
  set A'₀ : ℤ := (A₀ : ℤ) - (2 : ℤ) ^ b₀
  obtain ⟨hAk_neg, _, _, hAk_strict_fn, hVk_lt, hxk_eq⟩ :=
    one_run_k_step_isolation hchain hA0lt hA0par hr_strict hx0 k le_rfl
  have hAk_strict := hAk_strict_fn hk
  set Ak : ℤ := negLowerOrbit A'₀ k
  set Vk : ℕ := negLowerShift A'₀ k
  have hA'0_neg : A'₀ ≤ -1 := by
    have hlt : (A₀ : ℤ) < (2 : ℤ) ^ b₀ := by exact_mod_cast hA0lt
    dsimp only [A'₀]; linarith
  have hA'0_abs : A'₀.natAbs ≤ 2 ^ b₀ := by
    have h2 : ((2 ^ b₀ : ℕ) : ℤ) = (2 : ℤ) ^ b₀ := by push_cast; rfl
    have h1 : (A₀ : ℤ) - ((2 ^ b₀ : ℕ) : ℤ) = -(((2 ^ b₀ - A₀ : ℕ) : ℤ)) := by
      rw [Nat.cast_sub (le_of_lt hA0lt)]; ring
    dsimp only [A'₀]; rw [← h2, h1, Int.natAbs_neg, Int.natAbs_natCast]; omega
  have hVk_ge1 : 1 ≤ Vk := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hprev := one_run_k_step_isolation hchain hA0lt hA0par hr_strict hx0 (k - 1) (by omega)
    have hv1 := (negLowerOrbit_step A'₀ (k - 1) hprev.1 hprev.2.1).1
    dsimp only [Vk]; rw [hk1]; simp only [negLowerShift]; omega
  -- Exact bound `Ak.natAbs < 2^{b₀ + r - Vk}` from `2^Vk * Ak.natAbs < 3^k * 2^b₀ < 2^{b₀ + r}`!
  have hAk_lt : Ak.natAbs < 2 ^ (b₀ + r - Vk) := by
    have hmul : 2 ^ Vk * Ak.natAbs < 2 ^ Vk * 2 ^ (b₀ + r - Vk) := by
      have hpow : 2 ^ Vk * 2 ^ (b₀ + r - Vk) = 2 ^ r * 2 ^ b₀ := by
        rw [← pow_add, show Vk + (b₀ + r - Vk) = b₀ + r by omega, pow_add, Nat.mul_comm]
      calc 2 ^ Vk * Ak.natAbs < 3 ^ k * 2 ^ b₀ := hAk_strict
        _ < 2 ^ r * 2 ^ b₀ := Nat.mul_lt_mul_of_pos_right hr_strict (Nat.pow_pos (by decide))
        _ = 2 ^ Vk * 2 ^ (b₀ + r - Vk) := hpow.symm
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hx0_z : (x 0 : ℤ) = A'₀ + (2 : ℤ) ^ (b₀ + r) * ((B₀ + 1 : ℕ) : ℤ) := by
    have h1r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hcast : ((x 0 : ℕ) : ℤ) = ((A₀ + 2 ^ b₀ * (2 ^ r - 1) + 2 ^ (b₀ + r) * B₀ : ℕ) : ℤ) := by
      exact_mod_cast hx0
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1r] at hcast
    push_cast at hcast ⊢
    dsimp only [A'₀]; rw [hcast, pow_add]; ring
  -- Cycle difference: `2^{b₀ + r - Vk} * ((3^k - 2^Vk) * (B₀ + 1)) = A'₀ - Ak`
  have hdiff_eq : (2 : ℤ) ^ (b₀ + r - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * ((B₀ + 1 : ℕ) : ℤ)) = A'₀ - Ak := by
    have hpow : (2 : ℤ) ^ (b₀ + r - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ (b₀ + r) := by
      rw [← pow_add, show b₀ + r - Vk + Vk = b₀ + r by omega]
    have hxk0 : Ak + (2 : ℤ) ^ (b₀ + r - Vk) * ((3 : ℤ) ^ k * ((B₀ + 1 : ℕ) : ℤ)) =
        A'₀ + (2 : ℤ) ^ (b₀ + r) * ((B₀ + 1 : ℕ) : ℤ) := by
      rw [← hxk_eq, hcyc, hx0_z]
    calc (2 : ℤ) ^ (b₀ + r - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * ((B₀ + 1 : ℕ) : ℤ))
        = (2 : ℤ) ^ (b₀ + r - Vk) * ((3 : ℤ) ^ k * ((B₀ + 1 : ℕ) : ℤ)) -
            ((2 : ℤ) ^ (b₀ + r - Vk) * (2 : ℤ) ^ Vk) * ((B₀ + 1 : ℕ) : ℤ) := by ring
      _ = (2 : ℤ) ^ (b₀ + r - Vk) * ((3 : ℤ) ^ k * ((B₀ + 1 : ℕ) : ℤ)) -
            (2 : ℤ) ^ (b₀ + r) * ((B₀ + 1 : ℕ) : ℤ) := by rw [hpow]
      _ = A'₀ - Ak := by linarith
  have hdiff_abs : 2 ^ (b₀ + r - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * (B₀ + 1)) = (A'₀ - Ak).natAbs := by
    have hnatB : ((B₀ + 1 : ℕ) : ℤ).natAbs = B₀ + 1 := Int.natAbs_natCast (B₀ + 1)
    have := congrArg Int.natAbs hdiff_eq
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, hnatB] at this
    simpa using this
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r ≤ 1 := by omega
    have h2le2 : 2 ^ r ≤ 2 := le_trans (Nat.pow_le_pow_right (by decide) hr1) (by decide)
    have h3ge3 : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
    omega
  by_cases hVk_le : Vk ≤ r
  · -- Case A: `Vk ≤ r`, `M = 2^{b₀ + r - Vk}`, both `A'₀, Ak ≤ -1` with `|A'₀| ≤ M` and `|Ak| < M`!
    have hodd3 : ((3 : ℤ) ^ k) % 2 ≠ 0 := by
      have : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; simp
      have : ((3 ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
      simpa using (show ((3 ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
    have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hVk_ge1
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
    have hge1 : 1 ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := Int.natAbs_pos.mpr (by intro h0; omega)
    have hlhs : 2 ^ (b₀ + r - Vk) ≤ (A'₀ - Ak).natAbs := by
      rw [← hdiff_abs]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hge1 (Nat.succ_pos B₀))
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + r - Vk) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · -- Case B: `Vk ≥ r + 1` ⇒ `2^{Vk - 1} ≥ 2^r > 3^k` ⇒ `2^Vk - 3^k > 2^{Vk - 1}` ⇒ `Vk` cancels!
    have h2r_le : 2 ^ r ≤ 2 ^ (Vk - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2Vk : 2 ^ Vk = 2 * 2 ^ (Vk - 1) := by
      have : Vk = (Vk - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiff_ge : 2 ^ (Vk - 1) ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
      have hlt_z : (3 : ℤ) ^ k < (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast lt_of_lt_of_le hr_strict h2r_le
      have h2Vk_z : (2 : ℤ) ^ Vk = 2 * (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast h2Vk
      have hsub : (2 : ℤ) ^ (Vk - 1) ≤ (2 : ℤ) ^ Vk - (3 : ℤ) ^ k := by linarith
      have habs_eq : ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs = ((2 : ℤ) ^ Vk - (3 : ℤ) ^ k).natAbs := by
        rw [← Int.natAbs_neg]; congr 1; ring
      have hnat : ((2 ^ (Vk - 1) : ℕ) : ℤ) ≤ (2 : ℤ) ^ Vk - (3 : ℤ) ^ k := by simpa using hsub
      rw [habs_eq]; omega
    have hpow_cancel : 2 ^ (b₀ + r - Vk) * 2 ^ (Vk - 1) = 2 ^ (b₀ + r - 1) := by
      rw [← pow_add]; congr 1; omega
    have hlhs : 2 ^ (b₀ + r - 1) ≤ (A'₀ - Ak).natAbs := by
      rw [← hdiff_abs, ← hpow_cancel]
      exact Nat.mul_le_mul_left _ (le_trans hdiff_ge (Nat.le_mul_of_pos_right _ (Nat.succ_pos B₀)))
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (b₀ + r - Vk) ≤ 2 ^ (b₀ + r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **SHARP TRAILING `1`-RUN BOUND FOR ALL POSITIVE COLLATZ CYCLES (`∀ k ≥ 1`)**:
In EVERY positive odd `k`-step Syracuse cycle (`k ≥ 1`, `x k = x 0`), the starting node satisfies
`twoVal (x 0 + 1) ≤ k` (attained sharply at `x = 1, k = 1`!). -/
theorem collatz_cycle_trailing_ones_le_k_zero {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosSyrChain x v k) (hcyc : x k = x 0) :
    twoVal (x 0 + 1) ≤ k := by
  by_contra hgt
  push Not at hgt
  obtain ⟨hpm, _⟩ := twoVal_mul_stripTwos (show 0 < x 0 + 1 by omega)
  set m := 2 ^ (twoVal (x 0 + 1) - (k + 1)) * stripTwos (x 0 + 1)
  have hmpos : 0 < m := by
    dsimp only [m]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by have := (twoVal_mul_stripTwos (show 0 < x 0 + 1 by omega)).2; omega)
  have hx0_m : x 0 + 1 = 2 ^ (k + 1) * m := by
    dsimp only [m]
    rw [← mul_assoc, ← pow_add, show k + 1 + (twoVal (x 0 + 1) - (k + 1)) = twoVal (x 0 + 1) by omega]
    exact hpm.symm
  have hall : ∀ j ≤ k, x j + 1 = 2 ^ (k + 1 - j) * (3 ^ j * m) := by
    intro j; induction j with
    | zero => intro _; simpa using hx0_m
    | succ j ih =>
      intro hjk
      have hxj := ih (by omega)
      obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
      have hx_next_odd := (hchain.1 (j + 1) hjk).2
      have hpow : 2 ^ (k + 1 - j) = 2 * 2 ^ (k + 1 - (j + 1)) := by
        have : k + 1 - j = (k + 1 - (j + 1)) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hge1 : 1 ≤ 2 ^ (k + 1 - (j + 1)) * (3 ^ (j + 1) * m) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hmpos)
      set target := 2 ^ (k + 1 - (j + 1)) * (3 ^ (j + 1) * m) - 1
      have htarget_odd : target % 2 = 1 := by
        dsimp only [target]
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k + 1 - (j + 1) by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hge1 ⊢; omega
      have h3x1 : 3 * x j + 1 = 2 ^ 1 * target := by
        have h1 : 3 * (x j + 1) = 3 * (2 ^ (k + 1 - j) * (3 ^ j * m)) := congrArg (3 * ·) hxj
        have h2 : 3 * (2 ^ (k + 1 - j) * (3 ^ j * m)) = 2 * (2 ^ (k + 1 - (j + 1)) * (3 ^ (j + 1) * m)) := by
          rw [hpow, pow_succ']; ring
        dsimp only [target]; rw [pow_one]; omega
      rw [h3x1] at hx_step
      have hv_eq := twoVal_unique hx_next_odd hx_step
      have hv_t := twoVal_unique htarget_odd (rfl : 2 ^ 1 * target = 2 ^ 1 * target)
      have hxeq : x (j + 1) = target := by rw [← hv_eq.2, hv_t.2]
      rw [hxeq]; dsimp only [target]; omega
  have hxk := hall k le_rfl
  rw [hcyc, hx0_m, show k + 1 - k = 1 by omega, pow_one, pow_succ'] at hxk
  have h3eq2 : 2 ^ k = 3 ^ k := by
    have h1 : (2 * m) * 2 ^ k = (2 * m) * 3 ^ k := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hlt : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

/-- Exact `k`-step sharpness witness for trailing `1`-runs: `x_0 = 2^{k+1} m - 1` undergoes `k`
exact `v = 1` steps landing on `x_k = 2 (3^k m) - 1`, draining EXACTLY `k` trailing `1`-bits! -/
theorem trailing_ones_k_step_sharp {k m : ℕ} (hm : 0 < m) :
    let x : ℕ → ℕ := fun j => 2 ^ (k + 1 - j) * (3 ^ j * m) - 1
    let v : ℕ → ℕ := fun _ => 1
    PosSyrChain x v k ∧ x k = 2 * (3 ^ k * m) - 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j hjk; dsimp only
    have hpos : 2 ≤ 2 ^ (k + 1 - j) * (3 ^ j * m) := by
      have h1 : 2 ≤ 2 ^ (k + 1 - j) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : 1 ≤ 3 ^ j * m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
      have := Nat.mul_le_mul h1 h2; omega
    refine ⟨by omega, ?_⟩
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k + 1 - j by omega)
    rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hpos ⊢; omega
  · intro j hjk; dsimp only
    refine ⟨le_rfl, ?_⟩
    have hpow : 2 ^ (k + 1 - j) = 2 * 2 ^ (k + 1 - (j + 1)) := by
      have : k + 1 - j = (k + 1 - (j + 1)) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hge1 : 1 ≤ 2 ^ (k + 1 - (j + 1)) * (3 ^ (j + 1) * m) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) hm)
    have hmul : 3 * (2 ^ (k + 1 - j) * (3 ^ j * m)) = 2 * (2 ^ (k + 1 - (j + 1)) * (3 ^ (j + 1) * m)) := by
      rw [hpow, pow_succ']; ring
    rw [pow_one]; omega
  · dsimp only; simp [show k + 1 - k = 1 by omega]

end LogTwoThreeOneRunEntropy

/-! ## §2. Global Binary Block-Complexity (`bitRuns`) All-Length Cycle Exclusion (`∀ k ≥ 1`) -/

section GlobalBitRunsExclusion

private theorem bitLen_syr_step_shrinkage_le {v A bOut : ℕ} (hA : 0 < A) (hb : 0 < bOut)
    (hstep : 2 ^ v * bOut = 3 * A + 1) :
    bitLen bOut + v ≤ bitLen A + 2 := by
  obtain ⟨_, _, hA_lt⟩ := bitLen_bounds hA
  obtain ⟨_, hb_lo, _⟩ := bitLen_bounds hb
  have hmul := Nat.mul_le_mul_left (2 ^ v) hb_lo
  have hpowL : 2 ^ v * 2 ^ (bitLen bOut - 1) = 2 ^ (bitLen bOut + v - 1) := by rw [← pow_add]; congr 1; omega
  have hpowR : 4 * 2 ^ bitLen A = 2 ^ (bitLen A + 2) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
  rw [hpowL, hstep] at hmul
  have hlt : 2 ^ (bitLen bOut + v - 1) < 2 ^ (bitLen A + 2) := by omega
  by_contra hgt
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show bitLen A + 2 ≤ bitLen bOut + v - 1 by omega)
  omega

private def posLowerOrbit (A₀ : ℕ) : ℕ → ℕ
  | 0 => A₀
  | j + 1 => stripTwos (3 * posLowerOrbit A₀ j + 1)

private def posLowerShift (A₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => posLowerShift A₀ j + twoVal (3 * posLowerOrbit A₀ j + 1)

private theorem collatz_cycle_zero_run_lt_2k_zero {k z₀ A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosSyrChain x v k) (hcyc : x k = x 0)
    (hA0pos : 0 < A₀) (hA0odd : A₀ % 2 = 1) (hB0pos : 0 < B₀)
    (hx0 : x 0 = A₀ + 2 ^ (bitLen A₀ + z₀) * B₀) :
    z₀ < 2 * k := by
  by_contra hge
  push Not at hge
  have hmain : ∀ j ≤ k,
      0 < posLowerOrbit A₀ j ∧ posLowerOrbit A₀ j % 2 = 1 ∧
      bitLen (posLowerOrbit A₀ j) + posLowerShift A₀ j ≤ bitLen A₀ + 2 * j ∧
      posLowerShift A₀ j < bitLen A₀ + z₀ ∧
      x j = posLowerOrbit A₀ j + 2 ^ (bitLen A₀ + z₀ - posLowerShift A₀ j) * (3 ^ j * B₀) := by
    intro j; induction j with
    | zero =>
      intro _
      have hbA0 : 1 ≤ bitLen A₀ := (bitLen_bounds hA0pos).1
      simp only [posLowerOrbit, posLowerShift, Nat.mul_zero, add_zero, Nat.sub_zero, pow_zero, one_mul]
      exact ⟨hA0pos, hA0odd, le_rfl, by omega, hx0⟩
    | succ j ih =>
      intro hjk
      obtain ⟨hAj_pos, _, hAj_sh, hVj_lt, hxj_eq⟩ := ih (by omega)
      set a := posLowerOrbit A₀ j
      obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (show 0 < 3 * a + 1 by omega)
      set vA := twoVal (3 * a + 1)
      change 2 ^ vA * posLowerOrbit A₀ (j + 1) = 3 * a + 1 at hpm
      change posLowerOrbit A₀ (j + 1) % 2 = 1 at hso
      have ha1_pos : 0 < posLowerOrbit A₀ (j + 1) := by omega
      have hsh1 := bitLen_syr_step_shrinkage_le hAj_pos ha1_pos hpm
      have hsh_next : bitLen (posLowerOrbit A₀ (j + 1)) + posLowerShift A₀ (j + 1) ≤ bitLen A₀ + 2 * (j + 1) := by
        change bitLen (posLowerOrbit A₀ (j + 1)) + (posLowerShift A₀ j + vA) ≤ _; omega
      have hbl_a1 : 1 ≤ bitLen (posLowerOrbit A₀ (j + 1)) := (bitLen_bounds ha1_pos).1
      have hVj1_lt : posLowerShift A₀ (j + 1) < bitLen A₀ + z₀ := by omega
      set rhs := posLowerOrbit A₀ (j + 1) + 2 ^ (bitLen A₀ + z₀ - posLowerShift A₀ (j + 1)) * (3 ^ (j + 1) * B₀)
      have h3xj1 : 3 * x j + 1 = 2 ^ vA * rhs := by
        have hexp : 2 ^ vA * 2 ^ (bitLen A₀ + z₀ - posLowerShift A₀ (j + 1)) =
            2 ^ (bitLen A₀ + z₀ - posLowerShift A₀ j) := by
          rw [← pow_add]; congr 1
          change vA + (bitLen A₀ + z₀ - (posLowerShift A₀ j + vA)) = _
          change posLowerShift A₀ j + vA < bitLen A₀ + z₀ at hVj1_lt; omega
        dsimp only [rhs]
        calc 3 * x j + 1
            = (3 * a + 1) + 2 ^ (bitLen A₀ + z₀ - posLowerShift A₀ j) * (3 * (3 ^ j * B₀)) := by
                rw [hxj_eq]; ring
          _ = 2 ^ vA * posLowerOrbit A₀ (j + 1) +
                2 ^ vA * 2 ^ (bitLen A₀ + z₀ - posLowerShift A₀ (j + 1)) * (3 ^ (j + 1) * B₀) := by
                rw [← hpm, ← hexp, pow_succ']; ring
          _ = 2 ^ vA * (posLowerOrbit A₀ (j + 1) +
                2 ^ (bitLen A₀ + z₀ - posLowerShift A₀ (j + 1)) * (3 ^ (j + 1) * B₀)) := by ring
      have hrhs_odd : rhs % 2 = 1 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ bitLen A₀ + z₀ - posLowerShift A₀ (j + 1) by omega)
        dsimp only [rhs]; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
      obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
      have hx_next_odd := (hchain.1 (j + 1) hjk).2
      rw [h3xj1] at hx_step
      have huniq1 := twoVal_unique hx_next_odd hx_step
      have huniq2 := twoVal_unique hrhs_odd (rfl : 2 ^ vA * rhs = 2 ^ vA * rhs)
      have hxj1_eq : x (j + 1) = rhs := by rw [← huniq1.2, huniq2.2]
      exact ⟨ha1_pos, hso, hsh_next, hVj1_lt, hxj1_eq⟩
  obtain ⟨hAk_pos, _, hAk_sh, hVk_lt, hxk_eq⟩ := hmain k le_rfl
  set b₀ := bitLen A₀
  set Ak := posLowerOrbit A₀ k
  set Vk := posLowerShift A₀ k
  have hVk_ge1 : 1 ≤ Vk := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hprev_odd := (hmain (k - 1) (by omega)).2.1
    set a := posLowerOrbit A₀ (k - 1)
    obtain ⟨hpm, _⟩ := twoVal_mul_stripTwos (show 0 < 3 * a + 1 by omega)
    have hv1 : 1 ≤ twoVal (3 * a + 1) := by
      by_contra h0; have hv0 : twoVal (3 * a + 1) = 0 := by omega
      rw [hv0, pow_zero, one_mul] at hpm; omega
    dsimp only [Vk]; rw [hk1]; simp only [posLowerShift]
    change 1 ≤ posLowerShift A₀ (k - 1) + twoVal (3 * a + 1); omega
  have hdiff_eq : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ)) = (A₀ : ℤ) - (Ak : ℤ) := by
    have hpow : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ (b₀ + z₀) := by
      rw [← pow_add, show b₀ + z₀ - Vk + Vk = b₀ + z₀ by omega]
    have hxk0_nat : Ak + 2 ^ (b₀ + z₀ - Vk) * (3 ^ k * B₀) = A₀ + 2 ^ (b₀ + z₀) * B₀ := by rw [← hxk_eq, hcyc, hx0]
    have hxk0 : (Ak : ℤ) + (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((3 : ℤ) ^ k * (B₀ : ℤ)) = (A₀ : ℤ) + (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by
      exact_mod_cast hxk0_nat
    calc (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ))
        = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((3 : ℤ) ^ k * (B₀ : ℤ)) - ((2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk) * (B₀ : ℤ) := by ring
      _ = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((3 : ℤ) ^ k * (B₀ : ℤ)) - (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by rw [hpow]
      _ = (A₀ : ℤ) - (Ak : ℤ) := by linarith
  have hdiff_abs : 2 ^ (b₀ + z₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀) = ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
    have := congrArg Int.natAbs hdiff_eq
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at this; simpa using this
  have hA0_lt : A₀ < 2 ^ b₀ := (bitLen_bounds hA0pos).2.2
  have hAk_lt : Ak < 2 ^ bitLen Ak := (bitLen_bounds hAk_pos).2.2
  by_cases hVk_le : Vk ≤ z₀
  · have hodd3 : ((3 : ℤ) ^ k) % 2 ≠ 0 := by
      have : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; simp
      have : ((3 ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
      simpa using (show ((3 ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
    have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hVk_ge1
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
    have hge1 : 1 ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := Int.natAbs_pos.mpr (by intro h0; omega)
    have hlhs : 2 ^ (b₀ + z₀ - Vk) ≤ ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
      rw [← hdiff_abs]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hge1 hB0pos)
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - Vk) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ bitLen Ak ≤ 2 ^ (b₀ + z₀ - Vk) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have h3lt4 : 3 ^ k < 2 ^ (2 * k) := by
      have h4 : 2 ^ (2 * k) = 4 ^ k := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      rw [h4]; exact Nat.pow_lt_pow_left (by decide) (by omega)
    have h4le : 2 ^ (2 * k) ≤ 2 ^ (Vk - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2Vk : 2 ^ Vk = 2 * 2 ^ (Vk - 1) := by
      have : Vk = (Vk - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hdiff_ge : 2 ^ (Vk - 1) ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
      have hlt_z : (3 : ℤ) ^ k < (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast lt_of_lt_of_le h3lt4 h4le
      have h2Vk_z : (2 : ℤ) ^ Vk = 2 * (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast h2Vk
      have hsub : (2 : ℤ) ^ (Vk - 1) ≤ (2 : ℤ) ^ Vk - (3 : ℤ) ^ k := by linarith
      have habs_eq : ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs = ((2 : ℤ) ^ Vk - (3 : ℤ) ^ k).natAbs := by
        rw [← Int.natAbs_neg]; congr 1; ring
      have hnat : ((2 ^ (Vk - 1) : ℕ) : ℤ) ≤ (2 : ℤ) ^ Vk - (3 : ℤ) ^ k := by simpa using hsub
      rw [habs_eq]; omega
    have hpow_cancel : 2 ^ (b₀ + z₀ - Vk) * 2 ^ (Vk - 1) = 2 ^ (b₀ + z₀ - 1) := by rw [← pow_add]; congr 1; omega
    have hlhs : 2 ^ (b₀ + z₀ - 1) ≤ ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
      rw [← hdiff_abs, ← hpow_cancel]
      exact Nat.mul_le_mul_left _ (le_trans hdiff_ge (Nat.le_mul_of_pos_right _ hB0pos))
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ bitLen Ak ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Pure-`ℕ` structural bridge from `1`-run (`2^r ≤ R`) & `0`-run (`z ≤ Z`) bounds to `2 ^ bitLen y`! -/
theorem binary_pow2_bitLen_le_of_run_bounds {y R Z : ℕ} (hypos : 0 < y) (hyodd : y % 2 = 1)
    (h1runs : ∀ b r A B : ℕ, A < 2 ^ b → (b = 0 ∨ A % 2 = 1) →
      y = A + 2 ^ b * (2 ^ r - 1) + 2 ^ (b + r) * B → 2 ^ r ≤ R)
    (h0runs : ∀ A B z : ℕ, 0 < A → A % 2 = 1 → 0 < B → B % 2 = 1 →
      y = A + 2 ^ (bitLen A + z) * B → z ≤ Z) :
    2 ^ bitLen y ≤ R ^ bitRuns y * 2 ^ (Z * (bitRuns y - 1)) := by
  have hall : ∀ (m y : ℕ), y ≤ m → 0 < y → y % 2 = 1 →
      (∀ b r A B : ℕ, A < 2 ^ b → (b = 0 ∨ A % 2 = 1) →
        y = A + 2 ^ b * (2 ^ r - 1) + 2 ^ (b + r) * B → 2 ^ r ≤ R) →
      (∀ A B z : ℕ, 0 < A → A % 2 = 1 → 0 < B → B % 2 = 1 →
        y = A + 2 ^ (bitLen A + z) * B → z ≤ Z) →
      2 ^ bitLen y ≤ R ^ bitRuns y * 2 ^ (Z * (bitRuns y - 1)) := by
    intro m; induction m with
    | zero => intro y hle hy; omega
    | succ m ih =>
      intro y hle hy hyodd h1r h0r
      obtain ⟨hpm, hsodd⟩ := twoVal_mul_stripTwos (show 0 < y + 1 by omega)
      set r := twoVal (y + 1)
      set s := stripTwos (y + 1)
      have hr1 : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0, pow_zero, one_mul] at hpm; omega
      set q := s / 2
      have hq_lt : q < y := stripTwos_succ_div2_lt hyodd
      have hs_eq : s = 2 * q + 1 := by omega
      have hy_decomp : y = (2 ^ r - 1) + 2 ^ (r + 1) * q := by
        have h1r_pow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        have hmul : 2 ^ r * (2 * q + 1) = 2 ^ (r + 1) * q + 2 ^ r := by rw [pow_succ]; ring
        rw [hs_eq, hmul] at hpm; omega
      have hbr_y : bitRuns y = 1 + bitRuns q := bitRuns_odd hyodd
      by_cases hq0 : q = 0
      · have hy_eq : y = 2 ^ r - 1 := by rw [hy_decomp, hq0]; simp
        have hbr1 : bitRuns y = 1 := by rw [hbr_y, hq0, bitRuns_zero]
        have hbl : bitLen y = r := by rw [hy_eq, bitLen_two_pow_sub_one]
        have h2r_le : 2 ^ r ≤ R := h1r 0 r 0 0 (by decide) (Or.inl rfl) (by simpa using hy_eq)
        rw [hbl, hbr1]; simpa using h2r_le
      · obtain ⟨hpmq, hy'odd⟩ := twoVal_mul_stripTwos (show 0 < q by omega)
        set e := twoVal q
        set y' := stripTwos q
        have hy'pos : 0 < y' := by omega
        set z := 1 + e
        have hy_split : y = (2 ^ r - 1) + 2 ^ (r + z) * y' := by
          have hpow : 2 ^ (r + z) * y' = 2 ^ (r + 1) * (2 ^ e * y') := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
          rw [hy_decomp, ← hpmq, ← hpow]
        have h2r_le : 2 ^ r ≤ R :=
          h1r 0 r 0 (2 ^ z * y') (by decide) (Or.inl rfl)
            (by simp only [pow_zero, one_mul, zero_add]; rw [hy_split, pow_add, mul_assoc])
        have h1pos : 0 < 2 ^ r - 1 := by
          have : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr1); omega
        have h1odd : (2 ^ r - 1) % 2 = 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr1
          have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
          rw [hd, show 1 + d = d + 1 by omega, pow_succ']; omega
        have hbl_1 : bitLen (2 ^ r - 1) = r := bitLen_two_pow_sub_one r
        have hz_le : z ≤ Z := h0r (2 ^ r - 1) y' z h1pos h1odd hy'pos hy'odd (by rw [hbl_1]; exact hy_split)
        -- Lift `1`-runs and `0`-runs of `y'` into `y`
        have h1r' : ∀ b' r' A' B' : ℕ, A' < 2 ^ b' → (b' = 0 ∨ A' % 2 = 1) →
            y' = A' + 2 ^ b' * (2 ^ r' - 1) + 2 ^ (b' + r') * B' → 2 ^ r' ≤ R := by
          intro b' r' A' B' hA'lt _ hy'eq
          set A := (2 ^ r - 1) + 2 ^ (r + z) * A'
          have hAlt : A < 2 ^ (r + z + b') := by
            dsimp only [A]
            have h1 : 2 ^ r ≤ 2 ^ (r + z) := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 2 ^ (r + z) * (A' + 1) ≤ 2 ^ (r + z) * 2 ^ b' := Nat.mul_le_mul_left _ (by omega)
            rw [← pow_add, Nat.mul_add, mul_one] at h2
            have : 2 ^ r - 1 < 2 ^ (r + z) := by omega
            omega
          have hAodd : A % 2 = 1 := by
            dsimp only [A]
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r + z by omega)
            rw [hd, show 1 + d = d + 1 by omega, pow_succ', mul_assoc]; omega
          have hy_lift : y = A + 2 ^ (r + z + b') * (2 ^ r' - 1) + 2 ^ (r + z + b' + r') * B' := by
            dsimp only [A]
            rw [hy_split, hy'eq]
            have hpow1 : 2 ^ (r + z) * 2 ^ b' = 2 ^ (r + z + b') := (pow_add 2 (r + z) b').symm
            have hpow2 : 2 ^ (r + z) * 2 ^ (b' + r') = 2 ^ (r + z + b' + r') := by rw [← pow_add]; congr 1; omega
            calc 2 ^ r - 1 + 2 ^ (r + z) * (A' + 2 ^ b' * (2 ^ r' - 1) + 2 ^ (b' + r') * B')
                = (2 ^ r - 1 + 2 ^ (r + z) * A') + (2 ^ (r + z) * 2 ^ b') * (2 ^ r' - 1) +
                    (2 ^ (r + z) * 2 ^ (b' + r')) * B' := by ring
              _ = (2 ^ r - 1 + 2 ^ (r + z) * A') + 2 ^ (r + z + b') * (2 ^ r' - 1) +
                    2 ^ (r + z + b' + r') * B' := by rw [hpow1, hpow2]
          exact h1r (r + z + b') r' A B' hAlt (Or.inr hAodd) hy_lift
        have h0r' : ∀ A' B' z' : ℕ, 0 < A' → A' % 2 = 1 → 0 < B' → B' % 2 = 1 →
            y' = A' + 2 ^ (bitLen A' + z') * B' → z' ≤ Z := by
          intro A' B' z' hA'pos _ hB'pos hB'odd hy'eq
          set A := (2 ^ r - 1) + 2 ^ (r + z) * A'
          have hAodd : A % 2 = 1 := by
            dsimp only [A]
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r + z by omega)
            rw [hd, show 1 + d = d + 1 by omega, pow_succ', mul_assoc]; omega
          have hAbl : bitLen A = (r + z) + bitLen A' :=
            bitLen_add_mul_two_pow (r + z) (2 ^ r - 1) A' hA'pos (by rw [hbl_1]; omega)
          have hy_lift : y = A + 2 ^ (bitLen A + z') * B' := by
            dsimp only [A]
            rw [hy_split, hy'eq, hAbl, show r + z + bitLen A' + z' = (r + z) + (bitLen A' + z') by omega, pow_add]
            ring
          exact h0r A B' z' (by dsimp only [A]; omega) hAodd hB'pos hB'odd hy_lift
        have hy'_le : y' ≤ q := by rw [← hpmq]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
        have hih := ih y' (by omega) hy'pos hy'odd h1r' h0r'
        have hbr_y' : bitRuns y = 1 + bitRuns y' := by rw [hbr_y, ← hpmq, bitRuns_mul_two_pow]
        have hbl_y : bitLen y = (r + z) + bitLen y' := by
          rw [hy_split]; exact bitLen_add_mul_two_pow (r + z) (2 ^ r - 1) y' hy'pos (by rw [hbl_1]; omega)
        have hbr_pos : 1 ≤ bitRuns y' := bitRuns_pos hy'pos
        rw [hbl_y, pow_add, pow_add, hbr_y']
        have h2z_le : 2 ^ z ≤ 2 ^ Z := Nat.pow_le_pow_right (by decide) hz_le
        have hmul1 := Nat.mul_le_mul h2r_le h2z_le
        have hmul2 := Nat.mul_le_mul hmul1 hih
        have hpowR : R * R ^ bitRuns y' = R ^ (1 + bitRuns y') := by rw [show 1 + bitRuns y' = bitRuns y' + 1 by omega, pow_succ']
        have hpowZ : 2 ^ Z * 2 ^ (Z * (bitRuns y' - 1)) = 2 ^ (Z * (1 + bitRuns y' - 1)) := by
          rw [← pow_add]; congr 1
          have : 1 + bitRuns y' - 1 = (bitRuns y' - 1) + 1 := by omega
          rw [this, Nat.mul_succ]; omega
        calc 2 ^ r * 2 ^ z * 2 ^ bitLen y'
            ≤ (R * 2 ^ Z) * (R ^ bitRuns y' * 2 ^ (Z * (bitRuns y' - 1))) := hmul2
          _ = (R * R ^ bitRuns y') * (2 ^ Z * 2 ^ (Z * (bitRuns y' - 1))) := by ring
          _ = R ^ (1 + bitRuns y') * 2 ^ (Z * (1 + bitRuns y' - 1)) := by rw [hpowR, hpowZ]
  exact hall y y le_rfl hypos hyodd h1runs h0runs

/-- **GLOBAL ALL-NODE BINARY RUN-STRUCTURE & BLOCK-COMPLEXITY (`bitRuns`) CYCLE EXCLUSION (`∀ k ≥ 1`)**:
For EVERY positive odd `k`-step Syracuse cycle (`k ≥ 1`, `x k = x 0`) and EVERY node `x j` (`j ≤ k`):
1. **Sharp trailing `1`-run**: `twoVal (x j + 1) ≤ k`,
2. **Sharp `log₂ 3` `1`-run entropy bound**: EVERY `1`-run `r` anywhere in `x j` satisfies **`2 ^ r < 3 ^ k`**,
3. **Global `bitRuns` magnitude bound (pure `ℕ`, ZERO Baker/Rhin/PNT/log!)**:
   $$x_j \;<\; 2^{\mathrm{bitLen}(x_j)} \;\le\; 2^{k + (2k - 1)(\mathrm{bitRuns}(x_j) - 1)} \cdot 3^{k(\mathrm{bitRuns}(x_j) - 1)}!!$$ -/
theorem collatz_cycle_bitRuns_magnitude_bound {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosSyrChain x v k) (hcyc : x k = x 0) :
    ∀ j ≤ k,
      twoVal (x j + 1) ≤ k ∧
      (∀ b r A B : ℕ, A < 2 ^ b → (b = 0 ∨ A % 2 = 1) →
        x j = A + 2 ^ b * (2 ^ r - 1) + 2 ^ (b + r) * B → 2 ^ r < 3 ^ k) ∧
      2 ^ bitLen (x j) ≤ 2 ^ (k + (2 * k - 1) * (bitRuns (x j) - 1)) * 3 ^ (k * (bitRuns (x j) - 1)) ∧
      x j < 2 ^ (k + (2 * k - 1) * (bitRuns (x j) - 1)) * 3 ^ (k * (bitRuns (x j) - 1)) := by
  have hzero : ∀ (y u : ℕ → ℕ), PosSyrChain y u k → y k = y 0 →
      twoVal (y 0 + 1) ≤ k ∧
      (∀ b r A B : ℕ, A < 2 ^ b → (b = 0 ∨ A % 2 = 1) →
        y 0 = A + 2 ^ b * (2 ^ r - 1) + 2 ^ (b + r) * B → 2 ^ r < 3 ^ k) ∧
      2 ^ bitLen (y 0) ≤ 2 ^ (k + (2 * k - 1) * (bitRuns (y 0) - 1)) * 3 ^ (k * (bitRuns (y 0) - 1)) ∧
      y 0 < 2 ^ (k + (2 * k - 1) * (bitRuns (y 0) - 1)) * 3 ^ (k * (bitRuns (y 0) - 1)) := by
    intro y u hch hyc
    have htr : twoVal (y 0 + 1) ≤ k := collatz_cycle_trailing_ones_le_k_zero hk hch hyc
    have h1r : ∀ b r A B : ℕ, A < 2 ^ b → (b = 0 ∨ A % 2 = 1) →
        y 0 = A + 2 ^ b * (2 ^ r - 1) + 2 ^ (b + r) * B → 2 ^ r < 3 ^ k :=
      fun _ _ _ _ hAlt hApar hsp => collatz_cycle_binary_one_run_pow2_lt_3powk hk hch hyc hAlt hApar hsp
    have h0r : ∀ A B z : ℕ, 0 < A → A % 2 = 1 → 0 < B → B % 2 = 1 →
        y 0 = A + 2 ^ (bitLen A + z) * B → z ≤ 2 * k - 1 := by
      intro A B z hA hAo hB _ hsp
      have := collatz_cycle_zero_run_lt_2k_zero hk hch hyc hA hAo hB hsp; omega
    obtain ⟨hy0pos, hy0odd⟩ := hch.1 0 (Nat.zero_le k)
    -- Peel the FIRST `1`-run (bounded by `r₁ ≤ k`) and apply `binary_pow2_bitLen_le_of_run_bounds` to the rest!
    have hpow_bd : 2 ^ bitLen (y 0) ≤
        2 ^ (k + (2 * k - 1) * (bitRuns (y 0) - 1)) * 3 ^ (k * (bitRuns (y 0) - 1)) := by
      obtain ⟨hpm, hsodd⟩ := twoVal_mul_stripTwos (show 0 < y 0 + 1 by omega)
      set r := twoVal (y 0 + 1)
      set s := stripTwos (y 0 + 1)
      have hr1 : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0, pow_zero, one_mul] at hpm; omega
      set q := s / 2
      have hs_eq : s = 2 * q + 1 := by omega
      have hy_decomp : y 0 = (2 ^ r - 1) + 2 ^ (r + 1) * q := by
        have h1r_pow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        have hmul : 2 ^ r * (2 * q + 1) = 2 ^ (r + 1) * q + 2 ^ r := by rw [pow_succ]; ring
        rw [hs_eq, hmul] at hpm; omega
      have hbr_y : bitRuns (y 0) = 1 + bitRuns q := bitRuns_odd hy0odd
      by_cases hq0 : q = 0
      · have hy_eq : y 0 = 2 ^ r - 1 := by rw [hy_decomp, hq0]; simp
        have hbr1 : bitRuns (y 0) = 1 := by rw [hbr_y, hq0, bitRuns_zero]
        have hbl : bitLen (y 0) = r := by rw [hy_eq, bitLen_two_pow_sub_one]
        rw [hbl, hbr1]; simp only [Nat.sub_self, Nat.mul_zero, add_zero, pow_zero, mul_one]
        exact Nat.pow_le_pow_right (by decide) htr
      · obtain ⟨hpmq, hy'odd⟩ := twoVal_mul_stripTwos (show 0 < q by omega)
        set e := twoVal q
        set y' := stripTwos q
        have hy'pos : 0 < y' := by omega
        set z := 1 + e
        have hy_split : y 0 = (2 ^ r - 1) + 2 ^ (r + z) * y' := by
          have hpow : 2 ^ (r + z) * y' = 2 ^ (r + 1) * (2 ^ e * y') := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
          rw [hy_decomp, ← hpmq, ← hpow]
        have h1pos : 0 < 2 ^ r - 1 := by
          have : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr1); omega
        have h1odd : (2 ^ r - 1) % 2 = 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr1
          have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
          rw [hd, show 1 + d = d + 1 by omega, pow_succ']; omega
        have hbl_1 : bitLen (2 ^ r - 1) = r := bitLen_two_pow_sub_one r
        have hz_le : z ≤ 2 * k - 1 := h0r (2 ^ r - 1) y' z h1pos h1odd hy'pos hy'odd (by rw [hbl_1]; exact hy_split)
        have h1r' : ∀ b' r' A' B' : ℕ, A' < 2 ^ b' → (b' = 0 ∨ A' % 2 = 1) →
            y' = A' + 2 ^ b' * (2 ^ r' - 1) + 2 ^ (b' + r') * B' → 2 ^ r' ≤ 3 ^ k := by
          intro b' r' A' B' hA'lt _ hy'eq
          set A := (2 ^ r - 1) + 2 ^ (r + z) * A'
          have hAlt : A < 2 ^ (r + z + b') := by
            dsimp only [A]
            have h1 : 2 ^ r ≤ 2 ^ (r + z) := Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 2 ^ (r + z) * (A' + 1) ≤ 2 ^ (r + z) * 2 ^ b' := Nat.mul_le_mul_left _ (by omega)
            rw [← pow_add, Nat.mul_add, mul_one] at h2
            have : 2 ^ r - 1 < 2 ^ (r + z) := by omega
            omega
          have hAodd : A % 2 = 1 := by
            dsimp only [A]
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r + z by omega)
            rw [hd, show 1 + d = d + 1 by omega, pow_succ', mul_assoc]; omega
          have hy_lift : y 0 = A + 2 ^ (r + z + b') * (2 ^ r' - 1) + 2 ^ (r + z + b' + r') * B' := by
            dsimp only [A]
            rw [hy_split, hy'eq]
            have hpow1 : 2 ^ (r + z) * 2 ^ b' = 2 ^ (r + z + b') := (pow_add 2 (r + z) b').symm
            have hpow2 : 2 ^ (r + z) * 2 ^ (b' + r') = 2 ^ (r + z + b' + r') := by rw [← pow_add]; congr 1; omega
            calc 2 ^ r - 1 + 2 ^ (r + z) * (A' + 2 ^ b' * (2 ^ r' - 1) + 2 ^ (b' + r') * B')
                = (2 ^ r - 1 + 2 ^ (r + z) * A') + (2 ^ (r + z) * 2 ^ b') * (2 ^ r' - 1) +
                    (2 ^ (r + z) * 2 ^ (b' + r')) * B' := by ring
              _ = (2 ^ r - 1 + 2 ^ (r + z) * A') + 2 ^ (r + z + b') * (2 ^ r' - 1) +
                    2 ^ (r + z + b' + r') * B' := by rw [hpow1, hpow2]
          exact le_of_lt (h1r (r + z + b') r' A B' hAlt (Or.inr hAodd) hy_lift)
        have h0r' : ∀ A' B' z' : ℕ, 0 < A' → A' % 2 = 1 → 0 < B' → B' % 2 = 1 →
            y' = A' + 2 ^ (bitLen A' + z') * B' → z' ≤ 2 * k - 1 := by
          intro A' B' z' hA'pos _ hB'pos hB'odd hy'eq
          set A := (2 ^ r - 1) + 2 ^ (r + z) * A'
          have hAodd : A % 2 = 1 := by
            dsimp only [A]
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r + z by omega)
            rw [hd, show 1 + d = d + 1 by omega, pow_succ', mul_assoc]; omega
          have hAbl : bitLen A = (r + z) + bitLen A' :=
            bitLen_add_mul_two_pow (r + z) (2 ^ r - 1) A' hA'pos (by rw [hbl_1]; omega)
          have hy_lift : y 0 = A + 2 ^ (bitLen A + z') * B' := by
            dsimp only [A]
            rw [hy_split, hy'eq, hAbl, show r + z + bitLen A' + z' = (r + z) + (bitLen A' + z') by omega, pow_add]
            ring
          exact h0r A B' z' (by dsimp only [A]; omega) hAodd hB'pos hB'odd hy_lift
        have hy'_bd := binary_pow2_bitLen_le_of_run_bounds hy'pos hy'odd h1r' h0r'
        have hbr_y' : bitRuns (y 0) = 1 + bitRuns y' := by rw [hbr_y, ← hpmq, bitRuns_mul_two_pow]
        have hbl_y : bitLen (y 0) = (r + z) + bitLen y' := by
          rw [hy_split]; exact bitLen_add_mul_two_pow (r + z) (2 ^ r - 1) y' hy'pos (by rw [hbl_1]; omega)
        have hbr_pos : 1 ≤ bitRuns y' := bitRuns_pos hy'pos
        rw [hbl_y, pow_add, pow_add, hbr_y']
        have h2r_le : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) htr
        have h2z_le : 2 ^ z ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) hz_le
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul h2r_le h2z_le) hy'_bd
        have hpow2 : 2 ^ k * 2 ^ (2 * k - 1) * 2 ^ ((2 * k - 1) * (bitRuns y' - 1)) =
            2 ^ (k + (2 * k - 1) * (1 + bitRuns y' - 1)) := by
          rw [← pow_add, ← pow_add]; congr 1
          have : 1 + bitRuns y' - 1 = (bitRuns y' - 1) + 1 := by omega
          rw [this, Nat.mul_succ]; omega
        have hpow3 : (3 ^ k) ^ bitRuns y' = 3 ^ (k * (1 + bitRuns y' - 1)) := by
          rw [← pow_mul]; congr 2; omega
        calc 2 ^ r * 2 ^ z * 2 ^ bitLen y'
            ≤ (2 ^ k * 2 ^ (2 * k - 1)) * ((3 ^ k) ^ bitRuns y' * 2 ^ ((2 * k - 1) * (bitRuns y' - 1))) := hmul
          _ = (2 ^ k * 2 ^ (2 * k - 1) * 2 ^ ((2 * k - 1) * (bitRuns y' - 1))) * (3 ^ k) ^ bitRuns y' := by ring
          _ = 2 ^ (k + (2 * k - 1) * (1 + bitRuns y' - 1)) * 3 ^ (k * (1 + bitRuns y' - 1)) := by rw [hpow2, hpow3]
    exact ⟨htr, h1r, hpow_bd, lt_of_lt_of_le (bitLen_bounds hy0pos).2.2 hpow_bd⟩
  intro j hjk
  by_cases hjeq : j = k
  · subst hjeq; rw [hcyc]; exact hzero x v hchain hcyc
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc
    · have hjlt : j < k := by omega
      let y : ℕ → ℕ := fun i => x ((j + i) % k)
      let u : ℕ → ℕ := fun i => v ((j + i) % k)
      have hy_chain : PosSyrChain y u k := by
        refine ⟨?_, ?_⟩
        · intro i _; exact hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ hk))
        · intro i hik
          have hlt_m : (j + i) % k < k := Nat.mod_lt _ hk
          obtain ⟨hv1, hstep⟩ := hchain.2 ((j + i) % k) hlt_m
          refine ⟨hv1, ?_⟩
          dsimp only [y, u]
          have hnext : x ((j + (i + 1)) % k) = x ((j + i) % k + 1) := by
            have h1 : j + (i + 1) = (j + i) + 1 := by omega
            by_cases hwrap : (j + i) % k + 1 = k
            · have hmod0 : (j + (i + 1)) % k = 0 := by
                rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), hwrap, Nat.mod_self]
              rw [hmod0, hwrap, hcyc]
            · have hlt2 : (j + i) % k + 1 < k := by omega
              rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt hlt2]
          rw [hnext]; exact hstep
      have hy_cyc : y k = y 0 := by dsimp only [y]; rw [Nat.add_mod_right, add_zero]
      have hres := hzero y u hy_chain hy_cyc
      have hy0 : y 0 = x j := by dsimp only [y]; rw [add_zero, Nat.mod_eq_of_lt hjlt]
      rw [hy0] at hres; exact hres

end GlobalBitRunsExclusion

/-! ## §3. Exact `3x + 1 ↔ 3x - 1` Zero-Run / One-Run Duality (`∀ k ≥ 1`) -/

section ThreeXMinusOneDuality

/-- Positive odd `k`-step `3x - 1` Syracuse chain over `ℕ` (`2^{v_j} x_{j+1} = 3 x_j - 1`). -/
def PosSyrMinusChain (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ j ≤ k, 0 < x j ∧ x j % 2 = 1) ∧
  (∀ j < k, 1 ≤ v j ∧ 2 ^ v j * x (j + 1) = 3 * x j - 1)

def minusLowerOrbit (A₀ : ℕ) : ℕ → ℕ
  | 0 => A₀
  | j + 1 => stripTwos (3 * minusLowerOrbit A₀ j - 1)

def minusLowerShift (A₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => minusLowerShift A₀ j + twoVal (3 * minusLowerOrbit A₀ j - 1)

/-- **EXACT `3x - 1` DUAL `log₂ 3` ZERO-RUN ENTROPY BOUND (`∀ k ≥ 1`)**:
Under `3x - 1`, positive lower chunks contract as `2^{v_j} A_{j+1} = 3 A_j - 1 < 3 A_j`,
swapping `0`-runs and `1`-runs! Hence in EVERY positive odd `k`-step `3x - 1` cycle (`k ≥ 1`),
EVERY internal binary `0`-run `z₀` satisfies **`2 ^ z₀ < 3 ^ k`** AND every nontrivial node
(`x j > 1`) satisfies **`twoVal (x j - 1) ≤ k`**! -/
theorem collatz_minus_cycle_dual_zero_run_and_trailing_zeros {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosSyrMinusChain x v k) (hcyc : x k = x 0) :
    (∀ A₀ B₀ z₀ : ℕ, 0 < A₀ → A₀ % 2 = 1 → 0 < B₀ →
      x 0 = A₀ + 2 ^ (bitLen A₀ + z₀) * B₀ → 2 ^ z₀ < 3 ^ k) ∧
    (1 < x 0 → twoVal (x 0 - 1) ≤ k) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: `2 ^ z₀ < 3 ^ k` for EVERY `0`-run in a `3x - 1` positive cycle!
    intro A₀ B₀ z₀ hA0pos hA0odd hB0pos hx0
    by_contra hge
    push Not at hge
    have hz_strict : 3 ^ k < 2 ^ z₀ := by
      have hne : 3 ^ k ≠ 2 ^ z₀ := by
        intro heq
        have hodd : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; simp
        by_cases hz0 : z₀ = 0
        · rw [hz0] at heq; have : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk); omega
        · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ z₀ by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ'] at heq; omega
      omega
    set b₀ := bitLen A₀
    have hA0lt : A₀ < 2 ^ b₀ := (bitLen_bounds hA0pos).2.2
    have hmain : ∀ j ≤ k,
        0 < minusLowerOrbit A₀ j ∧ minusLowerOrbit A₀ j % 2 = 1 ∧
        2 ^ minusLowerShift A₀ j * minusLowerOrbit A₀ j < 3 ^ j * 2 ^ b₀ ∧
        minusLowerShift A₀ j < b₀ + z₀ ∧
        x j = minusLowerOrbit A₀ j + 2 ^ (b₀ + z₀ - minusLowerShift A₀ j) * (3 ^ j * B₀) := by
      intro j; induction j with
      | zero =>
        intro _
        have hz1 : 1 ≤ z₀ := by
          by_contra h0; have : z₀ = 0 := by omega
          rw [this] at hz_strict; have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide); omega
        simp only [minusLowerOrbit, minusLowerShift, pow_zero, one_mul, Nat.sub_zero]
        exact ⟨hA0pos, hA0odd, hA0lt, by omega, hx0⟩
      | succ j ih =>
        intro hjk
        obtain ⟨hAj_pos, hAj_odd, hAj_lt, hVj_lt, hxj_eq⟩ := ih (by omega)
        set a := minusLowerOrbit A₀ j
        obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (show 0 < 3 * a - 1 by omega)
        set vA := twoVal (3 * a - 1)
        change 2 ^ vA * minusLowerOrbit A₀ (j + 1) = 3 * a - 1 at hpm
        change minusLowerOrbit A₀ (j + 1) % 2 = 1 at hso
        have ha1_pos : 0 < minusLowerOrbit A₀ (j + 1) := by omega
        have hAj1_lt : 2 ^ minusLowerShift A₀ (j + 1) * minusLowerOrbit A₀ (j + 1) < 3 ^ (j + 1) * 2 ^ b₀ := by
          change 2 ^ (minusLowerShift A₀ j + vA) * minusLowerOrbit A₀ (j + 1) < _
          rw [pow_add, mul_assoc, hpm, pow_succ']
          have h1 : 3 * a - 1 < 3 * a := by omega
          have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (a := 2) (n := minusLowerShift A₀ j) (by decide))
          have h3 : 2 ^ minusLowerShift A₀ j * (3 * a) = 3 * (2 ^ minusLowerShift A₀ j * a) := by ring
          have h4 := Nat.mul_lt_mul_of_pos_left hAj_lt (by decide : 0 < 3)
          linarith [h2, h3, h4]
        have hVj1_lt : minusLowerShift A₀ (j + 1) < b₀ + z₀ := by
          have h3le : 3 ^ (j + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hjk
          have hpow_lt : 2 ^ minusLowerShift A₀ (j + 1) < 2 ^ (b₀ + z₀) := by
            calc 2 ^ minusLowerShift A₀ (j + 1)
                ≤ 2 ^ minusLowerShift A₀ (j + 1) * minusLowerOrbit A₀ (j + 1) :=
                  Nat.le_mul_of_pos_right _ ha1_pos
              _ < 3 ^ (j + 1) * 2 ^ b₀ := hAj1_lt
              _ ≤ 3 ^ k * 2 ^ b₀ := Nat.mul_le_mul_right _ h3le
              _ < 2 ^ z₀ * 2 ^ b₀ := Nat.mul_lt_mul_of_pos_right hz_strict (Nat.pow_pos (by decide))
              _ = 2 ^ (b₀ + z₀) := by rw [Nat.mul_comm, ← pow_add]
          by_contra hge2
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show b₀ + z₀ ≤ minusLowerShift A₀ (j + 1) by omega)
          omega
        set rhs := minusLowerOrbit A₀ (j + 1) +
          2 ^ (b₀ + z₀ - minusLowerShift A₀ (j + 1)) * (3 ^ (j + 1) * B₀)
        have h3xj1 : 3 * x j - 1 = 2 ^ vA * rhs := by
          have hexp : 2 ^ vA * 2 ^ (b₀ + z₀ - minusLowerShift A₀ (j + 1)) =
              2 ^ (b₀ + z₀ - minusLowerShift A₀ j) := by
            rw [← pow_add]; congr 1
            change vA + (b₀ + z₀ - (minusLowerShift A₀ j + vA)) = _
            change minusLowerShift A₀ j + vA < b₀ + z₀ at hVj1_lt; omega
          have h3a_ge1 : 1 ≤ 3 * a := by omega
          have hmul3 : 3 * (2 ^ (b₀ + z₀ - minusLowerShift A₀ j) * (3 ^ j * B₀)) =
              2 ^ (b₀ + z₀ - minusLowerShift A₀ j) * (3 * (3 ^ j * B₀)) := by ring
          dsimp only [rhs]
          calc 3 * x j - 1
              = (3 * a - 1) + 2 ^ (b₀ + z₀ - minusLowerShift A₀ j) * (3 * (3 ^ j * B₀)) := by
                  rw [hxj_eq, Nat.mul_add, hmul3]; omega
            _ = 2 ^ vA * minusLowerOrbit A₀ (j + 1) +
                  2 ^ vA * 2 ^ (b₀ + z₀ - minusLowerShift A₀ (j + 1)) * (3 ^ (j + 1) * B₀) := by
                  rw [← hpm, ← hexp, pow_succ']; ring
            _ = 2 ^ vA * (minusLowerOrbit A₀ (j + 1) +
                  2 ^ (b₀ + z₀ - minusLowerShift A₀ (j + 1)) * (3 ^ (j + 1) * B₀)) := by ring
        have hrhs_odd : rhs % 2 = 1 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b₀ + z₀ - minusLowerShift A₀ (j + 1) by omega)
          dsimp only [rhs]; rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
        have hx_next_odd := (hchain.1 (j + 1) hjk).2
        rw [h3xj1] at hx_step
        have huniq1 := twoVal_unique hx_next_odd hx_step
        have huniq2 := twoVal_unique hrhs_odd (rfl : 2 ^ vA * rhs = 2 ^ vA * rhs)
        have hxj1_eq : x (j + 1) = rhs := by rw [← huniq1.2, huniq2.2]
        exact ⟨ha1_pos, hso, hAj1_lt, hVj1_lt, hxj1_eq⟩
    obtain ⟨hAk_pos, _, hAk_strict, hVk_lt, hxk_eq⟩ := hmain k le_rfl
    set Ak := minusLowerOrbit A₀ k
    set Vk := minusLowerShift A₀ k
    have hVk_ge1 : 1 ≤ Vk := by
      have hk1 : k = (k - 1) + 1 := by omega
      have hprev := hmain (k - 1) (by omega)
      set a := minusLowerOrbit A₀ (k - 1)
      obtain ⟨hpm, _⟩ := twoVal_mul_stripTwos (show 0 < 3 * a - 1 by omega)
      have hv1 : 1 ≤ twoVal (3 * a - 1) := by
        by_contra h0; have hv0 : twoVal (3 * a - 1) = 0 := by omega
        rw [hv0, pow_zero, one_mul] at hpm; omega
      dsimp only [Vk]; rw [hk1]; simp only [minusLowerShift]
      change 1 ≤ minusLowerShift A₀ (k - 1) + twoVal (3 * a - 1); omega
    have hAk_lt : Ak < 2 ^ (b₀ + z₀ - Vk) := by
      have hmul : 2 ^ Vk * Ak < 2 ^ Vk * 2 ^ (b₀ + z₀ - Vk) := by
        have hpow : 2 ^ Vk * 2 ^ (b₀ + z₀ - Vk) = 2 ^ z₀ * 2 ^ b₀ := by
          rw [← pow_add, show Vk + (b₀ + z₀ - Vk) = b₀ + z₀ by omega, pow_add, Nat.mul_comm]
        calc 2 ^ Vk * Ak < 3 ^ k * 2 ^ b₀ := hAk_strict
          _ < 2 ^ z₀ * 2 ^ b₀ := Nat.mul_lt_mul_of_pos_right hz_strict (Nat.pow_pos (by decide))
          _ = 2 ^ Vk * 2 ^ (b₀ + z₀ - Vk) := hpow.symm
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hdiff_eq : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ)) = (A₀ : ℤ) - (Ak : ℤ) := by
      have hpow : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ (b₀ + z₀) := by
        rw [← pow_add, show b₀ + z₀ - Vk + Vk = b₀ + z₀ by omega]
      have hxk0_nat : Ak + 2 ^ (b₀ + z₀ - Vk) * (3 ^ k * B₀) = A₀ + 2 ^ (b₀ + z₀) * B₀ := by rw [← hxk_eq, hcyc, hx0]
      have hxk0 : (Ak : ℤ) + (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((3 : ℤ) ^ k * (B₀ : ℤ)) = (A₀ : ℤ) + (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by
        exact_mod_cast hxk0_nat
      calc (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ))
          = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((3 : ℤ) ^ k * (B₀ : ℤ)) - ((2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk) * (B₀ : ℤ) := by ring
        _ = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((3 : ℤ) ^ k * (B₀ : ℤ)) - (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by rw [hpow]
        _ = (A₀ : ℤ) - (Ak : ℤ) := by linarith
    have hdiff_abs : 2 ^ (b₀ + z₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀) = ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
      have := congrArg Int.natAbs hdiff_eq
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at this; simpa using this
    have hz_ge2 : 2 ≤ z₀ := by
      by_contra hlt
      have hz1 : z₀ ≤ 1 := by omega
      have h2le2 : 2 ^ z₀ ≤ 2 := le_trans (Nat.pow_le_pow_right (by decide) hz1) (by decide)
      have h3ge3 : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
      omega
    by_cases hVk_le : Vk ≤ z₀
    · have hodd3 : ((3 : ℤ) ^ k) % 2 ≠ 0 := by
        have : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; simp
        have : ((3 ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
        simpa using (show ((3 ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
      have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hVk_ge1
        rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
      have hge1 : 1 ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := Int.natAbs_pos.mpr (by intro h0; omega)
      have hlhs : 2 ^ (b₀ + z₀ - Vk) ≤ ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
        rw [← hdiff_abs]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hge1 hB0pos)
      have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - Vk) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h2z_le : 2 ^ z₀ ≤ 2 ^ (Vk - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2Vk : 2 ^ Vk = 2 * 2 ^ (Vk - 1) := by
        have : Vk = (Vk - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hdiff_ge : 2 ^ (Vk - 1) ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
        have hlt_z : (3 : ℤ) ^ k < (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast lt_of_lt_of_le hz_strict h2z_le
        have h2Vk_z : (2 : ℤ) ^ Vk = 2 * (2 : ℤ) ^ (Vk - 1) := by exact_mod_cast h2Vk
        have hsub : (2 : ℤ) ^ (Vk - 1) ≤ (2 : ℤ) ^ Vk - (3 : ℤ) ^ k := by linarith
        have habs_eq : ((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs = ((2 : ℤ) ^ Vk - (3 : ℤ) ^ k).natAbs := by
          rw [← Int.natAbs_neg]; congr 1; ring
        have hnat : ((2 ^ (Vk - 1) : ℕ) : ℤ) ≤ (2 : ℤ) ^ Vk - (3 : ℤ) ^ k := by simpa using hsub
        rw [habs_eq]; omega
      have hpow_cancel : 2 ^ (b₀ + z₀ - Vk) * 2 ^ (Vk - 1) = 2 ^ (b₀ + z₀ - 1) := by rw [← pow_add]; congr 1; omega
      have hlhs : 2 ^ (b₀ + z₀ - 1) ≤ ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
        rw [← hdiff_abs, ← hpow_cancel]
        exact Nat.mul_le_mul_left _ (le_trans hdiff_ge (Nat.le_mul_of_pos_right _ hB0pos))
      have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow2 : 2 ^ (b₀ + z₀ - Vk) ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · -- Part 2: `twoVal (x 0 - 1) ≤ k` for EVERY nontrivial `3x - 1` cycle (`x 0 > 1`)!
    intro hxgt1
    by_contra hgt
    push Not at hgt
    obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (show 0 < x 0 - 1 by omega)
    set m := 2 ^ (twoVal (x 0 - 1) - (k + 1)) * stripTwos (x 0 - 1)
    have hmpos : 0 < m := by
      dsimp only [m]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hx0_m : x 0 = 1 + 2 ^ (k + 1) * m := by
      have h1 : 2 ^ (k + 1) * m = x 0 - 1 := by
        dsimp only [m]
        rw [← mul_assoc, ← pow_add, show k + 1 + (twoVal (x 0 - 1) - (k + 1)) = twoVal (x 0 - 1) by omega]
        exact hpm
      omega
    have hall : ∀ j ≤ k, x j = 1 + 2 ^ (k + 1 - j) * (3 ^ j * m) := by
      intro j; induction j with
      | zero => intro _; simpa using hx0_m
      | succ j ih =>
        intro hjk
        have hxj := ih (by omega)
        obtain ⟨_, hx_step⟩ := hchain.2 j (by omega)
        have hx_next_odd := (hchain.1 (j + 1) hjk).2
        have hpow : 2 ^ (k + 1 - j) = 2 * 2 ^ (k + 1 - (j + 1)) := by
          have : k + 1 - j = (k + 1 - (j + 1)) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        set target := 1 + 2 ^ (k + 1 - (j + 1)) * (3 ^ (j + 1) * m)
        have htarget_odd : target % 2 = 1 := by
          dsimp only [target]
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k + 1 - (j + 1) by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have h3x1 : 3 * x j - 1 = 2 ^ 1 * target := by
          have h3 : 3 * (1 + 2 * 2 ^ (k + 1 - (j + 1)) * (3 ^ j * m)) =
              3 + 2 * (2 ^ (k + 1 - (j + 1)) * (3 * 3 ^ j * m)) := by ring
          dsimp only [target]; rw [hxj, hpow, pow_one, pow_succ', h3]; omega
        rw [h3x1] at hx_step
        have huniq1 := twoVal_unique hx_next_odd hx_step
        have huniq2 := twoVal_unique htarget_odd (rfl : 2 ^ 1 * target = 2 ^ 1 * target)
        rw [← huniq1.2, huniq2.2]
    have hxk := hall k le_rfl
    rw [hcyc, hx0_m, show k + 1 - k = 1 by omega, pow_one, pow_succ'] at hxk
    have h3eq2 : 2 ^ k = 3 ^ k := by
      have h1 : (2 * m) * 2 ^ k = (2 * m) * 3 ^ k := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hlt : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    omega

end ThreeXMinusOneDuality

/-! ## §4. Sharp `3x + 1` vs `3x - 1` Separation & Mandatory Double Falsification -/

section DoubleFalsification

def syracuseMinusStep (x : ℕ) : ℕ := stripTwos (3 * x - 1)

def syracuseMinusIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => syracuseMinusIter k (syracuseMinusStep x)

/-- **Falsification 1 & Direct `3x + 1` vs `3x - 1` Separation**:
1. The `k = 2` integral `3x - 1` cycle `{5, 7}` **DIRECTLY VIOLATES** `3x + 1`'s trailing-ones
   theorem (`twoVal (7 + 1) = 3 > 2 = k`!) while **EXACTLY ATTAINING** the dual `3x - 1` trailing-zeros
   theorem (`twoVal (5 - 1) = 2 = k`!),
2. Both `{5, 7}` (`k = 2`) and `{17..91}` (`k = 7`) obey the dual `3x - 1` bounds (`twoVal (x - 1) ≤ k`
   and `bitRuns ≤ 3`)! -/
theorem falsification_three_x_minus_one_direct_separation_and_dual_sharpness :
    (syracuseMinusIter 2 5 = 5 ∧ syracuseMinusIter 7 17 = 17) ∧
    (twoVal (7 + 1) = 3 ∧ 2 < twoVal (7 + 1) ∧ twoVal (5 - 1) = 2) ∧
    (∀ x ∈ [5, 7], twoVal (x - 1) ≤ 2 ∧ bitRuns x ≤ 2) ∧
    (∀ x ∈ [17, 25, 37, 55, 41, 61, 91], twoVal (x - 1) ≤ 7 ∧ bitRuns x ≤ 3) := by
  decide

/-- **Falsification 2 (Primitive Positive `ℤ_{(2)}` Rational `3x + 1` Cycles)**:
Primitive positive odd-denominator `ℤ_{(2)}` rational cycles (`5/7`, `1/5`, `19/23`) escape integral
cycle rigidity via odd denominator division `2^{V_k} - 3^k ∣ D`! -/
theorem falsification_rational_z2_positive_cycles :
    (3 * (5 : ℤ) + 7 = 2 ^ 1 * 11 ∧ 3 * (11 : ℤ) + 7 = 2 ^ 3 * 5 ∧ Nat.gcd 5 7 = 1 ∧ 2 ^ 4 - 3 ^ 2 = 7) ∧
    (3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ Nat.gcd 1 5 = 1 ∧ 2 ^ 3 - 3 ^ 1 = 5) ∧
    (3 * (19 : ℤ) + 23 = 2 ^ 4 * 5 ∧ 3 * (5 : ℤ) + 23 = 2 ^ 1 * 19 ∧ Nat.gcd 19 23 = 1 ∧ 2 ^ 5 - 3 ^ 2 = 23) := by
  decide

end DoubleFalsification

end UniversalOneRunBitRunsAndDuality
end
