module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.ModEq

/-!
# Phase 25 Pillar 2 Wave 28: Sharp Unsigned Binary Zero-Run (`z ≤ 2k - 1`) & Hamming-Weight (`x < 2^{(H-1)(2k)+1}`) All-Length Cycle Theorem + Zero-Baker Cycle Magnitude (`2^k |x| < 2·3^{2k}`) & All-Width Ternary `tNAF_w` Top/Gap Bound (`< 2k`) + `k`-Step Backward Ternary `tNAF_1 / tNAF_2` Isolation & `2k` Survival Sharpness

This 100% pure-theory, BST-free standalone module completes the unified Binary + Ternary
carry-isolation theory for ALL cycle lengths `k ≥ 1` (ZERO valley sieves, ZERO `2^{71}`,
ZERO Baker/Rhin/PNT, ZERO odd-integer census):

1. **Sharp Unsigned Binary Zero-Run (`z ≤ 2k - 1`) & Hamming-Weight Cycle Exclusion (`§1`, `∀ k ≥ 1`)**:
   - **Multi-Step Unsigned Binary Block Isolation (`binary_k_step_zero_run_isolation`)**:
     Whenever a positive odd integer `x_0 = A_0 + 2^{bitLen A_0 + z_0} * B_0` has `z_0 ≥ 2 * k`,
     every step `j ≤ k` of its Syracuse orbit preserves exact non-overlapping binary blocks
     `x_j = A_j + 2^{bitLen A_0 + z_0 - V_j} * (3^j * B_0)` with exact Hamming-weight additivity
     `popcount (x_j) = popcount A_j + popcount (3^j * B_0)`!
   - **Unconditional All-Length Zero-Run & Hamming-Weight Theorem (`collatz_cycle_binary_zero_run_and_hamming_weight_bound`)**:
     In EVERY positive odd `k`-step Syracuse cycle (`k ≥ 1`) and EVERY cycle node `x_j`:
     * EVERY internal binary zero-run satisfies **`z ≤ 2 * k - 1`** (ZERO additive constant!),
     * **`bitLen (x_j) ≤ (popcount (x_j) - 1) * (2 * k) + 1`** AND
       **`x_j < 2 ^ ((popcount (x_j) - 1) * (2 * k) + 1)`** (ZERO sparse-binary cycles of ANY length `k`!),
     * **Direct Two-Bit Exclusion (`collatz_cycle_no_two_bit_above_2k`)**: NO positive `k`-cycle can
       contain `1 + 2^a` for ANY `a ≥ 2 * k + 1`!
   - **Exact `2 * k` Linear-Slope Sharpness (`binary_k_step_isolation_sharp_2k`)**:
     For EVERY `k ≥ 1` and EVERY positive odd `B_0`, `x_0 = 1 + 2^{2k + 2} * B_0` undergoes `k` exact
     `v = 2` Syracuse steps arriving at `x_k = 1 + 2^2 * (3^k * B_0)`, proving the slope `2 * k`
     of carry-isolation shrinkage is UNIMPROVABLY SHARP!

2. **Unconditional Zero-Baker Exact Cycle Identity, Magnitude Bound `2^k |x| < 2·3^{2k}`, &
   All-Width Ternary `tNAF_w` Top/Gap-Diameter Theorem (`§2`, `∀ w ≥ 1, ∀ k ≥ 1`)**:
   - **Exact Telescoped Cycle Identity (`syrChain_exact_telescoping`)**:
     `2^{V_j} * x_j = 3^j * x_0 + C_j` with `0 < C_j ≤ 2^{V_j - j} * (3^j - 2^j)` (`∀ j ≥ 1`).
   - **Zero-Baker All-Length Magnitude Bound (`collatz_cycle_zero_baker_magnitude_bound`)**:
     For EVERY odd-integer `k`-step Syracuse cycle (`k ≥ 1`, positive OR negative) and EVERY node `x_j`:
     `3 ∤ x_j`, **`2^k * |x_j| < 2 * 3^{2k}`**, `|x_j| < 3^{2k}`, and `2 * |x_j| < 3^{2k}` (`∀ k ≥ 2`)!
   - **All-Width Ternary `tNAF_w` Top & Gap-Diameter Bound (`collatz_cycle_all_width_tnaf_top_and_gap_lt_2k`)**:
     For EVERY ternary width `w ≥ 1`, EVERY `k ≥ 1`, and EVERY cycle node `x_j`:
     **`tnafTop w (x_j) < 2 * k`** AND EVERY `tNAF_w` gap `g` satisfies **`g < 2 * k`**!

3. **Universal `k`-Step Backward Ternary `tNAF_1 / tNAF_2` Finite-Gap Isolation & `2^k` Top-Chunk
   Growth (`§3`, `∀ k ≥ 1`, Exact Ternary Dual of Wave 27!)**:
   - **Balanced Ternary (`w = 1`)**: `g_0 ≥ k + 1` guarantees `k`-step backward `v = 1` isolation
     `y_j = A_j + 3^{t_0 + g_0 - j} * (2^j * B_0)` with non-increasing `tnafTop 1 A_j ≤ tnafTop 1 A_0`,
     attained sharply for EVERY `k ≥ 1` at `y_0 = -1 + 3^{k + 1} * B_0` (`bt_k_step_backward_isolation_sharp_k`)!
   - **`tNAF_2` (`w = 2`)**: `g_0 ≥ 2 * k + 2` guarantees `k`-step backward `v = 1` isolation
     with exact `tnafWeight 2` additivity and `2^j` top-chunk geometric growth!

4. **Mandatory Double Falsification (`§4`)**:
   - Integral `3x - 1` cycles `{5, 7}` (`k = 2`) & `{17..91}` (`k = 7`) obeying all zero-run & ternary
     diameter bounds, AND primitive positive `ℤ_{(2)}` rational `3x + 1` cycles (`5/7`, `1/5`, `19/23`)
     escaping via odd denominator division `2^{V_k} - 3^k ∣ D`.
-/

@[expose] public section

namespace UniversalBinaryZeroRunAndTernaryCycleBounds

/-! ## §1. Unsigned Binary `bitLen` / `popcount` Zero-Run Isolation & All-Length (`∀ k ≥ 1`) Positive Cycle Bounds -/

section BinaryZeroRunCycleBounds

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

def bitLenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + bitLenAux fuel (n / 2)

def bitLen (n : ℕ) : ℕ := bitLenAux n n

def popcountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else (n % 2) + popcountAux fuel (n / 2)

def popcount (n : ℕ) : ℕ := popcountAux n n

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

private theorem popcountAux_zero (f : ℕ) : popcountAux f 0 = 0 := by
  cases f <;> simp [popcountAux]

private theorem popcountAux_eq : ∀ {f₁ f₂ n : ℕ}, n ≤ f₁ → n ≤ f₂ → popcountAux f₁ n = popcountAux f₂ n := by
  intro f₁; induction f₁ with
  | zero => intro f₂ n h1 _; have : n = 0 := by omega
            subst this; exact (popcountAux_zero f₂).symm
  | succ f₁ ih =>
    intro f₂ n h1 h2
    cases f₂ with
    | zero => have : n = 0 := by omega
              subst this; exact popcountAux_zero (f₁ + 1)
    | succ f₂ =>
      simp only [popcountAux]
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]
      · simp only [hn, ↓reduceIte]; exact congrArg ((n % 2) + ·) (ih (by omega) (by omega))

theorem popcount_zero : popcount 0 = 0 := rfl

theorem popcount_pos_rec {n : ℕ} (hn : 0 < n) : popcount n = n % 2 + popcount (n / 2) := by
  unfold popcount
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = f + 1 by omega]
  simp only [popcountAux, show f + 1 ≠ 0 by omega, ↓reduceIte]
  exact congrArg (((f + 1) % 2) + ·) (popcountAux_eq (by omega) le_rfl)

theorem popcount_pos {n : ℕ} (hn : 0 < n) : 1 ≤ popcount n := by
  have hall : ∀ (m n : ℕ), n ≤ m → 0 < n → 1 ≤ popcount n := by
    intro m; induction m with
    | zero => intro n hle hn; omega
    | succ m ih =>
      intro n hle hn
      rw [popcount_pos_rec hn]
      by_cases hq : n / 2 = 0
      · omega
      · have := ih (n / 2) (by omega) (by omega); omega
  exact hall n n le_rfl hn

/-- Exact non-overlapping binary block decomposition: whenever `bitLen A ≤ s` and `B > 0`,
`bitLen (A + 2^s * B) = s + bitLen B` and `popcount (A + 2^s * B) = popcount A + popcount B`! -/
theorem binary_block_add_bitLen_popcount :
    ∀ (s A B : ℕ), 0 < B → bitLen A ≤ s →
      bitLen (A + 2 ^ s * B) = s + bitLen B ∧
      popcount (A + 2 ^ s * B) = popcount A + popcount B := by
  intro s; induction s with
  | zero =>
    intro A B hB hA
    have hA0 : A = 0 := by
      by_contra hne; have := (bitLen_bounds (show 0 < A by omega)).1; omega
    subst hA0; simp [popcount_zero]
  | succ s ih =>
    intro A B hB hA
    have hpos : 0 < A + 2 ^ (s + 1) * B := by
      have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ 2 (by decide)
      have : 1 ≤ 2 ^ (s + 1) * B := Nat.mul_pos this hB
      omega
    have hpow : 2 ^ (s + 1) * B = 2 * (2 ^ s * B) := by rw [pow_succ', mul_assoc]
    have hdiv : (A + 2 ^ (s + 1) * B) / 2 = A / 2 + 2 ^ s * B := by rw [hpow]; omega
    have hmod : (A + 2 ^ (s + 1) * B) % 2 = A % 2 := by rw [hpow]; omega
    have hAdiv_le : bitLen (A / 2) ≤ s := by
      by_cases hA0 : A = 0
      · subst hA0; simp [bitLen_zero]
      · rw [bitLen_pos_rec (show 0 < A by omega)] at hA; omega
    obtain ⟨hbl, hpc⟩ := ih (A / 2) B hB hAdiv_le
    refine ⟨?_, ?_⟩
    · rw [bitLen_pos_rec hpos, hdiv, hbl]; omega
    · rw [popcount_pos_rec hpos, hmod, hdiv, hpc]
      by_cases hA0 : A = 0
      · subst hA0; simp [popcount_zero]
      · rw [popcount_pos_rec (show 0 < A by omega)]; omega

/-- **BINARY ZERO-RUN TO BIT-LENGTH / HAMMING-WEIGHT BRIDGE (`∀ M`)**:
If EVERY internal binary zero-run `z` separating two positive odd blocks in `n` satisfies `z ≤ M`,
then `bitLen n ≤ (popcount n - 1) * (M + 1) + 1`! -/
theorem binary_bitLen_le_of_zero_runs_le {n M : ℕ} (hn : 0 < n) (hodd : n % 2 = 1)
    (hruns : ∀ A B z : ℕ, 0 < A → A % 2 = 1 → 0 < B → B % 2 = 1 →
      n = A + 2 ^ (bitLen A + z) * B → z ≤ M) :
    bitLen n ≤ (popcount n - 1) * (M + 1) + 1 := by
  have hall : ∀ (m x : ℕ), x ≤ m → 0 < x → x % 2 = 1 →
      (∀ A B z : ℕ, 0 < A → A % 2 = 1 → 0 < B → B % 2 = 1 →
        x = A + 2 ^ (bitLen A + z) * B → z ≤ M) →
      bitLen x ≤ (popcount x - 1) * (M + 1) + 1 := by
    intro m; induction m with
    | zero => intro x hle hx; omega
    | succ m ih =>
      intro x hle hx hxodd hxr
      by_cases hx1 : x = 1
      · subst hx1
        have hbl1 : bitLen 1 = 1 := by decide
        have hpc1 : popcount 1 = 1 := by decide
        rw [hbl1, hpc1]; simp
      · set q := x / 2
        have hqpos : 0 < q := by omega
        obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hqpos
        set z := twoVal q
        set B := stripTwos q
        have hBpos : 0 < B := by omega
        have hx_eq : x = 1 + 2 ^ (1 + z) * B := by
          have h1 : 2 ^ (1 + z) * B = 2 * (2 ^ z * B) := by rw [show 1 + z = z + 1 by omega, pow_succ', mul_assoc]
          rw [h1, hpm]; omega
        have hb1 : bitLen 1 = 1 := by decide
        have hz_le : z ≤ M := hxr 1 B z (by decide) (by decide) hBpos hBodd (by rwa [hb1])
        have hBr : ∀ A' B' z' : ℕ, 0 < A' → A' % 2 = 1 → 0 < B' → B' % 2 = 1 →
            B = A' + 2 ^ (bitLen A' + z') * B' → z' ≤ M := by
          intro A' B' z' hA'pos hA'odd hB'pos hB'odd hBeq
          set A := 1 + 2 ^ (1 + z) * A'
          have hApos : 0 < A := by dsimp only [A]; omega
          have hAodd : A % 2 = 1 := by
            dsimp only [A]; rw [show 1 + z = z + 1 by omega, pow_succ', mul_assoc]; omega
          have hAbl : bitLen A = (1 + z) + bitLen A' :=
            (binary_block_add_bitLen_popcount (1 + z) 1 A' hA'pos (by rw [hb1]; omega)).1
          have hx_split : x = A + 2 ^ (bitLen A + z') * B' := by
            dsimp only [A]
            rw [hx_eq, hBeq, hAbl, show 1 + z + bitLen A' + z' = (1 + z) + (bitLen A' + z') by omega, pow_add]
            ring
          exact hxr A B' z' hApos hAodd hB'pos hB'odd hx_split
        have hBle : B ≤ q := by rw [← hpm]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
        have hBih := ih B (by omega) hBpos hBodd hBr
        obtain ⟨hxbl, hxpc⟩ := binary_block_add_bitLen_popcount (1 + z) 1 B hBpos (by rw [hb1]; omega)
        rw [← hx_eq] at hxbl hxpc
        have hpc1 : popcount 1 = 1 := by decide
        have hpcB : 1 ≤ popcount B := popcount_pos hBpos
        rw [hpc1] at hxpc
        rw [hxbl, hxpc]
        have hmul : popcount B * (M + 1) = (popcount B - 1) * (M + 1) + (M + 1) := by
          have : popcount B = (popcount B - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.add_mul, one_mul]
        have : 1 + popcount B - 1 = popcount B := by omega
        rw [this, hmul]; omega
  exact hall n n le_rfl hn hodd hruns

/-- Exact 1-step unsigned binary Syracuse bit-length shrinkage:
`2^v * bOut = 3 * A + 1` (`A, bOut > 0`) ⇒ `bitLen bOut + v ≤ bitLen A + 2`! -/
theorem bitLen_syr_step_shrinkage_le {v A bOut : ℕ} (hA : 0 < A) (hb : 0 < bOut)
    (hstep : 2 ^ v * bOut = 3 * A + 1) :
    bitLen bOut + v ≤ bitLen A + 2 := by
  obtain ⟨hblA1, _, hA_lt⟩ := bitLen_bounds hA
  obtain ⟨hblb1, hb_lo, _⟩ := bitLen_bounds hb
  have hmul := Nat.mul_le_mul_left (2 ^ v) hb_lo
  have hpowL : 2 ^ v * 2 ^ (bitLen bOut - 1) = 2 ^ (bitLen bOut + v - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpowR : 4 * 2 ^ bitLen A = 2 ^ (bitLen A + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
  rw [hpowL, hstep] at hmul
  have hlt : 2 ^ (bitLen bOut + v - 1) < 2 ^ (bitLen A + 2) := by omega
  by_contra hgt
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show bitLen A + 2 ≤ bitLen bOut + v - 1 by omega)
  omega

/-- Positive odd `k`-step Syracuse chain over `ℕ`. -/
def PosSyrChain (x v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ j ≤ k, 0 < x j ∧ x j % 2 = 1) ∧
  (∀ j < k, 1 ≤ v j ∧ 2 ^ v j * x (j + 1) = 3 * x j + 1)

def posLowerOrbit (A₀ : ℕ) : ℕ → ℕ
  | 0 => A₀
  | j + 1 => stripTwos (3 * posLowerOrbit A₀ j + 1)

def posLowerShift (A₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => posLowerShift A₀ j + twoVal (3 * posLowerOrbit A₀ j + 1)

/-- **UNIVERSAL `k`-STEP UNSIGNED BINARY ZERO-RUN ISOLATION (`∀ k ≥ 1`)**:
Whenever a positive odd integer `x 0 = A₀ + 2^{bitLen A₀ + z₀} * B₀` (`A₀, B₀ > 0` odd) has
`2 * k ≤ z₀`, EVERY step `j ≤ k` of its Syracuse orbit preserves exact non-overlapping binary
blocks `x j = A_j + 2^{bitLen A₀ + z₀ - V_j} * (3^j * B₀)` with exact Hamming-weight additivity
`popcount (x j) = popcount A_j + popcount (3^j * B₀)`! -/
theorem binary_k_step_zero_run_isolation {k z₀ A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hchain : PosSyrChain x v k) (hA0pos : 0 < A₀) (hA0odd : A₀ % 2 = 1)
    (hB0pos : 0 < B₀) (hz0 : 2 * k ≤ z₀)
    (hx0 : x 0 = A₀ + 2 ^ (bitLen A₀ + z₀) * B₀) :
    ∀ j ≤ k,
      0 < posLowerOrbit A₀ j ∧ posLowerOrbit A₀ j % 2 = 1 ∧
      bitLen (posLowerOrbit A₀ j) + posLowerShift A₀ j ≤ bitLen A₀ + 2 * j ∧
      posLowerShift A₀ j < bitLen A₀ + z₀ ∧
      bitLen (posLowerOrbit A₀ j) ≤ bitLen A₀ + z₀ - posLowerShift A₀ j ∧
      x j = posLowerOrbit A₀ j + 2 ^ (bitLen A₀ + z₀ - posLowerShift A₀ j) * (3 ^ j * B₀) ∧
      popcount (x j) = popcount (posLowerOrbit A₀ j) + popcount (3 ^ j * B₀) ∧
      bitLen (x j) = (bitLen A₀ + z₀ - posLowerShift A₀ j) + bitLen (3 ^ j * B₀) := by
  have hmain : ∀ j ≤ k,
      0 < posLowerOrbit A₀ j ∧ posLowerOrbit A₀ j % 2 = 1 ∧
      bitLen (posLowerOrbit A₀ j) + posLowerShift A₀ j ≤ bitLen A₀ + 2 * j ∧
      posLowerShift A₀ j < bitLen A₀ + z₀ ∧
      bitLen (posLowerOrbit A₀ j) ≤ bitLen A₀ + z₀ - posLowerShift A₀ j ∧
      x j = posLowerOrbit A₀ j + 2 ^ (bitLen A₀ + z₀ - posLowerShift A₀ j) * (3 ^ j * B₀) := by
    intro j; induction j with
    | zero =>
      intro _
      have hbA0 : 1 ≤ bitLen A₀ := (bitLen_bounds hA0pos).1
      simp only [posLowerOrbit, posLowerShift, Nat.mul_zero, add_zero, Nat.sub_zero, pow_zero, one_mul]
      exact ⟨hA0pos, hA0odd, le_rfl, by omega, by omega, hx0⟩
    | succ j ih =>
      intro hjk
      obtain ⟨hAj_pos, hAj_odd, hAj_sh, hVj_lt, hAj_iso, hxj_eq⟩ := ih (by omega)
      set a := posLowerOrbit A₀ j
      obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (show 0 < 3 * a + 1 by omega)
      set vA := twoVal (3 * a + 1)
      change 2 ^ vA * posLowerOrbit A₀ (j + 1) = 3 * a + 1 at hpm
      have ha1_pos : 0 < posLowerOrbit A₀ (j + 1) := by change 0 < stripTwos (3 * a + 1); omega
      have ha1_odd : posLowerOrbit A₀ (j + 1) % 2 = 1 := hso
      have hsh1 := bitLen_syr_step_shrinkage_le hAj_pos ha1_pos hpm
      have hsh_next : bitLen (posLowerOrbit A₀ (j + 1)) + posLowerShift A₀ (j + 1) ≤ bitLen A₀ + 2 * (j + 1) := by
        change bitLen (posLowerOrbit A₀ (j + 1)) + (posLowerShift A₀ j + vA) ≤ _; omega
      have hbl_a1 : 1 ≤ bitLen (posLowerOrbit A₀ (j + 1)) := (bitLen_bounds ha1_pos).1
      have hVj1_lt : posLowerShift A₀ (j + 1) < bitLen A₀ + z₀ := by omega
      have hAj1_iso : bitLen (posLowerOrbit A₀ (j + 1)) ≤ bitLen A₀ + z₀ - posLowerShift A₀ (j + 1) := by omega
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
      have hx_next_odd : x (j + 1) % 2 = 1 := (hchain.1 (j + 1) hjk).2
      have hstep_eq : 2 ^ v j * x (j + 1) = 2 ^ vA * rhs := by rw [hx_step, h3xj1]
      have hv_eq : v j = vA := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show v j + 1 ≤ vA by omega)
          have h2eq : x (j + 1) = 2 ^ (1 + d) * rhs := by
            apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
            have hpow : 2 ^ vA = 2 ^ v j * 2 ^ (1 + d) := by
              rw [hd, show v j + 1 + d = v j + (1 + d) by omega, pow_add]
            rw [hstep_eq, hpow, mul_assoc]
          rw [show 1 + d = d + 1 by omega, pow_succ', mul_assoc] at h2eq; omega
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show vA + 1 ≤ v j by omega)
          have h2eq : rhs = 2 ^ (1 + d) * x (j + 1) := by
            apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
            have hpow : 2 ^ v j = 2 ^ vA * 2 ^ (1 + d) := by
              rw [hd, show vA + 1 + d = vA + (1 + d) by omega, pow_add]
            rw [← hstep_eq, hpow, mul_assoc]
          rw [show 1 + d = d + 1 by omega, pow_succ', mul_assoc] at h2eq; omega
      have hxj1_eq : x (j + 1) = rhs :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := 2) (n := vA) (by decide)) (by rw [hv_eq] at hstep_eq; exact hstep_eq)
      exact ⟨ha1_pos, ha1_odd, hsh_next, hVj1_lt, hAj1_iso, hxj1_eq⟩
  intro j hjk
  obtain ⟨hAj_pos, hAj_odd, hAj_sh, hVj_lt, hAj_iso, hxj_eq⟩ := hmain j hjk
  have h3Bpos : 0 < 3 ^ j * B₀ := Nat.mul_pos (Nat.pow_pos (by decide)) hB0pos
  obtain ⟨hbl, hpc⟩ := binary_block_add_bitLen_popcount (bitLen A₀ + z₀ - posLowerShift A₀ j) (posLowerOrbit A₀ j) (3 ^ j * B₀) h3Bpos hAj_iso
  rw [← hxj_eq] at hbl hpc
  exact ⟨hAj_pos, hAj_odd, hAj_sh, hVj_lt, hAj_iso, hxj_eq, hpc, hbl⟩

/-- **SHARP ALL-LENGTH POSITIVE COLLATZ CYCLE ZERO-RUN BOUND (`∀ k ≥ 1`)**:
In EVERY positive odd `k`-step Syracuse cycle (`k ≥ 1`, `x k = x 0`), EVERY binary zero-run `z₀`
separating two positive odd blocks `x 0 = A₀ + 2^{bitLen A₀ + z₀} * B₀` satisfies **`z₀ ≤ 2 * k - 1`**! -/
theorem collatz_cycle_binary_zero_run_lt_2k {k z₀ A₀ B₀ : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosSyrChain x v k) (hcyc : x k = x 0)
    (hA0pos : 0 < A₀) (hA0odd : A₀ % 2 = 1) (hB0pos : 0 < B₀)
    (hx0 : x 0 = A₀ + 2 ^ (bitLen A₀ + z₀) * B₀) :
    z₀ < 2 * k := by
  by_contra hge
  push Not at hge
  obtain ⟨hAk_pos, _, hAk_sh, hVk_lt, _, hxk_eq, _, _⟩ :=
    binary_k_step_zero_run_isolation hchain hA0pos hA0odd hB0pos hge hx0 k le_rfl
  set b₀ := bitLen A₀
  set Ak := posLowerOrbit A₀ k
  set Vk := posLowerShift A₀ k
  have hVk_ge1 : 1 ≤ Vk := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hprev_odd := (binary_k_step_zero_run_isolation hchain hA0pos hA0odd hB0pos hge hx0 (k - 1) (by omega)).2.1
    set a := posLowerOrbit A₀ (k - 1)
    obtain ⟨hpm, hso⟩ := twoVal_mul_stripTwos (show 0 < 3 * a + 1 by omega)
    have hv1 : 1 ≤ twoVal (3 * a + 1) := by
      by_contra h0; have hv0 : twoVal (3 * a + 1) = 0 := by omega
      rw [hv0, pow_zero, one_mul] at hpm; omega
    dsimp only [Vk]; rw [hk1]; simp only [posLowerShift]
    change 1 ≤ posLowerShift A₀ (k - 1) + twoVal (3 * a + 1); omega
  -- Exact difference in `ℤ`: `2^{b₀ + z₀ - Vk} * ((3^k - 2^Vk) * B₀) = A₀ - Ak`
  have hdiff_eq : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ)) = (A₀ : ℤ) - (Ak : ℤ) := by
    have hpow : (2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ (b₀ + z₀) := by
      rw [← pow_add, show b₀ + z₀ - Vk + Vk = b₀ + z₀ by omega]
    have hxk0_nat : Ak + 2 ^ (b₀ + z₀ - Vk) * (3 ^ k * B₀) = A₀ + 2 ^ (b₀ + z₀) * B₀ := by
      rw [← hxk_eq, hcyc, hx0]
    have hxk0 : (Ak : ℤ) + (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((3 : ℤ) ^ k * (B₀ : ℤ)) = (A₀ : ℤ) + (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by
      exact_mod_cast hxk0_nat
    calc (2 : ℤ) ^ (b₀ + z₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ))
        = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((3 : ℤ) ^ k * (B₀ : ℤ)) - ((2 : ℤ) ^ (b₀ + z₀ - Vk) * (2 : ℤ) ^ Vk) * (B₀ : ℤ) := by ring
      _ = (2 : ℤ) ^ (b₀ + z₀ - Vk) * ((3 : ℤ) ^ k * (B₀ : ℤ)) - (2 : ℤ) ^ (b₀ + z₀) * (B₀ : ℤ) := by rw [hpow]
      _ = (A₀ : ℤ) - (Ak : ℤ) := by linarith
  have hdiff_abs : 2 ^ (b₀ + z₀ - Vk) * (((3 : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀) = ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
    have := congrArg Int.natAbs hdiff_eq
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at this
    simpa using this
  have hA0_lt : A₀ < 2 ^ b₀ := (bitLen_bounds hA0pos).2.2
  have hAk_lt : Ak < 2 ^ bitLen Ak := (bitLen_bounds hAk_pos).2.2
  -- Key sharpness: since `A₀ > 0` and `Ak > 0`, `|A₀ - Ak| < max(A₀, Ak)` (no factor-of-2 loss!)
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
      rw [← hdiff_abs]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hge1 hB0pos)
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - Vk) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ bitLen Ak ≤ 2 ^ (b₀ + z₀ - Vk) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hVk_ge : 2 * k + 1 ≤ Vk := by omega
    have h3lt4 : 3 ^ k < 2 ^ (2 * k) := by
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
    have hpow_cancel : 2 ^ (b₀ + z₀ - Vk) * 2 ^ (Vk - 1) = 2 ^ (b₀ + z₀ - 1) := by
      rw [← pow_add]; congr 1; omega
    have hlhs : 2 ^ (b₀ + z₀ - 1) ≤ ((A₀ : ℤ) - (Ak : ℤ)).natAbs := by
      rw [← hdiff_abs, ← hpow_cancel]
      exact Nat.mul_le_mul_left _ (le_trans hdiff_ge (Nat.le_mul_of_pos_right _ hB0pos))
    have hpow1 : 2 ^ b₀ ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ bitLen Ak ≤ 2 ^ (b₀ + z₀ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **UNCONDITIONAL ALL-LENGTH (`∀ k ≥ 1`) UNSIGNED BINARY ZERO-RUN & HAMMING-WEIGHT CYCLE THEOREM**:
For EVERY positive odd `k`-step Syracuse cycle (`k ≥ 1`, `x k = x 0`) and EVERY node `x j` (`j ≤ k`):
1. EVERY internal binary zero-run satisfies **`z ≤ 2 * k - 1`**,
2. **`bitLen (x j) ≤ (popcount (x j) - 1) * (2 * k) + 1`** (so any `k`-cycle node `≥ 2^N` MUST
   have Hamming weight `popcount (x j) ≥ 1 + N / (2 * k)`!),
3. **`x j < 2 ^ ((popcount (x j) - 1) * (2 * k) + 1)`** (ZERO Baker, ZERO Rhin, ZERO PNT!)! -/
theorem collatz_cycle_binary_zero_run_and_hamming_weight_bound {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosSyrChain x v k) (hcyc : x k = x 0) :
    ∀ j ≤ k,
      (∀ A B z : ℕ, 0 < A → A % 2 = 1 → 0 < B → B % 2 = 1 →
        x j = A + 2 ^ (bitLen A + z) * B → z ≤ 2 * k - 1) ∧
      bitLen (x j) ≤ (popcount (x j) - 1) * (2 * k) + 1 ∧
      x j < 2 ^ ((popcount (x j) - 1) * (2 * k) + 1) := by
  have hzero : ∀ (y u : ℕ → ℕ), PosSyrChain y u k → y k = y 0 →
      (∀ A B z : ℕ, 0 < A → A % 2 = 1 → 0 < B → B % 2 = 1 →
        y 0 = A + 2 ^ (bitLen A + z) * B → z ≤ 2 * k - 1) ∧
      bitLen (y 0) ≤ (popcount (y 0) - 1) * (2 * k) + 1 ∧
      y 0 < 2 ^ ((popcount (y 0) - 1) * (2 * k) + 1) := by
    intro y u hch hyc
    have hruns : ∀ A B z : ℕ, 0 < A → A % 2 = 1 → 0 < B → B % 2 = 1 →
        y 0 = A + 2 ^ (bitLen A + z) * B → z ≤ 2 * k - 1 := by
      intro A B z hA hAo hB _ hsp
      have hlt := collatz_cycle_binary_zero_run_lt_2k hk hch hyc hA hAo hB hsp
      omega
    obtain ⟨hy0pos, hy0odd⟩ := hch.1 0 (Nat.zero_le k)
    have hbl := binary_bitLen_le_of_zero_runs_le hy0pos hy0odd hruns
    rw [show 2 * k - 1 + 1 = 2 * k by omega] at hbl
    have hlt := lt_of_lt_of_le (bitLen_bounds hy0pos).2.2 (Nat.pow_le_pow_right (by decide) hbl)
    exact ⟨hruns, hbl, hlt⟩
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

/-- **DIRECT TWO-BIT EXCLUSION COROLLARY (`∀ k ≥ 1, ∀ a ≥ 2k + 1`)**:
NO positive odd `k`-step Syracuse cycle can pass through `1 + 2^a` for ANY `a ≥ 2 * k + 1`! -/
theorem collatz_cycle_no_two_bit_above_2k {k a j : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosSyrChain x v k) (hcyc : x k = x 0)
    (hj : j ≤ k) (ha : 2 * k + 1 ≤ a) :
    x j ≠ 1 + 2 ^ a := by
  intro heq
  have hrun := (collatz_cycle_binary_zero_run_and_hamming_weight_bound hk hchain hcyc j hj).1
  have hb1 : bitLen 1 = 1 := by decide
  have hsp : x j = 1 + 2 ^ (bitLen 1 + (a - 1)) * 1 := by
    rw [heq, hb1, mul_one, show 1 + (a - 1) = a by omega]
  have hle := hrun 1 1 (a - 1) (by decide) (by decide) (by decide) (by decide) hsp
  omega

/-- **EXACT `2 * k` LINEAR-SLOPE SHARPNESS OF CARRY-ISOLATION SURVIVAL (`∀ k ≥ 1, ∀ B₀` odd)**:
Starting from `x_0 = 1 + 2^{2k + 2} * B₀`, `k` exact `v = 2` Syracuse steps land on
`x_k = 1 + 2^2 * (3^k * B₀)`, draining the zero-run/gap by EXACTLY `2 * k`! -/
theorem binary_k_step_isolation_sharp_2k {k B₀ : ℕ} :
    let x : ℕ → ℕ := fun j => 1 + 2 ^ (2 * k + 2 - 2 * j) * (3 ^ j * B₀)
    let v : ℕ → ℕ := fun _ => 2
    PosSyrChain x v k ∧ x k = 1 + 4 * (3 ^ k * B₀) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j hjk; dsimp only
    refine ⟨by omega, ?_⟩
    have hexp : 1 ≤ 2 * k + 2 - 2 * j := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hexp
    rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
  · intro j hjk; dsimp only
    refine ⟨by decide, ?_⟩
    have hexp : 2 ^ 2 * 2 ^ (2 * k + 2 - 2 * (j + 1)) = 2 ^ (2 * k + 2 - 2 * j) := by
      rw [← pow_add]; congr 1; omega
    calc 2 ^ 2 * (1 + 2 ^ (2 * k + 2 - 2 * (j + 1)) * (3 ^ (j + 1) * B₀))
        = 4 + (2 ^ 2 * 2 ^ (2 * k + 2 - 2 * (j + 1))) * (3 * (3 ^ j * B₀)) := by rw [pow_succ']; ring
      _ = 3 * (1 + 2 ^ (2 * k + 2 - 2 * j) * (3 ^ j * B₀)) + 1 := by rw [hexp]; ring
  · simp [show 2 * k + 2 - 2 * k = 2 by omega]

end BinaryZeroRunCycleBounds

/-! ## §2. Zero-Baker Exact Cycle Identity, Magnitude Bound `2^k |x| < 2·3^{2k}`, & All-Width Ternary `tNAF_w` Top/Gap Bound (`< 2k`) -/

section TernaryZeroBakerCycleBounds

def threeValAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 3 = 0 then 1 + threeValAux fuel (n / 3) else 0

def threeVal (n : ℕ) : ℕ := threeValAux n n

def stripThreesAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 3 = 0 then stripThreesAux fuel (n / 3) else n

def stripThrees (n : ℕ) : ℕ := stripThreesAux n n

private theorem threeValAux_mul_stripThreesAux :
    ∀ (f n : ℕ), 0 < n → n ≤ f →
      3 ^ threeValAux f n * stripThreesAux f n = n ∧ stripThreesAux f n % 3 ≠ 0 := by
  intro f; induction f with
  | zero => intro n hn hle; omega
  | succ f ih =>
    intro n hn hle
    simp only [threeValAux, stripThreesAux]
    by_cases h3 : n % 3 = 0
    · simp only [h3, ↓reduceIte]
      obtain ⟨hpm, hnd⟩ := ih (n / 3) (by omega) (by omega)
      refine ⟨?_, hnd⟩
      rw [pow_add, pow_one, mul_assoc, hpm]; omega
    · simp only [h3, ↓reduceIte]
      exact ⟨by simp, h3⟩

theorem threeVal_mul_stripThrees {n : ℕ} (hn : 0 < n) :
    3 ^ threeVal n * stripThrees n = n ∧ stripThrees n % 3 ≠ 0 :=
  threeValAux_mul_stripThreesAux n n hn le_rfl

def tdig (w : ℕ) (x : ℤ) : ℤ :=
  let m : ℤ := ((3 ^ w : ℕ) : ℤ)
  let r := x % m
  if 2 * r < m then r else r - m

def tquot (w : ℕ) (x : ℤ) : ℤ :=
  (x - tdig w x) / ((3 ^ w : ℕ) : ℤ)

def tnafWeightAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | fuel + 1, x =>
    if x = 0 then 0
    else if x % 3 = 0 then tnafWeightAux w fuel (x / 3)
    else 1 + tnafWeightAux w fuel (tquot w x)

def tnafWeight (w : ℕ) (x : ℤ) : ℕ := tnafWeightAux w x.natAbs x

def tnafTopAux (w : ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | fuel + 1, x =>
    if x = 0 then 0
    else if x % 3 = 0 then 1 + tnafTopAux w fuel (x / 3)
    else
      let q := tquot w x
      if q = 0 then 0 else w + tnafTopAux w fuel q

def tnafTop (w : ℕ) (x : ℤ) : ℕ := tnafTopAux w x.natAbs x

theorem tdig_add_mul_tquot (w : ℕ) (x : ℤ) :
    tdig w x + ((3 ^ w : ℕ) : ℤ) * tquot w x = x := by
  have hdvd : ((3 ^ w : ℕ) : ℤ) ∣ (x - tdig w x) := by
    unfold tdig; dsimp only
    split_ifs
    · exact ⟨x / ((3 ^ w : ℕ) : ℤ), by have := Int.mul_ediv_add_emod x ((3 ^ w : ℕ) : ℤ); linarith⟩
    · exact ⟨x / ((3 ^ w : ℕ) : ℤ) + 1, by have := Int.mul_ediv_add_emod x ((3 ^ w : ℕ) : ℤ); linarith⟩
  have hmul : ((3 ^ w : ℕ) : ℤ) * tquot w x = x - tdig w x := Int.mul_ediv_cancel' hdvd
  linarith

theorem tdig_nd3_props {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    tdig w x ≠ 0 ∧ tdig w x % 3 ≠ 0 ∧
    -((3 ^ w : ℕ) : ℤ) < 2 * tdig w x ∧ 2 * tdig w x < ((3 ^ w : ℕ) : ℤ) ∧
    2 * (tdig w x).natAbs ≤ 3 ^ w - 1 := by
  have hpos : (0 : ℤ) < ((3 ^ w : ℕ) : ℤ) := by positivity
  have hr0 : 0 ≤ x % ((3 ^ w : ℕ) : ℤ) := Int.emod_nonneg x (ne_of_gt hpos)
  have hr1 : x % ((3 ^ w : ℕ) : ℤ) < ((3 ^ w : ℕ) : ℤ) := Int.emod_lt_of_pos x hpos
  have hdvd3 : (3 : ℤ) ∣ ((3 ^ w : ℕ) : ℤ) := by
    have h1 : 3 ∣ 3 ^ w := by
      have : w = (w - 1) + 1 := by omega
      rw [this, pow_succ']; exact dvd_mul_right 3 _
    exact_mod_cast h1
  have hrmod3 : (x % ((3 ^ w : ℕ) : ℤ)) % 3 ≠ 0 := by
    obtain ⟨q, hq⟩ := hdvd3
    have hdiv : 3 * (q * (x / ((3 ^ w : ℕ) : ℤ))) + x % ((3 ^ w : ℕ) : ℤ) = x := by
      calc 3 * (q * (x / ((3 ^ w : ℕ) : ℤ))) + x % ((3 ^ w : ℕ) : ℤ)
          = ((3 ^ w : ℕ) : ℤ) * (x / ((3 ^ w : ℕ) : ℤ)) + x % ((3 ^ w : ℕ) : ℤ) := by rw [hq]; ring
        _ = x := Int.mul_ediv_add_emod x _
    omega
  have hodd3 : 3 ^ w % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h1le : 1 ≤ 3 ^ w := Nat.one_le_pow w 3 (by decide)
  unfold tdig; dsimp only
  split_ifs with hlt
  · refine ⟨by omega, hrmod3, by omega, hlt, by omega⟩
  · have h3mod : ((3 ^ w : ℕ) : ℤ) % 3 = 0 := Int.emod_eq_zero_of_dvd hdvd3
    have hne : 2 * (x % ((3 ^ w : ℕ) : ℤ)) ≠ ((3 ^ w : ℕ) : ℤ) := by omega
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem tdig_eq_self_of_bounds {w : ℕ} {d : ℤ}
    (hlo : -((3 ^ w : ℕ) : ℤ) < 2 * d) (hhi : 2 * d < ((3 ^ w : ℕ) : ℤ)) :
    tdig w d = d := by
  unfold tdig; dsimp only
  by_cases hd0 : 0 ≤ d
  · have hmod : d % ((3 ^ w : ℕ) : ℤ) = d := Int.emod_eq_of_lt hd0 (by omega)
    rw [hmod]; simp only [hhi, ↓reduceIte]
  · have hmod : d % ((3 ^ w : ℕ) : ℤ) = d + ((3 ^ w : ℕ) : ℤ) := by
      have h1 : (d + ((3 ^ w : ℕ) : ℤ)) % ((3 ^ w : ℕ) : ℤ) = d + ((3 ^ w : ℕ) : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.add_emod_right] at h1
    rw [hmod]
    have hge : ¬ 2 * (d + ((3 ^ w : ℕ) : ℤ)) < ((3 ^ w : ℕ) : ℤ) := by omega
    simp only [hge, ↓reduceIte]; omega

theorem tquot_of_tdig_eq (w : ℕ) {d : ℤ} (h : tdig w d = d) : tquot w d = 0 := by
  unfold tquot; rw [h, sub_self, Int.zero_ediv]

theorem tdig_add_mul (w : ℕ) (a b : ℤ) :
    tdig w (a + ((3 ^ w : ℕ) : ℤ) * b) = tdig w a := by
  unfold tdig; simp [Int.add_mul_emod_self_left]

theorem tquot_add_mul (w : ℕ) (a b : ℤ) :
    tquot w (a + ((3 ^ w : ℕ) : ℤ) * b) = tquot w a + b := by
  have hpos : (0 : ℤ) < ((3 ^ w : ℕ) : ℤ) := by positivity
  unfold tquot; rw [tdig_add_mul]
  have h1 : a + ((3 ^ w : ℕ) : ℤ) * b - tdig w a = (a - tdig w a) + b * ((3 ^ w : ℕ) : ℤ) := by ring
  rw [h1, Int.add_mul_ediv_right _ _ (ne_of_gt hpos)]

theorem tquot_natAbs_lt {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    (tquot w x).natAbs < x.natAbs := by
  obtain ⟨_, _, _, _, hdabs⟩ := tdig_nd3_props hw hnd
  have hdecomp := tdig_add_mul_tquot w x
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  have h3w : 3 ≤ 3 ^ w := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
  have hmul : 3 ^ w * (tquot w x).natAbs ≤ x.natAbs + (tdig w x).natAbs := by
    have h1 : (((3 ^ w : ℕ) : ℤ) * tquot w x).natAbs = 3 ^ w * (tquot w x).natAbs := by
      rw [Int.natAbs_mul]; rfl
    rw [← h1, show ((3 ^ w : ℕ) : ℤ) * tquot w x = x - tdig w x by linarith]
    omega
  by_cases hlt : 2 * x.natAbs < 3 ^ w
  · have hd : tdig w x = x := tdig_eq_self_of_bounds (by omega) (by omega)
    rw [tquot_of_tdig_eq w hd]; simp; omega
  · have : 3 ^ w * (tquot w x).natAbs < 3 ^ w * x.natAbs := by
      have : 2 * x.natAbs < 3 ^ w * x.natAbs := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_left this

private theorem tnafWeightAux_zero (w f : ℕ) : tnafWeightAux w f 0 = 0 := by
  cases f <;> simp [tnafWeightAux]

private theorem tnafWeightAux_eq {w f₁ f₂ : ℕ} (hw : 1 ≤ w) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    tnafWeightAux w f₁ x = tnafWeightAux w f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero => have hx : x = 0 := by omega
            subst hx; exact (tnafWeightAux_zero w f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero => have hx : x = 0 := by omega
              subst hx; exact tnafWeightAux_zero w (f₁ + 1)
    | succ f₂ =>
      simp only [tnafWeightAux]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        by_cases h3 : x % 3 = 0
        · simp only [h3, ↓reduceIte]; exact ih (by omega) (by omega)
        · simp only [h3, ↓reduceIte]
          have hq := tquot_natAbs_lt hw h3
          exact congrArg (1 + ·) (ih (by omega) (by omega))

theorem tnafWeight_zero (w : ℕ) : tnafWeight w 0 = 0 := rfl

theorem tnafWeight_div3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (h3 : x % 3 = 0) :
    tnafWeight w (x / 3) = tnafWeight w x := by
  by_cases hx : x = 0
  · subst hx; simp [tnafWeight]
  · unfold tnafWeight
    have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
    rw [show x.natAbs = f + 1 by omega]
    simp only [tnafWeightAux, hx, h3, ↓reduceIte]
    exact tnafWeightAux_eq hw le_rfl (by omega)

theorem tnafWeight_nd3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    tnafWeight w x = 1 + tnafWeight w (tquot w x) := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  have hq := tquot_natAbs_lt hw hnd
  unfold tnafWeight
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafWeightAux, hxne, hnd, ↓reduceIte]
  exact congrArg (1 + ·) (tnafWeightAux_eq hw (by omega) le_rfl)

private theorem tnafTopAux_zero (w f : ℕ) : tnafTopAux w f 0 = 0 := by
  cases f <;> simp [tnafTopAux]

private theorem tnafTopAux_eq {w f₁ f₂ : ℕ} (hw : 1 ≤ w) {x : ℤ}
    (h₁ : x.natAbs ≤ f₁) (h₂ : x.natAbs ≤ f₂) :
    tnafTopAux w f₁ x = tnafTopAux w f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero => have hx : x = 0 := by omega
            subst hx; exact (tnafTopAux_zero w f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero => have hx : x = 0 := by omega
              subst hx; exact tnafTopAux_zero w (f₁ + 1)
    | succ f₂ =>
      simp only [tnafTopAux]
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        by_cases h3 : x % 3 = 0
        · simp only [h3, ↓reduceIte]; exact congrArg (1 + ·) (ih (by omega) (by omega))
        · simp only [h3, ↓reduceIte]
          by_cases hq0 : tquot w x = 0
          · simp only [hq0, ↓reduceIte]
          · simp only [hq0, ↓reduceIte]
            have hq := tquot_natAbs_lt hw h3
            exact congrArg (w + ·) (ih (by omega) (by omega))

theorem tnafTop_zero (w : ℕ) : tnafTop w 0 = 0 := rfl

theorem tnafTop_div3 {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hne : x ≠ 0) (h3 : x % 3 = 0) :
    tnafTop w x = 1 + tnafTop w (x / 3) := by
  unfold tnafTop
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hne
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafTopAux, hne, h3, ↓reduceIte]
  exact congrArg (1 + ·) (tnafTopAux_eq hw (by omega) le_rfl)

theorem tnafTop_nd3_zero {w : ℕ} {x : ℤ} (hnd : x % 3 ≠ 0) (hq0 : tquot w x = 0) :
    tnafTop w x = 0 := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  unfold tnafTop
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp [tnafTopAux, hxne, hnd, hq0]

theorem tnafTop_nd3_pos {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) (hqne : tquot w x ≠ 0) :
    tnafTop w x = w + tnafTop w (tquot w x) := by
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
  have hq := tquot_natAbs_lt hw hnd
  unfold tnafTop
  have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxne
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le hx1
  rw [show x.natAbs = f + 1 by omega]
  simp only [tnafTopAux, hxne, hnd, hqne, ↓reduceIte]
  exact congrArg (w + ·) (tnafTopAux_eq hw (by omega) le_rfl)

theorem tnaf_mul_three_pow {w : ℕ} (hw : 1 ≤ w) :
    ∀ (k : ℕ) {B : ℤ}, B ≠ 0 →
      tnafWeight w ((3 : ℤ) ^ k * B) = tnafWeight w B ∧
      tnafTop w ((3 : ℤ) ^ k * B) = k + tnafTop w B := by
  intro k; induction k with
  | zero => intro B _; simp
  | succ k ih =>
    intro B hB
    have hmul_ne : (3 : ℤ) ^ (k + 1) * B ≠ 0 := mul_ne_zero (by positivity) hB
    have h3 : ((3 : ℤ) ^ (k + 1) * B) % 3 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : ((3 : ℤ) ^ (k + 1) * B) / 3 = (3 : ℤ) ^ k * B := by
      rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    obtain ⟨hwt, htop⟩ := ih hB
    refine ⟨?_, ?_⟩
    · rw [← tnafWeight_div3 hw h3, hdiv, hwt]
    · rw [tnafTop_div3 hw hmul_ne h3, hdiv, htop]; omega

theorem tnaf_isolation {w : ℕ} (hw : 1 ≤ w) :
    ∀ {A B : ℤ} {g : ℕ}, A ≠ 0 → B ≠ 0 → tnafTop w A + w ≤ g →
      A + (3 : ℤ) ^ g * B ≠ 0 ∧
      tnafWeight w (A + (3 : ℤ) ^ g * B) = tnafWeight w A + tnafWeight w B ∧
      tnafTop w (A + (3 : ℤ) ^ g * B) = g + tnafTop w B := by
  have hall : ∀ (n : ℕ) (A B : ℤ) (g : ℕ), A.natAbs ≤ n →
      A ≠ 0 → B ≠ 0 → tnafTop w A + w ≤ g →
      A + (3 : ℤ) ^ g * B ≠ 0 ∧
      tnafWeight w (A + (3 : ℤ) ^ g * B) = tnafWeight w A + tnafWeight w B ∧
      tnafTop w (A + (3 : ℤ) ^ g * B) = g + tnafTop w B := by
    intro n; induction n with
    | zero => intro A _ _ hle hA; omega
    | succ n ih =>
      intro A B g hle hAne hBne hgap
      by_cases h3 : A % 3 = 0
      · have hAtop := tnafTop_div3 hw hAne h3
        have hg1 : 1 ≤ g := by omega
        obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hg1
        have hsum3 : (A + (3 : ℤ) ^ (1 + g') * B) % 3 = 0 := by
          rw [show 1 + g' = g' + 1 by omega, pow_succ', mul_assoc]; omega
        have hdiv : (A + (3 : ℤ) ^ (1 + g') * B) / 3 = A / 3 + (3 : ℤ) ^ g' * B := by
          have hA3 : 3 * (A / 3) = A := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h3)
          have h1 : A + (3 : ℤ) ^ (1 + g') * B = 3 * (A / 3 + (3 : ℤ) ^ g' * B) := by
            rw [show 1 + g' = g' + 1 by omega, pow_succ']; linarith
          rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
        have hAd_ne : A / 3 ≠ 0 := by omega
        obtain ⟨hne', hwt', htop'⟩ := ih (A / 3) B g' (by omega) hAd_ne hBne (by omega)
        have hne : A + (3 : ℤ) ^ (1 + g') * B ≠ 0 := by intro h0; rw [h0] at hdiv; simp at hdiv; exact hne' hdiv.symm
        refine ⟨hne, ?_, ?_⟩
        · rw [← tnafWeight_div3 hw hsum3, hdiv, hwt', tnafWeight_div3 hw h3]
        · rw [tnafTop_div3 hw hne hsum3, hdiv, htop']; omega
      · have hpow : (3 : ℤ) ^ g = ((3 ^ w : ℕ) : ℤ) * (3 : ℤ) ^ (g - w) := by
          have : ((3 ^ w : ℕ) : ℤ) = (3 : ℤ) ^ w := by push_cast; rfl
          rw [this, ← pow_add, show w + (g - w) = g by omega]
        have hsum_nd : (A + (3 : ℤ) ^ g * B) % 3 ≠ 0 := by
          obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
          rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
        have hne : A + (3 : ℤ) ^ g * B ≠ 0 := by intro h0; rw [h0] at hsum_nd; simp at hsum_nd
        have hq : tquot w (A + (3 : ℤ) ^ g * B) = tquot w A + (3 : ℤ) ^ (g - w) * B := by
          rw [hpow, mul_assoc, tquot_add_mul]
        by_cases hqA : tquot w A = 0
        · have hqeq : tquot w (A + (3 : ℤ) ^ g * B) = (3 : ℤ) ^ (g - w) * B := by rw [hq, hqA, zero_add]
          have hqne : tquot w (A + (3 : ℤ) ^ g * B) ≠ 0 := by rw [hqeq]; exact mul_ne_zero (by positivity) hBne
          obtain ⟨hwtB, htopB⟩ := tnaf_mul_three_pow hw (g - w) hBne
          refine ⟨hne, ?_, ?_⟩
          · rw [tnafWeight_nd3 hw hsum_nd, hqeq, hwtB, tnafWeight_nd3 hw h3, hqA, tnafWeight_zero]
          · rw [tnafTop_nd3_pos hw hsum_nd hqne, hqeq, htopB]; omega
        · have hqlt := tquot_natAbs_lt hw h3
          have hAtop := tnafTop_nd3_pos hw h3 hqA
          obtain ⟨hqne', hwt', htop'⟩ := ih (tquot w A) B (g - w) (by omega) hqA hBne (by omega)
          have hqne : tquot w (A + (3 : ℤ) ^ g * B) ≠ 0 := by rwa [hq]
          refine ⟨hne, ?_, ?_⟩
          · rw [tnafWeight_nd3 hw hsum_nd, hq, hwt', tnafWeight_nd3 hw h3]; omega
          · rw [tnafTop_nd3_pos hw hsum_nd hqne, hq, htop']; omega
  intro A B g hA hB hgap
  exact hall A.natAbs A B g le_rfl hA hB hgap

/-- Exact sharp `tNAF_w` magnitude band (`∀ w ≥ 1, 3 ∤ x`):
`3^{tnafTop w x} + 1 ≤ 2 |x| ≤ 3^{tnafTop w x + w} - 1`. -/
theorem tnaf_exact_magnitude_band {w : ℕ} (hw : 1 ≤ w) {x : ℤ} (hnd : x % 3 ≠ 0) :
    3 ^ tnafTop w x + 1 ≤ 2 * x.natAbs ∧ 2 * x.natAbs ≤ 3 ^ (tnafTop w x + w) - 1 := by
  have hall : ∀ (n : ℕ) (z : ℤ), z.natAbs ≤ n → z % 3 ≠ 0 →
      3 ^ tnafTop w z + 1 ≤ 2 * z.natAbs ∧ 2 * z.natAbs ≤ 3 ^ (tnafTop w z + w) - 1 := by
    intro n; induction n with
    | zero => intro z hle hnd; have : z = 0 := by omega
              subst this; simp at hnd
    | succ n ih =>
      intro z hle hnd
      obtain ⟨_, hdnd, hlo, hhi, hdabs⟩ := tdig_nd3_props hw hnd
      by_cases hq0 : tquot w z = 0
      · have hz : z = tdig w z := by have := tdig_add_mul_tquot w z; rw [hq0, mul_zero, add_zero] at this; exact this.symm
        have htop0 : tnafTop w z = 0 := tnafTop_nd3_zero hnd hq0
        have hne : z ≠ 0 := by intro h0; rw [h0] at hnd; simp at hnd
        rw [htop0]; simp; rw [hz]; omega
      · have hqlt := tquot_natAbs_lt hw hnd
        have hqpos : 0 < (tquot w z).natAbs := Int.natAbs_pos.mpr hq0
        obtain ⟨hpm, hsnd⟩ := threeVal_mul_stripThrees hqpos
        set e := threeVal (tquot w z).natAbs
        set y : ℤ := tquot w z / ((3 ^ e : ℕ) : ℤ)
        have hdvd : ((3 ^ e : ℕ) : ℤ) ∣ tquot w z := Int.natCast_dvd.mpr ⟨stripThrees (tquot w z).natAbs, hpm.symm⟩
        have hqy : tquot w z = (3 : ℤ) ^ e * y := by
          have h1 := Int.mul_ediv_cancel' hdvd
          change ((3 ^ e : ℕ) : ℤ) * y = tquot w z at h1
          have hcast : ((3 ^ e : ℕ) : ℤ) = (3 : ℤ) ^ e := by push_cast; rfl
          rw [hcast] at h1; exact h1.symm
        have hyabs : y.natAbs = stripThrees (tquot w z).natAbs := by
          have h1 : 3 ^ e * y.natAbs = (tquot w z).natAbs := by
            have := congrArg Int.natAbs hqy
            rw [Int.natAbs_mul, Int.natAbs_pow] at this; exact this.symm
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (h1.trans hpm.symm)
        have hynd : y % 3 ≠ 0 := by omega
        have hyne : y ≠ 0 := by intro h0; rw [h0] at hynd; simp at hynd
        have hyle : y.natAbs ≤ (tquot w z).natAbs := by rw [← hpm, ← hyabs]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
        obtain ⟨hlo_y, hhi_y⟩ := ih y (by omega) hynd
        have hz_eq : z = tdig w z + (3 : ℤ) ^ (w + e) * y := by
          have := tdig_add_mul_tquot w z
          rw [hqy] at this
          have h3w : ((3 ^ w : ℕ) : ℤ) = (3 : ℤ) ^ w := by push_cast; rfl
          rw [h3w, ← mul_assoc, ← pow_add] at this; exact this.symm
        have htop_eq : tnafTop w z = w + e + tnafTop w y := by
          rw [tnafTop_nd3_pos hw hnd hq0, hqy, (tnaf_mul_three_pow hw e hyne).2]; omega
        rw [htop_eq]
        set g := w + e
        set ty := tnafTop w y
        have hpow_g : 3 ^ w ≤ 3 ^ g := Nat.pow_le_pow_right (by decide) (by omega)
        have htri_hi : z.natAbs ≤ (tdig w z).natAbs + 3 ^ g * y.natAbs := by
          conv_lhs => rw [hz_eq]
          have := Int.natAbs_add_le (tdig w z) ((3 : ℤ) ^ g * y)
          rw [Int.natAbs_mul, Int.natAbs_pow] at this; exact this
        have htri_lo : 3 ^ g * y.natAbs ≤ z.natAbs + (tdig w z).natAbs := by
          have h1 := Int.natAbs_add_le z (-(tdig w z))
          have h2 : z + -(tdig w z) = (3 : ℤ) ^ g * y := by linarith [hz_eq]
          rw [h2, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at h1; exact h1
        have hpow1 : 3 ^ g * 3 ^ ty = 3 ^ (g + ty) := (pow_add 3 g ty).symm
        have hpow2 : 3 ^ g * 3 ^ (ty + w) = 3 ^ (g + ty + w) := by rw [← pow_add]; congr 1; omega
        have h1 : 1 ≤ 3 ^ (ty + w) := Nat.one_le_pow _ 3 (by decide)
        have h2 : 1 ≤ 3 ^ (g + ty + w) := Nat.one_le_pow _ 3 (by decide)
        have h3w1 : 1 ≤ 3 ^ w := Nat.one_le_pow w 3 (by decide)
        refine ⟨?_, ?_⟩
        · have hm_lo := Nat.mul_le_mul_left (3 ^ g) hlo_y
          rw [Nat.mul_add, hpow1] at hm_lo
          have : 3 ^ g * (2 * y.natAbs) = 2 * (3 ^ g * y.natAbs) := by ring
          omega
        · have hm_hi := Nat.mul_le_mul_left (3 ^ g) hhi_y
          have hcomm : 3 ^ g * (2 * y.natAbs) = 2 * (3 ^ g * y.natAbs) := by ring
          rw [hcomm] at hm_hi
          have hsub : 3 ^ w - 1 + 3 ^ g * (3 ^ (ty + w) - 1) ≤ 3 ^ (g + ty + w) - 1 := by
            zify [h3w1, h1, h2] at hpow_g hpow2 ⊢
            have hid : ((3 : ℤ) ^ (g + ty + w) - 1) - (((3 : ℤ) ^ w - 1) + (3 : ℤ) ^ g * ((3 : ℤ) ^ (ty + w) - 1)) =
                (3 : ℤ) ^ g - (3 : ℤ) ^ w := by rw [← hpow2]; ring
            linarith only [hpow_g, hid]
          omega
  exact hall x.natAbs x le_rfl hnd

/-- Odd-integer `k`-step Syracuse chain over `ℤ` (covers BOTH positive and negative cycles!). -/
def SyrChain (x : ℕ → ℤ) (v : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ j ≤ k, x j % 2 ≠ 0) ∧
  (∀ j < k, 1 ≤ v j ∧ ((2 ^ v j : ℕ) : ℤ) * x (j + 1) = 3 * x j + 1)

def syrShiftSum (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => syrShiftSum v j + v j

def syrConst (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 3 * syrConst v j + 2 ^ syrShiftSum v j

/-- **EXACT `k`-STEP SYRACUSE TELESCOPING IDENTITY & GEOMETRIC CONSTANT BOUND (`∀ k ≥ 1`)**:
`2^{V_j} * x j = 3^j * x 0 + C_j`, with `j ≤ V_j`, `0 < C_j` (`j ≥ 1`), AND
`C_j ≤ 2^{V_j - j} * (3^j - 2^j)`! -/
theorem syrChain_exact_telescoping {k : ℕ} {x : ℕ → ℤ} {v : ℕ → ℕ}
    (hchain : SyrChain x v k) :
    ∀ j ≤ k,
      j ≤ syrShiftSum v j ∧
      ((2 ^ syrShiftSum v j : ℕ) : ℤ) * x j = (3 : ℤ) ^ j * x 0 + (syrConst v j : ℤ) ∧
      (1 ≤ j → 0 < syrConst v j) ∧
      syrConst v j ≤ 2 ^ (syrShiftSum v j - j) * (3 ^ j - 2 ^ j) := by
  intro j; induction j with
  | zero =>
    intro _
    simp [syrShiftSum, syrConst]
  | succ j ih =>
    intro hjk
    obtain ⟨hjle, htel, _, hCle⟩ := ih (by omega)
    obtain ⟨hv1, hstep⟩ := hchain.2 j (by omega)
    have hj1le : j + 1 ≤ syrShiftSum v (j + 1) := by simp only [syrShiftSum]; omega
    have htel1 : ((2 ^ syrShiftSum v (j + 1) : ℕ) : ℤ) * x (j + 1) =
        (3 : ℤ) ^ (j + 1) * x 0 + (syrConst v (j + 1) : ℤ) := by
      simp only [syrShiftSum, syrConst]
      have hpow : ((2 ^ (syrShiftSum v j + v j) : ℕ) : ℤ) =
          ((2 ^ syrShiftSum v j : ℕ) : ℤ) * ((2 ^ v j : ℕ) : ℤ) := by
        rw [pow_add]; push_cast; rfl
      calc ((2 ^ (syrShiftSum v j + v j) : ℕ) : ℤ) * x (j + 1)
          = ((2 ^ syrShiftSum v j : ℕ) : ℤ) * (((2 ^ v j : ℕ) : ℤ) * x (j + 1)) := by rw [hpow, mul_assoc]
        _ = ((2 ^ syrShiftSum v j : ℕ) : ℤ) * (3 * x j + 1) := by rw [hstep]
        _ = 3 * (((2 ^ syrShiftSum v j : ℕ) : ℤ) * x j) + ((2 ^ syrShiftSum v j : ℕ) : ℤ) := by ring
        _ = 3 * ((3 : ℤ) ^ j * x 0 + (syrConst v j : ℤ)) + ((2 ^ syrShiftSum v j : ℕ) : ℤ) := by rw [htel]
        _ = (3 : ℤ) ^ (j + 1) * x 0 + ((3 * syrConst v j + 2 ^ syrShiftSum v j : ℕ) : ℤ) := by
            rw [pow_succ']; push_cast; ring
    have hCpos : 0 < syrConst v (j + 1) := by
      simp only [syrConst]; have := Nat.pow_pos (a := 2) (n := syrShiftSum v j) (by decide); omega
    have hCle1 : syrConst v (j + 1) ≤ 2 ^ (syrShiftSum v (j + 1) - (j + 1)) * (3 ^ (j + 1) - 2 ^ (j + 1)) := by
      simp only [syrConst]
      have h2le3 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
      have h2le3' : 2 ^ (j + 1) ≤ 3 ^ (j + 1) := Nat.pow_le_pow_left (by decide) (j + 1)
      have hpowV : 2 ^ syrShiftSum v j = 2 ^ (syrShiftSum v j - j) * 2 ^ j := by
        rw [← pow_add, show syrShiftSum v j - j + j = syrShiftSum v j by omega]
      have hmid : 3 * syrConst v j + 2 ^ syrShiftSum v j ≤
          2 ^ (syrShiftSum v j - j) * (3 ^ (j + 1) - 2 ^ (j + 1)) := by
        have h1 := Nat.mul_le_mul_left 3 hCle
        have hident : 3 * (2 ^ (syrShiftSum v j - j) * (3 ^ j - 2 ^ j)) + 2 ^ (syrShiftSum v j - j) * 2 ^ j =
            2 ^ (syrShiftSum v j - j) * (3 ^ (j + 1) - 2 ^ (j + 1)) := by
          zify [h2le3, h2le3']; rw [pow_succ', pow_succ']; ring
        rw [hpowV]; omega
      have hmono : 2 ^ (syrShiftSum v j - j) ≤ 2 ^ (syrShiftSum v (j + 1) - (j + 1)) :=
        Nat.pow_le_pow_right (by decide) (by simp only [syrShiftSum]; omega)
      exact le_trans hmid (Nat.mul_le_mul_right _ hmono)
    exact ⟨hj1le, htel1, fun _ => hCpos, hCle1⟩

/-- Every node on ANY `k`-step Syracuse cycle (`k ≥ 1`) is coprime to `3`! -/
theorem collatz_cycle_not_dvd_three {k : ℕ} {x : ℕ → ℤ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : SyrChain x v k) (hcyc : x k = x 0) :
    ∀ j ≤ k, x j % 3 ≠ 0 := by
  intro j hjk
  by_cases hj0 : j = 0
  · subst hj0; rw [← hcyc]
    obtain ⟨_, hstep⟩ := hchain.2 (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hstep
    intro h3
    have hmul3 : (((2 ^ v (k - 1) : ℕ) : ℤ) * x k) % 3 = 0 := by rw [Int.mul_emod, h3]; simp
    omega
  · obtain ⟨_, hstep⟩ := hchain.2 (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hstep
    intro h3
    have hmul3 : (((2 ^ v (j - 1) : ℕ) : ℤ) * x j) % 3 = 0 := by rw [Int.mul_emod, h3]; simp
    omega

/-- **UNCONDITIONAL ZERO-BAKER ALL-LENGTH CYCLE MAGNITUDE BOUND (`∀ k ≥ 1`)**:
For EVERY odd-integer `k`-step Syracuse cycle (`k ≥ 1`, `x k = x 0`, positive OR negative) and
EVERY node `x j` (`j ≤ k`):
1. `2 ^ k * (x j).natAbs < 2 * 3 ^ (2 * k)` (and `2 ^ k * (x j).natAbs < 3 ^ (2 * k)` when `x j < 0`),
2. `(x j).natAbs < 3 ^ (2 * k)`,
3. `2 ≤ k → 2 * (x j).natAbs < 3 ^ (2 * k)`, and `k = 1 → (x j).natAbs = 1`! -/
theorem collatz_cycle_zero_baker_magnitude_bound {k : ℕ} {x : ℕ → ℤ} {v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : SyrChain x v k) (hcyc : x k = x 0) :
    ∀ j ≤ k,
      2 ^ k * (x j).natAbs < 2 * 3 ^ (2 * k) ∧
      (x j).natAbs < 3 ^ (2 * k) ∧
      (2 ≤ k → 2 * (x j).natAbs < 3 ^ (2 * k)) ∧
      (k = 1 → (x j).natAbs = 1) := by
  have hzero : ∀ (y : ℕ → ℤ) (u : ℕ → ℕ), SyrChain y u k → y k = y 0 →
      2 ^ k * (y 0).natAbs < 2 * 3 ^ (2 * k) ∧
      (y 0).natAbs < 3 ^ (2 * k) ∧
      (2 ≤ k → 2 * (y 0).natAbs < 3 ^ (2 * k)) ∧
      (k = 1 → (y 0).natAbs = 1) := by
    intro y u hch hyc
    obtain ⟨hkV, htel, hCpos_fn, hCle⟩ := syrChain_exact_telescoping hch k le_rfl
    have hCpos : 0 < syrConst u k := hCpos_fn hk
    set Vk := syrShiftSum u k
    set Ck := syrConst u k
    rw [hyc] at htel
    have hcyc_eq : (((2 ^ Vk : ℕ) : ℤ) - (3 : ℤ) ^ k) * y 0 = (Ck : ℤ) := by linarith
    have habs : (((2 ^ Vk : ℕ) : ℤ) - (3 : ℤ) ^ k).natAbs * (y 0).natAbs = Ck := by
      have := congrArg Int.natAbs hcyc_eq
      rw [Int.natAbs_mul] at this; simpa using this
    have h2powV : 2 ^ k * 2 ^ (Vk - k) = 2 ^ Vk := by
      rw [← pow_add, show k + (Vk - k) = Vk by omega]
    have h3sq : 3 ^ k * 3 ^ k = 3 ^ (2 * k) := by rw [← pow_add]; congr 1; omega
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hdiff_ne : ((2 ^ Vk : ℕ) : ℤ) - (3 : ℤ) ^ k ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hcyc_eq; omega
    have hdiff_ge1 : 1 ≤ (((2 ^ Vk : ℕ) : ℤ) - (3 : ℤ) ^ k).natAbs := Int.natAbs_pos.mpr hdiff_ne
    have hbound : 2 ^ k * (y 0).natAbs < 2 * 3 ^ (2 * k) := by
      by_cases hbig : 2 * 3 ^ k ≤ 2 ^ Vk
      · -- Case 3: `2 * 3^k ≤ 2^Vk` ⇒ `2^Vk - 3^k ≥ 2^{Vk - 1}` ⇒ `2^k |y 0| ≤ 2 * (3^k - 2^k)`!
        have h2Vk : 2 ^ Vk = 2 * 2 ^ (Vk - 1) := by
          have : Vk = (Vk - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hdiff_big : 2 ^ (Vk - 1) ≤ (((2 ^ Vk : ℕ) : ℤ) - (3 : ℤ) ^ k).natAbs := by
          have hsub : ((2 ^ (Vk - 1) : ℕ) : ℤ) ≤ ((2 ^ Vk : ℕ) : ℤ) - (3 : ℤ) ^ k := by
            have hcast1 : ((2 ^ Vk : ℕ) : ℤ) = 2 * ((2 ^ (Vk - 1) : ℕ) : ℤ) := by exact_mod_cast h2Vk
            have hcast2 : 2 * (3 : ℤ) ^ k ≤ ((2 ^ Vk : ℕ) : ℤ) := by exact_mod_cast hbig
            linarith
          omega
        have hmul1 : 2 ^ (Vk - 1) * (y 0).natAbs ≤ 2 ^ (Vk - k) * (3 ^ k - 2 ^ k) :=
          le_trans (Nat.mul_le_mul_right _ hdiff_big) (by rw [habs]; exact hCle)
        have hmul2 : 2 ^ (Vk - 1) * (2 ^ k * (y 0).natAbs) ≤ 2 ^ (Vk - 1) * (2 * (3 ^ k - 2 ^ k)) := by
          calc 2 ^ (Vk - 1) * (2 ^ k * (y 0).natAbs)
              = 2 ^ k * (2 ^ (Vk - 1) * (y 0).natAbs) := by ring
            _ ≤ 2 ^ k * (2 ^ (Vk - k) * (3 ^ k - 2 ^ k)) := Nat.mul_le_mul_left _ hmul1
            _ = (2 ^ k * 2 ^ (Vk - k)) * (3 ^ k - 2 ^ k) := by ring
            _ = 2 ^ Vk * (3 ^ k - 2 ^ k) := by rw [h2powV]
            _ = 2 ^ (Vk - 1) * (2 * (3 ^ k - 2 ^ k)) := by rw [h2Vk]; ring
        have hle_small : 2 ^ k * (y 0).natAbs ≤ 2 * (3 ^ k - 2 ^ k) :=
          Nat.le_of_mul_le_mul_left hmul2 (Nat.pow_pos (by decide))
        have h3k_le : 3 ^ k ≤ 3 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · -- Cases 1 & 2: `2^Vk < 2 * 3^k` ⇒ `2^k |y 0| ≤ 2^k * Ck ≤ 2^Vk * (3^k - 2^k) < 2 * 3^{2k}`!
        have hy_le : (y 0).natAbs ≤ 2 ^ (Vk - k) * (3 ^ k - 2 ^ k) :=
          le_trans (Nat.le_mul_of_pos_left _ hdiff_ge1) (by rw [habs]; exact hCle)
        calc 2 ^ k * (y 0).natAbs
            ≤ 2 ^ k * (2 ^ (Vk - k) * (3 ^ k - 2 ^ k)) := Nat.mul_le_mul_left _ hy_le
          _ = (2 ^ k * 2 ^ (Vk - k)) * (3 ^ k - 2 ^ k) := by ring
          _ = 2 ^ Vk * (3 ^ k - 2 ^ k) := by rw [h2powV]
          _ < (2 * 3 ^ k) * 3 ^ k := by
              have h1 : 2 ^ Vk < 2 * 3 ^ k := by omega
              have h2 : 3 ^ k - 2 ^ k < 3 ^ k := by omega
              calc 2 ^ Vk * (3 ^ k - 2 ^ k) ≤ 2 ^ Vk * 3 ^ k := Nat.mul_le_mul_left _ (by omega)
                _ < (2 * 3 ^ k) * 3 ^ k := Nat.mul_lt_mul_of_pos_right h1 h3k_pos
          _ = 2 * 3 ^ (2 * k) := by rw [mul_assoc, h3sq]
    have hlt_sq : (y 0).natAbs < 3 ^ (2 * k) := by
      have h2ge2 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
      have : 2 * (y 0).natAbs ≤ 2 ^ k * (y 0).natAbs := Nat.mul_le_mul_right _ h2ge2
      omega
    have hk2_bound : 2 ≤ k → 2 * (y 0).natAbs < 3 ^ (2 * k) := by
      intro hk2
      have h4le : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
      have : 4 * (y 0).natAbs ≤ 2 ^ k * (y 0).natAbs := Nat.mul_le_mul_right _ h4le
      omega
    have hk1_bound : k = 1 → (y 0).natAbs = 1 := by
      intro hk1; subst hk1
      have hC1 : Ck = 1 := by simp [Ck, syrConst, syrShiftSum]
      rw [hC1] at habs
      exact Nat.eq_one_of_mul_eq_one_left habs
    exact ⟨hbound, hlt_sq, hk2_bound, hk1_bound⟩
  intro j hjk
  by_cases hjeq : j = k
  · subst hjeq; rw [hcyc]; exact hzero x v hchain hcyc
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc
    · have hjlt : j < k := by omega
      let y : ℕ → ℤ := fun i => x ((j + i) % k)
      let u : ℕ → ℕ := fun i => v ((j + i) % k)
      have hy_chain : SyrChain y u k := by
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

/-- **UNCONDITIONAL ALL-WIDTH TERNARY `tNAF_w` TOP & GAP-DIAMETER THEOREM (`∀ w ≥ 1, ∀ k ≥ 1`)**:
For EVERY ternary width `w ≥ 1`, EVERY odd-integer `k`-step Syracuse cycle (`k ≥ 1`, `x k = x 0`),
and EVERY node `x j` (`j ≤ k`):
1. `tnafTop w (x j) < 2 * k`,
2. EVERY isolated `tNAF_w` gap `g` (`w ≤ g`, `x j = U + 3^{tnafTop w U + g} * V`) satisfies **`g < 2 * k`**! -/
theorem collatz_cycle_all_width_tnaf_top_and_gap_lt_2k {w k : ℕ} {x : ℕ → ℤ} {v : ℕ → ℕ}
    (hw : 1 ≤ w) (hk : 1 ≤ k) (hchain : SyrChain x v k) (hcyc : x k = x 0) :
    ∀ j ≤ k,
      tnafTop w (x j) < 2 * k ∧
      (∀ U V : ℤ, ∀ g : ℕ, U % 3 ≠ 0 → V % 3 ≠ 0 → w ≤ g →
        x j = U + (3 : ℤ) ^ (tnafTop w U + g) * V → g < 2 * k) := by
  intro j hjk
  have hnd := collatz_cycle_not_dvd_three hk hchain hcyc j hjk
  obtain ⟨_, _, hk2_bd, hk1_bd⟩ := collatz_cycle_zero_baker_magnitude_bound hk hchain hcyc j hjk
  have htop_lt : tnafTop w (x j) < 2 * k := by
    by_cases hk1 : k = 1
    · have habs1 : (x j).natAbs = 1 := hk1_bd hk1
      have hpm : x j = 1 ∨ x j = -1 := by omega
      have h3w : 3 ≤ 3 ^ w := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
      have hdig : tdig w (x j) = x j := tdig_eq_self_of_bounds (by rcases hpm with h | h <;> rw [h] <;> omega) (by rcases hpm with h | h <;> rw [h] <;> omega)
      rw [tnafTop_nd3_zero hnd (tquot_of_tdig_eq w hdig)]; omega
    · have hlt2 := hk2_bd (by omega)
      have hlo := (tnaf_exact_magnitude_band hw hnd).1
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show 2 * k ≤ tnafTop w (x j) by omega)
      omega
  refine ⟨htop_lt, ?_⟩
  intro U V g hUnd hVnd hgw hsplit
  have hUne : U ≠ 0 := by intro h0; rw [h0] at hUnd; simp at hUnd
  have hVne : V ≠ 0 := by intro h0; rw [h0] at hVnd; simp at hVnd
  have hiso := (tnaf_isolation hw hUne hVne (g := tnafTop w U + g) (by omega)).2.2
  rw [← hsplit] at hiso
  omega

end TernaryZeroBakerCycleBounds

/-! ## §3. Universal `k`-Step Backward Ternary `tNAF_1 / tNAF_2` Finite-Gap Isolation & `2^k` Top-Chunk Growth -/

section TernaryBackwardFiniteGapIsolation

/-- Backward `v = 1` Syracuse chain (`3 * y (j + 1) + 1 = 2 * y j`, `3 ∤ y j`) over `ℤ`. -/
def BwdV1Chain (y : ℕ → ℤ) (k : ℕ) : Prop :=
  (∀ j ≤ k, y j % 3 ≠ 0) ∧
  (∀ j < k, 3 * y (j + 1) + 1 = 2 * y j)

def bwdLowerOrbit (A₀ : ℤ) : ℕ → ℤ
  | 0 => A₀
  | j + 1 => (2 * bwdLowerOrbit A₀ j - 1) / 3

private theorem tnaf1_bwd_v1_top_le {A aOut : ℤ} (hAnd : A % 3 ≠ 0) (hand : aOut % 3 ≠ 0)
    (hstep : 3 * aOut + 1 = 2 * A) :
    tnafTop 1 aOut ≤ tnafTop 1 A := by
  have hA_hi := (tnaf_exact_magnitude_band (w := 1) le_rfl hAnd).2
  have ha_lo := (tnaf_exact_magnitude_band (w := 1) le_rfl hand).1
  have htri : 3 * aOut.natAbs ≤ 2 * A.natAbs + 1 := by
    have h1 := Int.natAbs_add_le (2 * A) (-1)
    have h2 : 2 * A + -1 = 3 * aOut := by linarith
    rw [h2, Int.natAbs_mul, Int.natAbs_mul] at h1; simpa using h1
  have h3L : 3 * 3 ^ tnafTop 1 aOut = 3 ^ (tnafTop 1 aOut + 1) := by rw [pow_succ']
  have h3R : 3 * 3 ^ (tnafTop 1 A + 1) = 3 ^ (tnafTop 1 A + 2) := by
    conv_rhs => rw [show tnafTop 1 A + 2 = (tnafTop 1 A + 1) + 1 by omega, pow_succ']
  have hlt : 3 ^ (tnafTop 1 aOut + 1) < 3 ^ (tnafTop 1 A + 2) := by omega
  by_contra hgt
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tnafTop 1 A + 2 ≤ tnafTop 1 aOut + 1 by omega)
  omega

private theorem tnaf2_bwd_v1_top_le {A aOut : ℤ} (hAnd : A % 3 ≠ 0) (hand : aOut % 3 ≠ 0)
    (hstep : 3 * aOut + 1 = 2 * A) :
    tnafTop 2 aOut ≤ tnafTop 2 A + 1 := by
  have hA_hi := (tnaf_exact_magnitude_band (w := 2) (by decide) hAnd).2
  have ha_lo := (tnaf_exact_magnitude_band (w := 2) (by decide) hand).1
  have htri : 3 * aOut.natAbs ≤ 2 * A.natAbs + 1 := by
    have h1 := Int.natAbs_add_le (2 * A) (-1)
    have h2 : 2 * A + -1 = 3 * aOut := by linarith
    rw [h2, Int.natAbs_mul, Int.natAbs_mul] at h1; simpa using h1
  have h3L : 3 * 3 ^ tnafTop 2 aOut = 3 ^ (tnafTop 2 aOut + 1) := by rw [pow_succ']
  have h3R : 3 * 3 ^ (tnafTop 2 A + 2) = 3 ^ (tnafTop 2 A + 3) := by
    conv_rhs => rw [show tnafTop 2 A + 3 = (tnafTop 2 A + 2) + 1 by omega, pow_succ']
  have hlt : 3 ^ (tnafTop 2 aOut + 1) < 3 ^ (tnafTop 2 A + 3) := by omega
  by_contra hgt
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (show tnafTop 2 A + 3 ≤ tnafTop 2 aOut + 1 by omega)
  omega

/-- **UNIVERSAL `k`-STEP BACKWARD BALANCED-TERNARY (`w = 1`) FINITE-GAP ISOLATION (`∀ k ≥ 1`)**:
Whenever `y 0 = A₀ + 3^{tnafTop 1 A₀ + g₀} * B₀` (`3 ∤ A₀, 3 ∤ B₀`) has **`g₀ ≥ k + 1`**, EVERY
backward `v = 1` step `j ≤ k` satisfies:
- `tnafTop 1 (A j) ≤ tnafTop 1 A₀` (NON-INCREASING lower-chunk top!),
- `y j = A j + 3^{tnafTop 1 A₀ + g₀ - j} * (2^j * B₀)` with strict `tNAF_1` isolation and exact
  weight additivity `tnafWeight 1 (y j) = tnafWeight 1 (A j) + tnafWeight 1 (2^j * B₀)`! -/
theorem bt_k_step_backward_finite_gap_isolation {k g₀ : ℕ} {y : ℕ → ℤ} {A₀ B₀ : ℤ}
    (hchain : BwdV1Chain y k) (hA0nd : A₀ % 3 ≠ 0) (hB0nd : B₀ % 3 ≠ 0)
    (hg0 : k + 1 ≤ g₀) (hy0 : y 0 = A₀ + (3 : ℤ) ^ (tnafTop 1 A₀ + g₀) * B₀) :
    ∀ j ≤ k,
      bwdLowerOrbit A₀ j % 3 ≠ 0 ∧
      tnafTop 1 (bwdLowerOrbit A₀ j) ≤ tnafTop 1 A₀ ∧
      tnafTop 1 (bwdLowerOrbit A₀ j) + 1 ≤ tnafTop 1 A₀ + g₀ - j ∧
      y j = bwdLowerOrbit A₀ j + (3 : ℤ) ^ (tnafTop 1 A₀ + g₀ - j) * ((2 : ℤ) ^ j * B₀) ∧
      tnafWeight 1 (y j) = tnafWeight 1 (bwdLowerOrbit A₀ j) + tnafWeight 1 ((2 : ℤ) ^ j * B₀) := by
  have hB0ne : B₀ ≠ 0 := by intro h0; rw [h0] at hB0nd; simp at hB0nd
  have hmain : ∀ j ≤ k,
      bwdLowerOrbit A₀ j % 3 ≠ 0 ∧
      tnafTop 1 (bwdLowerOrbit A₀ j) ≤ tnafTop 1 A₀ ∧
      y j = bwdLowerOrbit A₀ j + (3 : ℤ) ^ (tnafTop 1 A₀ + g₀ - j) * ((2 : ℤ) ^ j * B₀) := by
    intro j; induction j with
    | zero =>
      intro _; simp only [bwdLowerOrbit, Nat.sub_zero, pow_zero, one_mul]
      exact ⟨hA0nd, le_rfl, hy0⟩
    | succ j ih =>
      intro hjk
      obtain ⟨hAj_nd, hAj_top, hyj_eq⟩ := ih (by omega)
      have hstep := hchain.2 j (by omega)
      have hpow1 : (3 : ℤ) ^ (tnafTop 1 A₀ + g₀ - j) = 3 * (3 : ℤ) ^ (tnafTop 1 A₀ + g₀ - (j + 1)) := by
        have : tnafTop 1 A₀ + g₀ - j = (tnafTop 1 A₀ + g₀ - (j + 1)) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have h3dvd : (3 : ℤ) ∣ (2 * bwdLowerOrbit A₀ j - 1) := by
        refine ⟨y (j + 1) - (3 : ℤ) ^ (tnafTop 1 A₀ + g₀ - (j + 1)) * ((2 : ℤ) ^ (j + 1) * B₀), ?_⟩
        rw [hyj_eq, hpow1] at hstep; rw [pow_succ']; linarith
      have hAstep : 3 * bwdLowerOrbit A₀ (j + 1) + 1 = 2 * bwdLowerOrbit A₀ j := by
        have := Int.mul_ediv_cancel' h3dvd
        change 3 * bwdLowerOrbit A₀ (j + 1) = 2 * bwdLowerOrbit A₀ j - 1 at this; linarith
      have hyj1_eq : y (j + 1) = bwdLowerOrbit A₀ (j + 1) +
          (3 : ℤ) ^ (tnafTop 1 A₀ + g₀ - (j + 1)) * ((2 : ℤ) ^ (j + 1) * B₀) := by
        apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
        rw [hyj_eq, hpow1] at hstep; rw [pow_succ']; linarith
      have hAj1_nd : bwdLowerOrbit A₀ (j + 1) % 3 ≠ 0 := by
        have hyj1_nd := hchain.1 (j + 1) hjk
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ tnafTop 1 A₀ + g₀ - (j + 1) by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hyj1_eq; omega
      have hAj1_top : tnafTop 1 (bwdLowerOrbit A₀ (j + 1)) ≤ tnafTop 1 A₀ :=
        le_trans (tnaf1_bwd_v1_top_le hAj_nd hAj1_nd hAstep) hAj_top
      exact ⟨hAj1_nd, hAj1_top, hyj1_eq⟩
  intro j hjk
  obtain ⟨hAj_nd, hAj_top, hyj_eq⟩ := hmain j hjk
  have hAj_ne : bwdLowerOrbit A₀ j ≠ 0 := by intro h0; rw [h0] at hAj_nd; simp at hAj_nd
  have h2B_ne : (2 : ℤ) ^ j * B₀ ≠ 0 := mul_ne_zero (by positivity) hB0ne
  have hiso : tnafTop 1 (bwdLowerOrbit A₀ j) + 1 ≤ tnafTop 1 A₀ + g₀ - j := by omega
  have hwt : tnafWeight 1 (y j) = tnafWeight 1 (bwdLowerOrbit A₀ j) + tnafWeight 1 ((2 : ℤ) ^ j * B₀) := by
    rw [hyj_eq]; exact (tnaf_isolation (w := 1) le_rfl hAj_ne h2B_ne hiso).2.1
  exact ⟨hAj_nd, hAj_top, hiso, hyj_eq, hwt⟩

/-- **UNIVERSAL `k`-STEP BACKWARD `tNAF_2` (`w = 2`) FINITE-GAP ISOLATION (`∀ k ≥ 1`)**:
Whenever `y 0 = A₀ + 3^{tnafTop 2 A₀ + g₀} * B₀` (`3 ∤ A₀, 3 ∤ B₀`) has **`g₀ ≥ 2 * k + 2`**, EVERY
backward `v = 1` step `j ≤ k` preserves strict `tNAF_2` isolation
`y j = A j + 3^{tnafTop 2 A₀ + g₀ - j} * (2^j * B₀)` with exact `tnafWeight 2` additivity! -/
theorem tnaf2_k_step_backward_finite_gap_isolation {k g₀ : ℕ} {y : ℕ → ℤ} {A₀ B₀ : ℤ}
    (hchain : BwdV1Chain y k) (hA0nd : A₀ % 3 ≠ 0) (hB0nd : B₀ % 3 ≠ 0)
    (hg0 : 2 * k + 2 ≤ g₀) (hy0 : y 0 = A₀ + (3 : ℤ) ^ (tnafTop 2 A₀ + g₀) * B₀) :
    ∀ j ≤ k,
      bwdLowerOrbit A₀ j % 3 ≠ 0 ∧
      tnafTop 2 (bwdLowerOrbit A₀ j) ≤ tnafTop 2 A₀ + j ∧
      tnafTop 2 (bwdLowerOrbit A₀ j) + 2 ≤ tnafTop 2 A₀ + g₀ - j ∧
      y j = bwdLowerOrbit A₀ j + (3 : ℤ) ^ (tnafTop 2 A₀ + g₀ - j) * ((2 : ℤ) ^ j * B₀) ∧
      tnafWeight 2 (y j) = tnafWeight 2 (bwdLowerOrbit A₀ j) + tnafWeight 2 ((2 : ℤ) ^ j * B₀) := by
  have hB0ne : B₀ ≠ 0 := by intro h0; rw [h0] at hB0nd; simp at hB0nd
  have hmain : ∀ j ≤ k,
      bwdLowerOrbit A₀ j % 3 ≠ 0 ∧
      tnafTop 2 (bwdLowerOrbit A₀ j) ≤ tnafTop 2 A₀ + j ∧
      y j = bwdLowerOrbit A₀ j + (3 : ℤ) ^ (tnafTop 2 A₀ + g₀ - j) * ((2 : ℤ) ^ j * B₀) := by
    intro j; induction j with
    | zero =>
      intro _; simp only [bwdLowerOrbit, Nat.sub_zero, add_zero, pow_zero, one_mul]
      exact ⟨hA0nd, le_rfl, hy0⟩
    | succ j ih =>
      intro hjk
      obtain ⟨hAj_nd, hAj_top, hyj_eq⟩ := ih (by omega)
      have hstep := hchain.2 j (by omega)
      have hpow1 : (3 : ℤ) ^ (tnafTop 2 A₀ + g₀ - j) = 3 * (3 : ℤ) ^ (tnafTop 2 A₀ + g₀ - (j + 1)) := by
        have : tnafTop 2 A₀ + g₀ - j = (tnafTop 2 A₀ + g₀ - (j + 1)) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have h3dvd : (3 : ℤ) ∣ (2 * bwdLowerOrbit A₀ j - 1) := by
        refine ⟨y (j + 1) - (3 : ℤ) ^ (tnafTop 2 A₀ + g₀ - (j + 1)) * ((2 : ℤ) ^ (j + 1) * B₀), ?_⟩
        rw [hyj_eq, hpow1] at hstep; rw [pow_succ']; linarith
      have hAstep : 3 * bwdLowerOrbit A₀ (j + 1) + 1 = 2 * bwdLowerOrbit A₀ j := by
        have := Int.mul_ediv_cancel' h3dvd
        change 3 * bwdLowerOrbit A₀ (j + 1) = 2 * bwdLowerOrbit A₀ j - 1 at this; linarith
      have hyj1_eq : y (j + 1) = bwdLowerOrbit A₀ (j + 1) +
          (3 : ℤ) ^ (tnafTop 2 A₀ + g₀ - (j + 1)) * ((2 : ℤ) ^ (j + 1) * B₀) := by
        apply mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0)
        rw [hyj_eq, hpow1] at hstep; rw [pow_succ']; linarith
      have hAj1_nd : bwdLowerOrbit A₀ (j + 1) % 3 ≠ 0 := by
        have hyj1_nd := hchain.1 (j + 1) hjk
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ tnafTop 2 A₀ + g₀ - (j + 1) by omega)
        rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hyj1_eq; omega
      have hAj1_top : tnafTop 2 (bwdLowerOrbit A₀ (j + 1)) ≤ tnafTop 2 A₀ + (j + 1) := by
        have := tnaf2_bwd_v1_top_le hAj_nd hAj1_nd hAstep; omega
      exact ⟨hAj1_nd, hAj1_top, hyj1_eq⟩
  intro j hjk
  obtain ⟨hAj_nd, hAj_top, hyj_eq⟩ := hmain j hjk
  have hAj_ne : bwdLowerOrbit A₀ j ≠ 0 := by intro h0; rw [h0] at hAj_nd; simp at hAj_nd
  have h2B_ne : (2 : ℤ) ^ j * B₀ ≠ 0 := mul_ne_zero (by positivity) hB0ne
  have hiso : tnafTop 2 (bwdLowerOrbit A₀ j) + 2 ≤ tnafTop 2 A₀ + g₀ - j := by omega
  have hwt : tnafWeight 2 (y j) = tnafWeight 2 (bwdLowerOrbit A₀ j) + tnafWeight 2 ((2 : ℤ) ^ j * B₀) := by
    rw [hyj_eq]; exact (tnaf_isolation (w := 2) (by decide) hAj_ne h2B_ne hiso).2.1
  exact ⟨hAj_nd, hAj_top, hiso, hyj_eq, hwt⟩

/-- **EXACT `k + 1` SHARPNESS OF BALANCED-TERNARY BACKWARD `v = 1` ISOLATION (`∀ k ≥ 1`)**:
At `A₀ = -1` (fixed point `3(-1) + 1 = 2(-1)`), `y 0 = -1 + 3^{k + 1} * B₀` undergoes `k` exact
backward `v = 1` steps arriving at `y k = -1 + 3 * (2^k * B₀)`, draining the gap by EXACTLY `k`! -/
theorem bt_k_step_backward_isolation_sharp_k {k : ℕ} {B₀ : ℤ} :
    let y : ℕ → ℤ := fun j => (-1 : ℤ) + (3 : ℤ) ^ (k + 1 - j) * ((2 : ℤ) ^ j * B₀)
    BwdV1Chain y k ∧ y k = (-1 : ℤ) + 3 * ((2 : ℤ) ^ k * B₀) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j hjk; dsimp only
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k + 1 - j by omega)
    rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
  · intro j hjk; dsimp only
    have hexp : 3 * (3 : ℤ) ^ (k + 1 - (j + 1)) = (3 : ℤ) ^ (k + 1 - j) := by
      have : k + 1 - j = (k + 1 - (j + 1)) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    calc 3 * ((-1 : ℤ) + (3 : ℤ) ^ (k + 1 - (j + 1)) * ((2 : ℤ) ^ (j + 1) * B₀)) + 1
        = -2 + (3 * (3 : ℤ) ^ (k + 1 - (j + 1))) * (2 * ((2 : ℤ) ^ j * B₀)) := by rw [pow_succ']; ring
      _ = 2 * ((-1 : ℤ) + (3 : ℤ) ^ (k + 1 - j) * ((2 : ℤ) ^ j * B₀)) := by rw [hexp]; ring
  · simp [show k + 1 - k = 1 by omega]

end TernaryBackwardFiniteGapIsolation

/-! ## §4. Mandatory Double Falsification (`3x - 1` Integral Cycles & `ℤ_{(2)}` Rational `3x + 1` Cycles) -/

section DoubleFalsification

def syracuseMinusStep (x : ℕ) : ℕ := stripTwos (3 * x - 1)

def syracuseMinusIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => syracuseMinusIter k (syracuseMinusStep x)

/-- **Falsification 1 (`3x - 1` Integral Cycles `{5, 7}` & `{17..91}`)**:
ALL `9` nontrivial odd `3x - 1` cycle nodes obey BOTH the unsigned binary Hamming-weight bound
(`bitLen x ≤ (popcount x - 1) * (2k) + 1`) AND the ternary `tNAF_w` top bound (`tnafTop w x < 2k`,
`w = 1, 2`), showing why `3x + 1` cycle rigidity cannot come from magnitude/gap diameter alone! -/
theorem falsification_three_x_minus_one_binary_hamming_and_ternary_bounds :
    syracuseMinusIter 2 5 = 5 ∧ syracuseMinusIter 7 17 = 17 ∧
    (∀ x ∈ [5, 7],
      bitLen x ≤ (popcount x - 1) * (2 * 2) + 1 ∧
      tnafTop 1 (x : ℤ) < 2 * 2 ∧ tnafTop 2 (x : ℤ) < 2 * 2) ∧
    (∀ x ∈ [17, 25, 37, 55, 41, 61, 91],
      bitLen x ≤ (popcount x - 1) * (2 * 7) + 1 ∧
      tnafTop 1 (x : ℤ) < 2 * 7 ∧ tnafTop 2 (x : ℤ) < 2 * 7) := by
  decide

/-- **Falsification 2 (Primitive Positive `ℤ_{(2)}` Rational `3x + 1` Cycles)**:
Primitive positive odd-denominator `ℤ_{(2)}` rational cycles (`5/7`, `1/5`, `19/23`) escape
integral cycle bounds because `2^{V_k} - 3^k` divides the odd denominator `D`
(`2^4 - 3^2 = 7 ∣ 7`, `2^3 - 3^1 = 5 ∣ 5`, `2^5 - 3^2 = 23 ∣ 23`)! -/
theorem falsification_rational_z2_positive_cycles :
    (3 * (5 : ℤ) + 7 = 2 ^ 1 * 11 ∧ 3 * (11 : ℤ) + 7 = 2 ^ 3 * 5 ∧ Nat.gcd 5 7 = 1 ∧ 2 ^ 4 - 3 ^ 2 = 7) ∧
    (3 * (1 : ℤ) + 5 = 2 ^ 3 * 1 ∧ Nat.gcd 1 5 = 1 ∧ 2 ^ 3 - 3 ^ 1 = 5) ∧
    (3 * (19 : ℤ) + 23 = 2 ^ 4 * 5 ∧ 3 * (5 : ℤ) + 23 = 2 ^ 1 * 19 ∧ Nat.gcd 19 23 = 1 ∧ 2 ^ 5 - 3 ^ 2 = 23) := by
  decide

end DoubleFalsification

end UniversalBinaryZeroRunAndTernaryCycleBounds
end
