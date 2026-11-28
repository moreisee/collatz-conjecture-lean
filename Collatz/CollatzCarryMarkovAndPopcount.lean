module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.BinaryCarryTransducer
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal Diaconis–Fulman `×q + 1` Binary Carry Markov Chains & Exact Collatz Popcount Laws

This module develops an unconditional, closed-form spectral and combinatorial theory of binary
carry transducers for affine maps `n ↦ q * n + c₀` (`q` odd `≥ 3`) and exact Collatz binary
popcount dynamics (extending `Collatz.BinaryCarryTransducer`):

1. **Part 1 — Exact `q`-State Binary Carry Transducer & Doubly Stochastic Carry Chain `P_q`**:
   - General `q`-state binary carry transducer (`carryStep q c x = (q * x + c) / 2`,
     `carryOutBit q c x = (q * x + c) % 2`, `carryRun q L c n`, `carryIter q L c n`),
     with exact `L`-bit correctness: feeding the `L` binary bits of `n < 2^L` starting from
     carry `c₀ < q` produces exact output `(q * n + c₀) % 2^L` and final carry
     `c_L = (q * n + c₀) / 2^L < q` (`c₀ = 1` gives `q * n + 1`; `c₀ = 0` gives `q * n`).
   - Exact `q × q` Markov matrix `carryMat q : Matrix (Fin q) (Fin q) ℚ`:
     * **Universal Doubly Stochasticity**: row sums `= 1` AND column sums `= 1` for EVERY `q ≥ 1`
       (so the uniform distribution `π_c = 1/q` is stationary for every odd `q ≥ 3`).
     * **Exact Symmetry Classification**: `(carryMat q).transpose = carryMat q ↔ q = 3` (for all
       odd `q ≥ 3`: symmetric ONLY at Collatz `q = 3`, asymmetric for every odd `q ≥ 5`).

2. **Part 2 — Universal Exact Power Theorem `P_q^d = 2^{-d} I + (1 - 2^{-d}) (J / q)` &
   Exact `|λ| = 1/2` Spectral Rigidity**:
   - Exact `L`-step entry formula `(carryMat q ^ L) c c' = #{X < 2^L : (q * X + c) / 2^L = c'} / 2^L`.
   - **Universal Exact Power Theorem (`carryMat_pow_eq_rankOne`)**: for EVERY `q ≥ 1` and ANY
     `d ≥ 1` with `q ∣ (2^d - 1)` (guaranteed for every odd `q ≥ 3` via `d = Nat.totient q`),
     writing `2^d - 1 = q * m`, `⌊(q * X + c) / 2^d⌋` hits `c` exactly `m + 1` times and every
     `c' ≠ c` exactly `m` times as `X` ranges over `[0, 2^d)`, proving identically
     `carryMat q ^ d = (1 / 2^d) • I + ((1 - 1 / 2^d) / q) • J`!
   - Explicit exact specializations for `q = 3` (`P_3^2 = (1/4) I + (1/4) J`),
     `q = 5` (`P_5^4 = (1/16) I + (3/16) J`), and `q = 7` (`P_7^3 = (1/8) I + (1/8) J`).
   - **Universal Exact `|λ| = 1/2` Spectral Rigidity (`carryMat_nontrivial_eigenvalue_norm`)**:
     for EVERY odd `q ≥ 3` and EVERY eigenvalue `λ : ℂ` of `carryMat q` on the mean-zero subspace
     `1^⊥` (`∑ v_i = 0`, `v ≠ 0`), `λ^d = 2^{-d}` and **`‖λ‖ = 1 / 2` EXACTLY**!
   - For Collatz `q = 3`: exact eigenbasis `{1, +1/2, -1/2}`, exact `L^2` contraction
     `‖P_3^k v‖₂² = (1/4)^k ‖v‖₂²` on `1^⊥`, and exact closed-form `k`-step entry
     `(carryMat 3 ^ k) 2 0 = (1 - (1/4)^(k/2)) / 3`!

3. **Part 3 — Exact Closed-Form Collatz Binary Popcount Drop (`-(1 - 4^{-⌊(L-1)/2⌋}) / 3 → -1/3`
   & `-1/6`)**:
   - Exact popcount invariance under `2^k` scaling (`popcount_two_pow_mul`, `popcount_stripTwos`,
     `popcount_compStep_odd`, `popcount_syracuseStep`).
   - For EVERY `L ≥ 1` with ZERO approximation:
     * `oddPopcountDropAvg L = -(1 - (1/4)^((L - 1)/2)) / 3` (for both `3n + 1` and `syracuseStep n`),
     * `compPopcountDropAvg L = -(1 - (1/4)^((L - 1)/2)) / 6` (across ALL `n < 2^L` under `compStep`),
     * Exact limits `→ -1/3` and `→ -1/6`, plus certified exact values `L = 1..10`!

4. **Part 4 — Exact Kummer Carry Identity, Sharp Universal Bound `s_2(3n + 1) ≤ 2 s_2(n) - 1`,
   & Both Sharp Extremal Families (`k → 1` Collapse vs `k → 2k - 1` Maximal Growth)**:
   - Binary addition carry counter `binCarries`, Kummer's Carry Theorem
     `popcount (a + b) + binCarries a b = popcount a + popcount b`,
     `popcount (n + 1) + padicValNat 2 (n + 1) = popcount n + 1`, and Exact Collatz Kummer Identity
     `popcount (3 * n + 1) + padicValNat 2 (n + 1) + binCarries (2 * n) (n + 1) = 2 * popcount n + 1`.
   - **Sharp Universal Odd Upper Bound**: for EVERY odd `n ≥ 1`,
     `2 ≤ padicValNat 2 (n + 1) + binCarries (2 * n) (n + 1)`, hence
     `popcount (3 * n + 1) ≤ 2 * popcount n - 1` ALWAYS!
   - **Arbitrary Collapse (`k → 1`)**: `collapseNum k = (4^k - 1) / 3` (`= altNum k`) has
     `popcount = k` and `popcount (3 * n + 1) = 1`.
   - **Maximal Growth (`k → 2k - 1`) & Exact Sharp `L`-Bit Maximum Theorem**:
     `maxGrowNum k = (2^(2k + 1) - 5) / 3 < 2^(2k)` has `popcount = k` and
     `popcount (3 * m_k + 1) = 2k - 1`, attaining the exact sharp `L`-bit maximum
     `max_{odd n < 2^L} (popcount (3n + 1) - popcount n) = L / 2 - 1` for EVERY `L ≥ 2`!

5. **Part 5 — Master Capstone**: `collatz_carry_markov_and_popcount_master`.
-/

@[expose] public section

open Matrix

/-!
## Part 1 — Exact `q`-State Binary Carry Transducer & Doubly Stochastic Carry Chain `P_q`
-/

section CarryTransducerAndMatrix

/-- Next carry state of the `×q` binary transducer on carry `c` and input bit `x ∈ {0, 1}`. -/
def carryStep (q c x : ℕ) : ℕ :=
  (q * x + c) / 2

/-- Output bit of the `×q` binary transducer on carry `c` and input bit `x ∈ {0, 1}`. -/
def carryOutBit (q c x : ℕ) : ℕ :=
  (q * x + c) % 2

/-- Closed-form `L`-bit final carry `(q * (n % 2^L) + c) / 2^L`. -/
def carryIter (q L c n : ℕ) : ℕ :=
  (q * (n % 2 ^ L) + c) / 2 ^ L

/-- Iterative `L`-step bit-by-bit transducer returning `(finalCarry, outputLowLBits)`. -/
def carryRun (q : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, c, _ => (c, 0)
  | L + 1, c, n =>
    let b := n % 2
    let c' := carryStep q c b
    let y := carryOutBit q c b
    let res := carryRun q L c' (n / 2)
    (res.1, y + 2 * res.2)

theorem carryStep_lt {q c x : ℕ} (hc : c < q) (hx : x ≤ 1) :
    carryStep q c x < q := by
  unfold carryStep
  have h1 : q * x ≤ q := by
    calc q * x ≤ q * 1 := Nat.mul_le_mul_left q hx
      _ = q := mul_one q
  omega

/-- **Exact Transducer Correctness Theorem (`carryRun_eq`)**:
for ALL `q, L, c, n : ℕ`, feeding the low `L` bits of `n` through the `q`-state binary carry
transducer starting at carry `c` produces the exact final carry `(q * (n % 2^L) + c) / 2^L`
and exact low `L`-bit output `(q * (n % 2^L) + c) % 2^L`! -/
theorem carryRun_eq (q L c n : ℕ) :
    carryRun q L c n = ((q * (n % 2 ^ L) + c) / 2 ^ L, (q * (n % 2 ^ L) + c) % 2 ^ L) := by
  induction L generalizing c n with
  | zero =>
    simp [carryRun, Nat.mod_one]
  | succ L ih =>
    simp only [carryRun, carryStep, carryOutBit]
    rw [ih ((q * (n % 2) + c) / 2) (n / 2)]
    have hmod_split : n % 2 ^ (L + 1) = n % 2 + 2 * ((n / 2) % 2 ^ L) := by
      rw [pow_succ', ← Nat.mod_mul_right_div_self n 2 (2 ^ L)]
      have h1 : n % (2 * 2 ^ L) % 2 = n % 2 := Nat.mod_mod_of_dvd n (dvd_mul_right 2 (2 ^ L))
      omega
    have hlin : q * (n % 2 ^ (L + 1)) + c =
        (q * (n % 2) + c) % 2 + 2 * (q * ((n / 2) % 2 ^ L) + (q * (n % 2) + c) / 2) := by
      rw [hmod_split]
      have hdiv := Nat.div_add_mod (q * (n % 2) + c) 2
      linarith
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := pow_succ' 2 L
    ext
    · dsimp only
      rw [hlin, hpow, ← Nat.div_div_eq_div_mul]
      have hhalf : ((q * (n % 2) + c) % 2 + 2 * (q * ((n / 2) % 2 ^ L) + (q * (n % 2) + c) / 2)) / 2 =
          q * ((n / 2) % 2 ^ L) + (q * (n % 2) + c) / 2 := by
        have hlt : (q * (n % 2) + c) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      rw [hhalf]
    · dsimp only
      rw [hlin, hpow]
      set r := (q * (n % 2) + c) % 2
      set b := q * ((n / 2) % 2 ^ L) + (q * (n % 2) + c) / 2
      have hlt : r < 2 := Nat.mod_lt _ (by decide)
      have h2 := Nat.mod_mul_right_div_self (r + 2 * b) 2 (2 ^ L)
      have hmod2 : (r + 2 * b) % (2 * 2 ^ L) % 2 = r := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 ^ L))]; omega
      have hdiv2 : (r + 2 * b) / 2 = b := by omega
      rw [hdiv2] at h2
      omega

/-- Exact reconstruction & carry-state invariance for `n < 2^L` and `c < q`:
`(carryRun q L c n).1 = (q * n + c) / 2^L < q`, `(carryRun q L c n).2 = (q * n + c) % 2^L`, and
`(carryRun q L c n).2 + 2^L * (carryRun q L c n).1 = q * n + c` (`c = 1` gives `q * n + 1`,
`c = 0` gives `q * n`). -/
theorem carryRun_correct_of_lt {q L c n : ℕ} (hn : n < 2 ^ L) (hc : c < q) :
    (carryRun q L c n).1 = (q * n + c) / 2 ^ L ∧
    (carryRun q L c n).2 = (q * n + c) % 2 ^ L ∧
    (carryRun q L c n).1 < q ∧
    (carryRun q L c n).2 + 2 ^ L * (carryRun q L c n).1 = q * n + c := by
  rw [carryRun_eq, Nat.mod_eq_of_lt hn]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · refine Nat.div_lt_of_lt_mul ?_
    have h1 : q * (n + 1) ≤ q * 2 ^ L := Nat.mul_le_mul_left q (by omega)
    nlinarith
  · rw [add_comm]; exact Nat.div_add_mod (q * n + c) (2 ^ L)

/-- The `q × q` Diaconis–Fulman binary carry transition matrix `P_q`:
`P_q(c, c') = (1 / 2) * #{x ∈ {0, 1} : (q * x + c) / 2 = c'}`. -/
def carryMat (q : ℕ) : Matrix (Fin q) (Fin q) ℚ :=
  Matrix.of fun c c' =>
    ((if carryStep q c.1 0 = c'.1 then (1 : ℚ) else 0) +
     (if carryStep q c.1 1 = c'.1 then (1 : ℚ) else 0)) / 2

/-- **Universal Row-Stochasticity**: for EVERY `q ≥ 1` and EVERY state `c : Fin q`,
`∑ c', carryMat q c c' = 1`! -/
theorem carryMat_row_sum (q : ℕ) (c : Fin q) :
    ∑ c' : Fin q, carryMat q c c' = 1 := by
  unfold carryMat
  simp only [Matrix.of_apply, ← Finset.sum_div, Finset.sum_add_distrib]
  have h0_lt : carryStep q c.1 0 < q := carryStep_lt c.isLt (by decide)
  have h1_lt : carryStep q c.1 1 < q := carryStep_lt c.isLt (by decide)
  have hs0 : ∑ c' : Fin q, (if carryStep q c.1 0 = c'.1 then (1 : ℚ) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨carryStep q c.1 0, h0_lt⟩]
    · simp
    · intro b _ hne
      have hval : carryStep q c.1 0 ≠ b.1 := fun h => hne (Fin.ext h.symm)
      simp [hval]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs1 : ∑ c' : Fin q, (if carryStep q c.1 1 = c'.1 then (1 : ℚ) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨carryStep q c.1 1, h1_lt⟩]
    · simp
    · intro b _ hne
      have hval : carryStep q c.1 1 ≠ b.1 := fun h => hne (Fin.ext h.symm)
      simp [hval]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hs0, hs1]; norm_num

/-- **Universal Column-Stochasticity (Doubly Stochastic!)**: for EVERY `q ≥ 1` and EVERY `c' : Fin q`,
`∑ c, carryMat q c c' = 1`! (Because `2c'` and `2c' + 1` in `[0, 2q)` each have a unique
representation `q * x + c` with `x ∈ {0, 1}` and `c < q`!) -/
theorem carryMat_col_sum (q : ℕ) (c' : Fin q) :
    ∑ c : Fin q, carryMat q c c' = 1 := by
  unfold carryMat
  simp only [Matrix.of_apply, ← Finset.sum_div, Finset.sum_add_distrib]
  -- Count preimages `(x, c) ∈ {0, 1} × Fin q` of `v ∈ {2c', 2c' + 1}`!
  have hcount : ∀ v : ℕ, v < 2 * q →
      (∑ c : Fin q, (if c.1 = v then (1 : ℚ) else 0)) +
      (∑ c : Fin q, (if q + c.1 = v then (1 : ℚ) else 0)) = 1 := by
    intro v hv
    by_cases hlt : v < q
    · have h1 : ∑ c : Fin q, (if c.1 = v then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨v, hlt⟩]
        · simp
        · intro b _ hne; have : b.1 ≠ v := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ c : Fin q, (if q + c.1 = v then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have : q + c.1 ≠ v := by omega
        simp [this]
      rw [h1, h2, add_zero]
    · have h1 : ∑ c : Fin q, (if c.1 = v then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have := c.isLt; have : c.1 ≠ v := by omega
        simp [this]
      have h2 : ∑ c : Fin q, (if q + c.1 = v then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨v - q, by omega⟩]
        · simp [show q + (v - q) = v by omega]
        · intro b _ hne
          have : q + b.1 ≠ v := fun h => hne (Fin.ext (show b.1 = v - q by omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, zero_add]
  have hsplit0 : ∀ c : Fin q,
      (if carryStep q c.1 0 = c'.1 then (1 : ℚ) else 0) =
      (if c.1 = 2 * c'.1 then (1 : ℚ) else 0) + (if c.1 = 2 * c'.1 + 1 then (1 : ℚ) else 0) := by
    intro c
    unfold carryStep
    simp only [mul_zero, zero_add]
    by_cases h1 : c.1 = 2 * c'.1
    · have hd : c.1 / 2 = c'.1 := by omega
      rw [hd, h1]; simp
    · by_cases h2 : c.1 = 2 * c'.1 + 1
      · have hd : c.1 / 2 = c'.1 := by omega
        rw [hd, h2]; simp
      · have hd : c.1 / 2 ≠ c'.1 := by omega
        simp only [hd, h1, h2, ↓reduceIte, add_zero]
  have hsplit1 : ∀ c : Fin q,
      (if carryStep q c.1 1 = c'.1 then (1 : ℚ) else 0) =
      (if q + c.1 = 2 * c'.1 then (1 : ℚ) else 0) + (if q + c.1 = 2 * c'.1 + 1 then (1 : ℚ) else 0) := by
    intro c
    unfold carryStep
    simp only [mul_one]
    by_cases h1 : q + c.1 = 2 * c'.1
    · have hd : (q + c.1) / 2 = c'.1 := by omega
      rw [hd, h1]; simp
    · by_cases h2 : q + c.1 = 2 * c'.1 + 1
      · have hd : (q + c.1) / 2 = c'.1 := by omega
        rw [hd, h2]; simp
      · have hd : (q + c.1) / 2 ≠ c'.1 := by omega
        simp only [hd, h1, h2, ↓reduceIte, add_zero]
  simp_rw [hsplit0, hsplit1, Finset.sum_add_distrib]
  have hv0 := hcount (2 * c'.1) (by have := c'.isLt; omega)
  have hv1 := hcount (2 * c'.1 + 1) (by have := c'.isLt; omega)
  linarith

/-- Uniform distribution `π_c = 1/q` is BOTH left- and right-stationary for `carryMat q` (`q ≥ 1`). -/
theorem carryMat_uniform_stationary {q : ℕ} (_hq : 0 < q) :
    let π : Fin q → ℚ := fun _ => (1 : ℚ) / (q : ℚ)
    π ᵥ* carryMat q = π ∧ carryMat q *ᵥ π = π := by
  dsimp only
  constructor
  · funext c'
    simp only [Matrix.vecMul, dotProduct, ← Finset.mul_sum, carryMat_col_sum, mul_one]
  · funext c
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, carryMat_row_sum, one_mul]

/-- **Exact Symmetry Classification (`carryMat_transpose_eq_iff`)**:
among all odd `q ≥ 3`, the binary carry Markov matrix `carryMat q` is symmetric
**IF AND ONLY IF `q = 3`**! -/
theorem carryMat_transpose_eq_iff {q : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q) :
    (carryMat q).transpose = carryMat q ↔ q = 3 := by
  constructor
  · intro hsym
    by_contra hne
    have hq5 : 5 ≤ q := by rcases hodd with ⟨m, rfl⟩; omega
    have h01 := congrFun (congrFun hsym ⟨0, by omega⟩) ⟨1, by omega⟩
    simp only [Matrix.transpose_apply, carryMat, Matrix.of_apply, carryStep] at h01
    have hc10 : (q * 0 + 1) / 2 = 0 := by omega
    have hc11 : (q * 1 + 1) / 2 ≠ 0 := by omega
    have hc00 : (q * 0 + 0) / 2 ≠ 1 := by omega
    have hc01 : (q * 1 + 0) / 2 ≠ 1 := by omega
    simp only [hc10, hc11, hc00, hc01, ↓reduceIte] at h01
    norm_num at h01
  · rintro rfl
    ext c c'
    fin_cases c <;> fin_cases c' <;> norm_num [carryMat, carryStep]

end CarryTransducerAndMatrix

/-!
## Part 2 — Universal Exact Power Theorem `P_q^d = 2^{-d} I + (1 - 2^{-d}) (J / q)` &
## Exact `|λ| = 1/2` Spectral Rigidity
-/

section UniversalPowerAndSpectralRigidity

/-- Helper: splitting `∑ X ∈ range (2 * N), f X` into even (`2 * Y`) and odd (`2 * Y + 1`) terms. -/
private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ X ∈ Finset.range (2 * N), f X = ∑ Y ∈ Finset.range N, (f (2 * Y) + f (2 * Y + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- **Exact `L`-Step Matrix Entry Formula (`carryMat_pow_apply`)**:
for EVERY `q ≥ 1`, EVERY `L : ℕ`, and ALL `c, c' : Fin q`:
`(carryMat q ^ L) c c' = (#{X < 2^L : (q * X + c) / 2^L = c'}) / 2^L`! -/
theorem carryMat_pow_apply (q L : ℕ) (c c' : Fin q) :
    (carryMat q ^ L) c c' =
      (((Finset.range (2 ^ L)).filter fun X => (q * X + c.1) / 2 ^ L = c'.1).card : ℚ) /
        (2 : ℚ) ^ L := by
  induction L generalizing c with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, div_one, Nat.div_one, Finset.range_one]
    by_cases h : c = c'
    · subst h
      have hf : ({0} : Finset ℕ).filter (fun X => q * X + c.1 = c.1) = {0} := by simp
      rw [hf]; simp
    · have hne : c.1 ≠ c'.1 := fun hv => h (Fin.ext hv)
      have hf : ({0} : Finset ℕ).filter (fun X => q * X + c.1 = c'.1) = ∅ := by
        simp [hne]
      rw [hf]; simp [h]
  | succ L ih =>
    rw [pow_succ', Matrix.mul_apply]
    have h0_lt : carryStep q c.1 0 < q := carryStep_lt c.isLt (by decide)
    have h1_lt : carryStep q c.1 1 < q := carryStep_lt c.isLt (by decide)
    have hrow : ∑ k : Fin q, carryMat q c k * (carryMat q ^ L) k c' =
        ((carryMat q ^ L) ⟨carryStep q c.1 0, h0_lt⟩ c' +
         (carryMat q ^ L) ⟨carryStep q c.1 1, h1_lt⟩ c') / 2 := by
      have hsub : ∀ k : Fin q, carryMat q c k * (carryMat q ^ L) k c' =
          ((if carryStep q c.1 0 = k.1 then (1 : ℚ) else 0) * (carryMat q ^ L) k c' +
           (if carryStep q c.1 1 = k.1 then (1 : ℚ) else 0) * (carryMat q ^ L) k c') / 2 := fun k => by
        unfold carryMat; simp only [Matrix.of_apply]; ring
      simp_rw [hsub, ← Finset.sum_div, Finset.sum_add_distrib]
      have hs0 : ∑ k : Fin q, (if carryStep q c.1 0 = k.1 then (1 : ℚ) else 0) * (carryMat q ^ L) k c' =
          (carryMat q ^ L) ⟨carryStep q c.1 0, h0_lt⟩ c' := by
        rw [Finset.sum_eq_single ⟨carryStep q c.1 0, h0_lt⟩]
        · simp
        · intro b _ hne
          have hv : carryStep q c.1 0 ≠ b.1 := fun h => hne (Fin.ext h.symm)
          simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs1 : ∑ k : Fin q, (if carryStep q c.1 1 = k.1 then (1 : ℚ) else 0) * (carryMat q ^ L) k c' =
          (carryMat q ^ L) ⟨carryStep q c.1 1, h1_lt⟩ c' := by
        rw [Finset.sum_eq_single ⟨carryStep q c.1 1, h1_lt⟩]
        · simp
        · intro b _ hne
          have hv : carryStep q c.1 1 ≠ b.1 := fun h => hne (Fin.ext h.symm)
          simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs0, hs1]
    rw [hrow, ih, ih]
    have hcard_split :
        (((Finset.range (2 ^ (L + 1))).filter fun X => (q * X + c.1) / 2 ^ (L + 1) = c'.1).card : ℚ) =
        (((Finset.range (2 ^ L)).filter fun Y => (q * Y + carryStep q c.1 0) / 2 ^ L = c'.1).card : ℚ) +
        (((Finset.range (2 ^ L)).filter fun Y => (q * Y + carryStep q c.1 1) / 2 ^ L = c'.1).card : ℚ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [pow_succ', sum_range_two_mul, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun Y _ => ?_
        have heq : (q * (2 * Y) + c.1) / (2 * 2 ^ L) = (q * Y + carryStep q c.1 0) / 2 ^ L := by
          rw [← Nat.div_div_eq_div_mul]
          congr 1
          unfold carryStep
          have hmul : q * (2 * Y) + c.1 = 2 * (q * Y) + c.1 := by ring
          rw [hmul]; omega
        rw [heq]
      · refine Finset.sum_congr rfl fun Y _ => ?_
        have heq : (q * (2 * Y + 1) + c.1) / (2 * 2 ^ L) = (q * Y + carryStep q c.1 1) / 2 ^ L := by
          rw [← Nat.div_div_eq_div_mul]
          congr 1
          unfold carryStep
          have hmul : q * (2 * Y + 1) + c.1 = 2 * (q * Y) + (q * 1 + c.1) := by ring
          rw [hmul]; omega
        rw [heq]
    rw [hcard_split, pow_succ']
    push_cast; field_simp

/-- Existence of a positive order `d ≥ 1` with `q ∣ (2^d - 1)` for EVERY odd `q ≥ 3`
(via Euler's theorem `d = Nat.totient q`). -/
theorem exists_two_pow_sub_one_dvd_of_odd {q : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q) :
    ∃ d : ℕ, 1 ≤ d ∧ q ∣ (2 ^ d - 1) := by
  refine ⟨Nat.totient q, Nat.totient_pos.mpr (by omega), ?_⟩
  have hcop : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hodd)
  have hmod : 2 ^ Nat.totient q ≡ 1 [MOD q] := Nat.ModEq.pow_totient hcop
  have hge1 : 1 ≤ 2 ^ Nat.totient q := Nat.one_le_two_pow
  exact (Nat.modEq_iff_dvd' hge1).mp hmod.symm

/-- **UNIVERSAL EXACT POWER THEOREM (`carryMat_pow_eq_rankOne`)**:
for EVERY `q ≥ 1` and ANY `d ≥ 1` with `q ∣ (2^d - 1)`:
`carryMat q ^ d = (1 / 2^d) • I + ((1 - 1 / 2^d) / q) • J` IDENTICALLY!
(Proof from the Book: writing `2^d - 1 = q * m`, as `X` runs over `[0, 2^d)`,
`⌊(q * X + c) / 2^d⌋` hits `c` exactly `m + 1` times and every `c' ≠ c` exactly `m` times!) -/
theorem carryMat_pow_eq_rankOne {q d : ℕ} (hq : 0 < q) (_hd : 1 ≤ d) (hdvd : q ∣ (2 ^ d - 1)) :
    carryMat q ^ d =
      (1 / (2 : ℚ) ^ d) • (1 : Matrix (Fin q) (Fin q) ℚ) +
      ((1 - 1 / (2 : ℚ) ^ d) / (q : ℚ)) • Matrix.of (fun _ _ => (1 : ℚ)) := by
  rcases hdvd with ⟨m, hm⟩
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2d_eq : 2 ^ d = q * m + 1 := by omega
  ext c c'
  rw [carryMat_pow_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, mul_one]
  set lo : ℕ := c'.1 * m + (if c.1 < c'.1 then 1 else 0)
  set hi : ℕ := (c'.1 + 1) * m + (if c.1 ≤ c'.1 then 1 else 0)
  have hfilt : (Finset.range (2 ^ d)).filter (fun X => (q * X + c.1) / 2 ^ d = c'.1) =
      Finset.Ico lo hi := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have hc_lt : c.1 < q := c.isLt
    have hc'_lt : c'.1 < q := c'.isLt
    have hdiv_iff : (q * X + c.1) / 2 ^ d = c'.1 ↔
        c'.1 * 2 ^ d ≤ q * X + c.1 ∧ q * X + c.1 < (c'.1 + 1) * 2 ^ d := by
      constructor
      · intro h
        have h1 := Nat.div_mul_le_self (q * X + c.1) (2 ^ d)
        have h2 := Nat.lt_div_mul_add (a := q * X + c.1) (b := 2 ^ d) (by positivity)
        rw [h] at h1 h2
        exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩
        have hge : c'.1 ≤ (q * X + c.1) / 2 ^ d := (Nat.le_div_iff_mul_le (by positivity)).mpr h1
        have hlt : (q * X + c.1) / 2 ^ d < c'.1 + 1 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h2
        omega
    rw [hdiv_iff, h2d_eq]
    have hmul_lo : c'.1 * (q * m + 1) = q * (c'.1 * m) + c'.1 := by ring
    have hmul_hi : (c'.1 + 1) * (q * m + 1) = q * ((c'.1 + 1) * m) + c'.1 + 1 := by ring
    rw [hmul_lo, hmul_hi]
    constructor
    · rintro ⟨_, h1, h2⟩
      constructor
      · dsimp only [lo]
        by_cases hlt : c.1 < c'.1
        · simp only [hlt, ↓reduceIte]
          by_contra hbad
          have hle : X ≤ c'.1 * m := by omega
          have hqle : q * X ≤ q * (c'.1 * m) := Nat.mul_le_mul_left q hle
          omega
        · simp only [hlt, ↓reduceIte, add_zero]
          by_contra hbad
          have hle : X + 1 ≤ c'.1 * m := by omega
          have hqle : q * (X + 1) ≤ q * (c'.1 * m) := Nat.mul_le_mul_left q hle
          nlinarith
      · dsimp only [hi]
        by_cases hle : c.1 ≤ c'.1
        · simp only [hle, ↓reduceIte]
          by_contra hbad
          have hge : (c'.1 + 1) * m + 1 ≤ X := by omega
          have hqge : q * ((c'.1 + 1) * m + 1) ≤ q * X := Nat.mul_le_mul_left q hge
          nlinarith
        · simp only [hle, ↓reduceIte, add_zero]
          by_contra hbad
          have hge : (c'.1 + 1) * m ≤ X := by omega
          have hqge : q * ((c'.1 + 1) * m) ≤ q * X := Nat.mul_le_mul_left q hge
          omega
    · rintro ⟨hlo, hhi⟩
      have hX_lt : X < q * m + 1 := by
        dsimp only [hi] at hhi
        by_cases hle : c.1 ≤ c'.1
        · simp only [hle, ↓reduceIte] at hhi
          have h1 : (c'.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
          omega
        · simp only [hle, ↓reduceIte, add_zero] at hhi
          have h1 : (c'.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
          omega
      refine ⟨hX_lt, ?_, ?_⟩
      · dsimp only [lo] at hlo
        by_cases hlt : c.1 < c'.1
        · simp only [hlt, ↓reduceIte] at hlo
          have hqge : q * (c'.1 * m + 1) ≤ q * X := Nat.mul_le_mul_left q hlo
          nlinarith
        · simp only [hlt, ↓reduceIte, add_zero] at hlo
          have hqge : q * (c'.1 * m) ≤ q * X := Nat.mul_le_mul_left q hlo
          omega
      · dsimp only [hi] at hhi
        by_cases hle : c.1 ≤ c'.1
        · simp only [hle, ↓reduceIte] at hhi
          have hqle : q * X ≤ q * ((c'.1 + 1) * m) := Nat.mul_le_mul_left q (by omega)
          omega
        · simp only [hle, ↓reduceIte, add_zero] at hhi
          have hqle : q * (X + 1) ≤ q * ((c'.1 + 1) * m) := Nat.mul_le_mul_left q (by omega)
          nlinarith
  rw [hfilt, Nat.card_Ico]
  have hdiff : hi - lo = m + (if c = c' then 1 else 0) := by
    dsimp only [lo, hi]
    have hmul : (c'.1 + 1) * m = c'.1 * m + m := by ring
    rw [hmul]
    by_cases heq : c = c'
    · subst heq; simp only [lt_irrefl, le_refl, ↓reduceIte, add_zero]; omega
    · have hv : c.1 ≠ c'.1 := fun h => heq (Fin.ext h)
      by_cases hlt : c.1 < c'.1
      · have hle : c.1 ≤ c'.1 := le_of_lt hlt
        simp only [heq, hlt, hle, ↓reduceIte, add_zero]; omega
      · have hle : ¬ c.1 ≤ c'.1 := by omega
        simp only [heq, hlt, hle, ↓reduceIte, add_zero]; omega
  rw [hdiff]
  have hqm : (q : ℚ) * (m : ℚ) = (2 : ℚ) ^ d - 1 := by
    have hnat : q * m + 1 = 2 ^ d := h2d_eq.symm
    have hQ : (q : ℚ) * (m : ℚ) + 1 = (2 : ℚ) ^ d := by exact_mod_cast hnat
    linarith
  have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2ne : (2 : ℚ) ^ d ≠ 0 := by positivity
  have hm_eq : (m : ℚ) = ((2 : ℚ) ^ d - 1) / (q : ℚ) := by
    rw [eq_div_iff hqne, mul_comm]; exact hqm
  by_cases heq : c = c'
  · simp only [heq, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_one]
    rw [hm_eq]; field_simp; ring
  · simp only [heq, ↓reduceIte, add_zero, mul_zero, zero_add]
    rw [hm_eq]; field_simp

/-- Exact specializations for `q = 3` (`d = 2`), `q = 5` (`d = 4`), and `q = 7` (`d = 3`):
- `P_3^2 = (1/4) I + (1/4) J`
- `P_5^4 = (1/16) I + (3/16) J`
- `P_7^3 = (1/8) I + (1/8) J`! -/
theorem carryMat_exact_powers_3_5_7 :
    (carryMat 3 ^ 2 = (1 / 4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) +
      (1 / 4 : ℚ) • Matrix.of (fun _ _ => (1 : ℚ))) ∧
    (carryMat 5 ^ 4 = (1 / 16 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ) +
      (3 / 16 : ℚ) • Matrix.of (fun _ _ => (1 : ℚ))) ∧
    (carryMat 7 ^ 3 = (1 / 8 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) +
      (1 / 8 : ℚ) • Matrix.of (fun _ _ => (1 : ℚ))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := carryMat_pow_eq_rankOne (q := 3) (d := 2) (by decide) (by decide) (by decide)
    convert h using 2 <;> norm_num
  · have h := carryMat_pow_eq_rankOne (q := 5) (d := 4) (by decide) (by decide) (by decide)
    convert h using 2 <;> norm_num
  · have h := carryMat_pow_eq_rankOne (q := 7) (d := 3) (by decide) (by decide) (by decide)
    convert h using 2 <;> norm_num

/-- **UNIVERSAL EXACT `|λ| = 1/2` SPECTRAL RIGIDITY (`carryMat_nontrivial_eigenvalue_norm`)**:
for EVERY odd `q ≥ 3` and EVERY eigenvalue `λ : ℂ` of `carryMat q` on the mean-zero subspace `1^⊥`
(`∑ i, v i = 0`, `v ≠ 0`), EVERY positive order `d` with `q ∣ (2^d - 1)` satisfies
`λ ^ d = 1 / 2^d` and **`‖λ‖ = 1 / 2` EXACTLY**! -/
theorem carryMat_nontrivial_eigenvalue_norm {q : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q)
    (lam : ℂ) (v : Fin q → ℂ) (hv0 : v ≠ 0) (hmean : ∑ i : Fin q, v i = 0)
    (heig : ((carryMat q).map (algebraMap ℚ ℂ)) *ᵥ v = lam • v) :
    (∀ d : ℕ, 1 ≤ d → q ∣ (2 ^ d - 1) → lam ^ d = (1 : ℂ) / (2 : ℂ) ^ d) ∧
    ‖lam‖ = (1 / 2 : ℝ) := by
  set M : Matrix (Fin q) (Fin q) ℂ := (carryMat q).map (algebraMap ℚ ℂ)
  have hpow_eig : ∀ k : ℕ, (M ^ k) *ᵥ v = (lam ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  have hmap_pow : ∀ k : ℕ, M ^ k = (carryMat q ^ k).map (algebraMap ℚ ℂ) := by
    intro k
    induction k with
    | zero =>
      ext i j; simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      ext i j
      simp [M, Matrix.mul_apply, map_sum, map_mul]
  have hpow_eq : ∀ d : ℕ, 1 ≤ d → q ∣ (2 ^ d - 1) → lam ^ d = (1 : ℂ) / (2 : ℂ) ^ d := by
    intro d hd hdvd
    have hrank := carryMat_pow_eq_rankOne (by omega : 0 < q) hd hdvd
    have hMv := hpow_eig d
    rw [hmap_pow d, hrank] at hMv
    obtain ⟨i, hi⟩ : ∃ i : Fin q, v i ≠ 0 := Function.ne_iff.mp hv0
    have hcoord := congrFun hMv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one, Pi.smul_apply] at hcoord
    have hsimp : ∑ j : Fin q,
        ((algebraMap ℚ ℂ) ((1 / (2 : ℚ) ^ d) * (if i = j then 1 else 0) +
          (1 - 1 / (2 : ℚ) ^ d) / (q : ℚ))) * v j =
        ((1 : ℂ) / (2 : ℂ) ^ d) * v i := by
      simp only [map_add, map_mul, map_div₀, map_sub, map_one, map_pow, map_ofNat, map_natCast,
        add_mul, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin q, (1 / (2 : ℂ) ^ d * (algebraMap ℚ ℂ) (if i = j then 1 else 0)) * v j =
          (1 / (2 : ℂ) ^ d) * v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          have hji : i ≠ j := hne.symm
          simp [hji]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ j : Fin q, (1 - 1 / (2 : ℂ) ^ d) / (q : ℂ) * v j = 0 := by
        rw [← Finset.mul_sum, hmean, mul_zero]
      rw [h1, h2, add_zero]
    rw [hsimp] at hcoord
    exact mul_right_cancel₀ hi hcoord.symm
  refine ⟨hpow_eq, ?_⟩
  obtain ⟨d, hd, hdvd⟩ := exists_two_pow_sub_one_dvd_of_odd hq3 hodd
  have hld := hpow_eq d hd hdvd
  have hnorm_pow : ‖lam‖ ^ d = (1 / 2 : ℝ) ^ d := by
    have hmul : ((2 : ℂ) * lam) ^ d = 1 := by
      rw [mul_pow, hld]
      have h2ne : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
      field_simp
    have hnm := congrArg (fun z : ℂ => ‖z‖) hmul
    rw [Complex.norm_pow, Complex.norm_mul, Complex.norm_ofNat] at hnm
    have h1 : ‖(1 : ℂ)‖ = 1 := by norm_num [Complex.norm_def, Complex.normSq_apply]
    rw [h1] at hnm
    have h2 : (2 : ℝ) * ‖lam‖ = 1 :=
      (pow_left_inj₀ (by positivity) (by norm_num) (show d ≠ 0 by omega)).mp (by simpa using hnm)
    have hhalf : ‖lam‖ = 1 / 2 := by linarith
    rw [hhalf]
  exact pow_left_inj₀ (norm_nonneg lam) (by positivity) (by omega) |>.mp hnorm_pow

/-- Exact Collatz `q = 3` eigenbasis `{1, +1/2, -1/2}` and exact `L^2` contraction
`‖P_3^k v‖₂² = (1/4)^k ‖v‖₂²` on `1^⊥` (`v 0 + v 1 + v 2 = 0`)! -/
theorem carryMat_three_spectrum_and_l2_contraction :
    (carryMat 3 *ᵥ ![1, 1, 1] = (1 : ℚ) • ![1, 1, 1] ∧
     carryMat 3 *ᵥ ![1, 0, -1] = (1 / 2 : ℚ) • ![1, 0, -1] ∧
     carryMat 3 *ᵥ ![1, -2, 1] = (-1 / 2 : ℚ) • ![1, -2, 1]) ∧
    (∀ (k : ℕ) (v : Fin 3 → ℝ), v 0 + v 1 + v 2 = 0 →
      ∑ i : Fin 3, ((((carryMat 3).map (algebraMap ℚ ℝ) ^ k) *ᵥ v) i) ^ 2 =
        (1 / 4 : ℝ) ^ k * ∑ i : Fin 3, (v i) ^ 2) := by
  have heigs :
      carryMat 3 *ᵥ ![1, 1, 1] = (1 : ℚ) • ![1, 1, 1] ∧
      carryMat 3 *ᵥ ![1, 0, -1] = (1 / 2 : ℚ) • ![1, 0, -1] ∧
      carryMat 3 *ᵥ ![1, -2, 1] = (-1 / 2 : ℚ) • ![1, -2, 1] := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i; fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul] <;>
        norm_num [carryMat, carryStep])
  refine ⟨heigs, ?_⟩
  set M3 : Matrix (Fin 3) (Fin 3) ℝ := (carryMat 3).map (algebraMap ℚ ℝ)
  have hM3_apply : ∀ w : Fin 3 → ℝ,
      (M3 *ᵥ w) 0 = (w 0 + w 1) / 2 ∧
      (M3 *ᵥ w) 1 = (w 0 + w 2) / 2 ∧
      (M3 *ᵥ w) 2 = (w 1 + w 2) / 2 := by
    intro w
    have he : ∀ i j : Fin 3, M3 i j = ((carryMat 3 i j : ℚ) : ℝ) := fun _ _ => rfl
    have hc :
        carryMat 3 0 0 = 1 / 2 ∧ carryMat 3 0 1 = 1 / 2 ∧ carryMat 3 0 2 = 0 ∧
        carryMat 3 1 0 = 1 / 2 ∧ carryMat 3 1 1 = 0 ∧ carryMat 3 1 2 = 1 / 2 ∧
        carryMat 3 2 0 = 0 ∧ carryMat 3 2 1 = 1 / 2 ∧ carryMat 3 2 2 = 1 / 2 := by
      norm_num [carryMat, carryStep]
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, he, hc]; push_cast; ring)
  have hone : ∀ w : Fin 3 → ℝ, w 0 + w 1 + w 2 = 0 →
      (M3 *ᵥ w) 0 + (M3 *ᵥ w) 1 + (M3 *ᵥ w) 2 = 0 ∧
      ∑ i : Fin 3, ((M3 *ᵥ w) i) ^ 2 = (1 / 4 : ℝ) * ∑ i : Fin 3, (w i) ^ 2 := by
    intro w hw
    rcases hM3_apply w with ⟨h0, h1, h2⟩
    refine ⟨by linarith, ?_⟩
    simp only [Fin.sum_univ_three, h0, h1, h2]
    have hw2 : w 2 = -w 0 - w 1 := by linarith
    rw [hw2]; ring
  intro k
  induction k with
  | zero => intro v _; simp
  | succ k ih =>
    intro v hv
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    have ⟨hmean1, hnorm1⟩ := hone v hv
    rw [ih (M3 *ᵥ v) hmean1, hnorm1, pow_succ]; ring

/-- **Exact Closed-Form `k`-Step Entry `(carryMat 3 ^ k) 2 0 = (1 - (1/4)^(k/2)) / 3`**!
(Also records the full exact closed-form row from `c₁ = 2` and from `c₀ = 1`!) -/
theorem carryMat_three_pow_entry_two_zero (k : ℕ) :
    (carryMat 3 ^ k) 2 0 = (1 - (1 / 4 : ℚ) ^ (k / 2)) / 3 := by
  have hcol : ∀ m : ℕ, ∀ c' : Fin 3, ∑ c : Fin 3, (carryMat 3 ^ m) c c' = 1 := by
    intro m
    induction m with
    | zero => intro c'; simp [Matrix.one_apply]
    | succ m ih =>
      intro c'
      simp_rw [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin 3, ∑ i : Fin 3, carryMat 3 i j * (carryMat 3 ^ m) j c' =
          (carryMat 3 ^ m) j c' := fun j => by
        rw [← Finset.sum_mul, carryMat_col_sum, one_mul]
      simp_rw [h1]
      exact ih c'
  have hstep2 : ∀ m : ℕ,
      (carryMat 3 ^ (m + 2)) 2 0 = (1 / 4 : ℚ) * (carryMat 3 ^ m) 2 0 + 1 / 4 := by
    intro m
    rw [add_comm m 2, pow_add, carryMat_exact_powers_3_5_7.1, add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hj : (Matrix.of (fun _ _ : Fin 3 => (1 : ℚ)) * carryMat 3 ^ m) 2 0 = 1 := by
      simp only [Matrix.mul_apply, Matrix.of_apply, one_mul]
      exact hcol m 0
    rw [hj, mul_one]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      have : (carryMat 3 ^ 0) 2 0 = 0 := by simp
      rw [this]; norm_num
    | 1 =>
      have : (carryMat 3 ^ 1) 2 0 = 0 := by norm_num [pow_one, carryMat, carryStep]
      rw [this]; norm_num
    | m + 2 =>
      rw [hstep2 m, ih m (by omega)]
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      rw [hdiv, pow_succ]; ring

/-- Exact closed-form `k`-step distribution starting from `c₀ = 1` under `carryMat 3`:
`(carryMat 3 ^ k) 1 0 = (1 - (-1/2)^k) / 3`, `(carryMat 3 ^ k) 1 1 = (1 + 2 * (-1/2)^k) / 3`,
`(carryMat 3 ^ k) 1 2 = (1 - (-1/2)^k) / 3`! -/
theorem carryMat_three_pow_row_one (k : ℕ) :
    (carryMat 3 ^ k) 1 0 = (1 - (-1 / 2 : ℚ) ^ k) / 3 ∧
    (carryMat 3 ^ k) 1 1 = (1 + 2 * (-1 / 2 : ℚ) ^ k) / 3 ∧
    (carryMat 3 ^ k) 1 2 = (1 - (-1 / 2 : ℚ) ^ k) / 3 := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · have : (carryMat 3 ^ 0) 1 0 = 0 := by simp
      rw [this]; norm_num
    · have : (carryMat 3 ^ 0) 1 1 = 1 := by simp
      rw [this]; norm_num
    · have : (carryMat 3 ^ 0) 1 2 = 0 := by simp
      rw [this]; norm_num
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2⟩
    have hc :
        carryMat 3 0 0 = 1 / 2 ∧ carryMat 3 0 1 = 1 / 2 ∧ carryMat 3 0 2 = 0 ∧
        carryMat 3 1 0 = 1 / 2 ∧ carryMat 3 1 1 = 0 ∧ carryMat 3 1 2 = 1 / 2 ∧
        carryMat 3 2 0 = 0 ∧ carryMat 3 2 1 = 1 / 2 ∧ carryMat 3 2 2 = 1 / 2 := by
      norm_num [carryMat, carryStep]
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2]; simp only [hc]; rw [pow_succ]; ring)

end UniversalPowerAndSpectralRigidity

/-!
## Part 3 — Exact Closed-Form Collatz Binary Popcount Drop (`-(1 - 4^{-⌊(L-1)/2⌋}) / 3 → -1/3`
## & `-1/6`)
-/

section ExactCollatzPopcountDrop

theorem popcount_two_pow_mul (k n : ℕ) :
    popcount (2 ^ k * n) = popcount n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, popcount_two_mul, ih]

theorem popcount_add_two_pow_mul {k r m : ℕ} (hr : r < 2 ^ k) :
    popcount (r + 2 ^ k * m) = popcount r + popcount m := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp [popcount_zero]
  | succ k ih =>
    have hdiv_lt : r / 2 < 2 ^ k := by rw [pow_succ'] at hr; omega
    have hsplit : r + 2 ^ (k + 1) * m = 2 * (r / 2 + 2 ^ k * m) + r % 2 := by
      rw [pow_succ', mul_assoc]; omega
    have hr_eq : r = 2 * (r / 2) + r % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · rw [hsplit, h0, add_zero, popcount_two_mul, ih hdiv_lt]
      conv_rhs => rw [hr_eq, h0, add_zero, popcount_two_mul]
    · rw [hsplit, h1, popcount_two_mul_add_one, ih hdiv_lt]
      conv_rhs => rw [hr_eq, h1, popcount_two_mul_add_one]
      omega

theorem popcount_stripTwos (n : ℕ) : popcount (stripTwos n) = popcount n := by
  have h := twoVal_mul_stripTwos n
  conv_rhs => rw [← h]
  rw [popcount_two_pow_mul]

/-- Exact popcount invariance under `syracuseStep` (`popcount (syracuseStep n) = popcount (3n + 1)`). -/
theorem popcount_syracuseStep (n : ℕ) :
    popcount (syracuseStep n) = popcount (3 * n + 1) :=
  popcount_stripTwos (3 * n + 1)

/-- Exact popcount invariance under `compStep` on odd inputs (`popcount (compStep n) = popcount (3n + 1)`)
and even inputs (`popcount (compStep n) = popcount n`). -/
theorem popcount_compStep_odd {n : ℕ} (ho : Odd n) :
    popcount (compStep n) = popcount (3 * n + 1) := by
  have hne : n % 2 ≠ 0 := by rcases ho with ⟨k, rfl⟩; omega
  unfold compStep
  simp only [hne, ↓reduceIte]
  have h2 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by rcases ho with ⟨k, rfl⟩; omega
  conv_rhs => rw [h2]
  rw [popcount_two_mul]

theorem popcount_compStep_even {n : ℕ} (he : Even n) :
    popcount (compStep n) = popcount n := by
  rcases he with ⟨k, rfl⟩
  have h0 : (k + k) % 2 = 0 := by omega
  unfold compStep
  simp only [h0, ↓reduceIte]
  have h2 : k + k = 2 * k := by omega
  rw [h2, Nat.mul_div_cancel_left k (by decide), popcount_two_mul]

/-- The set of odd natural numbers `< 2^L`. -/
def oddLt (L : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ L)).filter Odd

/-- Average binary popcount change of `3n + 1` (equivalently `compStep n` or `syracuseStep n`)
across all odd `n < 2^L`. -/
def oddPopcountDropAvg (L : ℕ) : ℚ :=
  (∑ n ∈ oddLt L, ((popcount (3 * n + 1) : ℚ) - (popcount n : ℚ))) / (2 : ℚ) ^ (L - 1)

/-- Average binary popcount change of `compStep n` across ALL `n < 2^L`. -/
def compPopcountDropAvg (L : ℕ) : ℚ :=
  (∑ n ∈ Finset.range (2 ^ L), ((popcount (compStep n) : ℚ) - (popcount n : ℚ))) / (2 : ℚ) ^ L

/-- Bijection identity: `X ↦ (3 * X + 2) % 2^k` permutes `Finset.range (2^k)`, so
`∑_{X < 2^k} popcount ((3 * X + 2) % 2^k) = ∑_{X < 2^k} popcount X`! -/
private lemma sum_popcount_affine_mod_two_pow (k : ℕ) :
    ∑ X ∈ Finset.range (2 ^ k), (popcount ((3 * X + 2) % 2 ^ k) : ℚ) =
      ∑ X ∈ Finset.range (2 ^ k), (popcount X : ℚ) := by
  have hinj : Set.InjOn (fun X => (3 * X + 2) % 2 ^ k) (Finset.range (2 ^ k) : Set ℕ) := by
    intro x hx y hy heq
    wlog hxy : x ≤ y generalizing x y
    · exact (this hy hx heq.symm (by omega)).symm
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    have hcop : Nat.Coprime (2 ^ k) 3 :=
      Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3)
    have hmod : 3 * x + 2 ≡ 3 * y + 2 [MOD 2 ^ k] := heq
    have hdvd : 2 ^ k ∣ (3 * y + 2) - (3 * x + 2) := (Nat.modEq_iff_dvd' (by omega)).mp hmod
    have hsub : (3 * y + 2) - (3 * x + 2) = 3 * (y - x) := by omega
    rw [hsub] at hdvd
    have hdvd' : 2 ^ k ∣ (y - x) := hcop.dvd_of_dvd_mul_left hdvd
    have hlt : y - x < 2 ^ k := by omega
    have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
    omega
  have hmaps : Set.MapsTo (fun X => (3 * X + 2) % 2 ^ k)
      (Finset.range (2 ^ k) : Set ℕ) (Finset.range (2 ^ k) : Set ℕ) := by
    intro X _
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt _ (Nat.two_pow_pos k)
  exact Finset.sum_nbij (fun X => (3 * X + 2) % 2 ^ k) hmaps hinj
    (Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl) (fun _ _ => rfl)

/-- **EXACT CLOSED-FORM ODD POPCOUNT DROP (`oddPopcountDropAvg_eq`)**:
for EVERY `L ≥ 1` (with ZERO approximation!),
`oddPopcountDropAvg L = -(1 - (1 / 4 : ℚ) ^ ((L - 1) / 2)) / 3`!
(Simultaneously holds for `3n + 1`, `compStep n`, and `syracuseStep n`!) -/
theorem oddPopcountDropAvg_eq {L : ℕ} (hL : 1 ≤ L) :
    oddPopcountDropAvg L = -(1 - (1 / 4 : ℚ) ^ ((L - 1) / 2)) / 3 := by
  unfold oddPopcountDropAvg
  set k := L - 1
  have hL_eq : L = k + 1 := by omega
  have hodd_sum :
      ∑ n ∈ oddLt L, ((popcount (3 * n + 1) : ℚ) - (popcount n : ℚ)) =
      ∑ X ∈ Finset.range (2 ^ k),
        ((popcount (3 * (2 * X + 1) + 1) : ℚ) - (popcount (2 * X + 1) : ℚ)) := by
    refine Finset.sum_nbij (fun n => n / 2) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [oddLt, Finset.mem_filter, Finset.mem_range] at hn ⊢
      rw [hL_eq, pow_succ'] at hn; omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, oddLt, Finset.mem_filter] at hn₁ hn₂
      rcases hn₁.2 with ⟨m₁, rfl⟩; rcases hn₂.2 with ⟨m₂, rfl⟩
      dsimp only at heq; omega
    · intro X hX
      simp only [Finset.mem_coe, Finset.mem_range] at hX
      refine ⟨2 * X + 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, oddLt, Finset.mem_filter, Finset.mem_range]
      exact ⟨by rw [hL_eq, pow_succ']; omega, ⟨X, rfl⟩⟩
    · intro n hn
      simp only [oddLt, Finset.mem_filter] at hn
      rcases hn.2 with ⟨m, rfl⟩
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
  rw [hodd_sum]
  have h2_pop : popcount 2 = 1 := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, popcount_two_mul, popcount_one]
  have hterm : ∀ X ∈ Finset.range (2 ^ k),
      ((popcount (3 * (2 * X + 1) + 1) : ℚ) - (popcount (2 * X + 1) : ℚ)) =
      ((popcount ((3 * X + 2) % 2 ^ k) : ℚ) - (popcount X : ℚ)) -
      (if (3 * X + 2) / 2 ^ k = 0 then (1 : ℚ) else 0) := by
    intro X hX
    rw [Finset.mem_range] at hX
    have hmul2 : 3 * (2 * X + 1) + 1 = 2 * (3 * X + 2) := by ring
    rw [hmul2, popcount_two_mul, popcount_two_mul_add_one]
    have hsplit : 3 * X + 2 = (3 * X + 2) % 2 ^ k + 2 ^ k * ((3 * X + 2) / 2 ^ k) := by
      have hdm := Nat.div_add_mod (3 * X + 2) (2 ^ k); omega
    conv_lhs => rw [hsplit]
    rw [popcount_add_two_pow_mul (Nat.mod_lt _ (Nat.two_pow_pos k))]
    have hc_lt : (3 * X + 2) / 2 ^ k < 3 :=
      Nat.div_lt_of_lt_mul (by omega : 3 * X + 2 < 2 ^ k * 3)
    have hlt3 : ∀ z : ℕ, z < 3 → z = 0 ∨ z = 1 ∨ z = 2 := by omega
    have hc_pop : (popcount ((3 * X + 2) / 2 ^ k) : ℚ) - 1 =
        -(if (3 * X + 2) / 2 ^ k = 0 then (1 : ℚ) else 0) := by
      rcases hlt3 _ hc_lt with h0 | h1 | h2
      · rw [h0, popcount_zero]; simp
      · rw [h1, popcount_one]; simp
      · rw [h2, h2_pop]; simp
    push_cast
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_popcount_affine_mod_two_pow k, sub_self, zero_sub]
  have hcount : ∑ X ∈ Finset.range (2 ^ k), (if (3 * X + 2) / 2 ^ k = 0 then (1 : ℚ) else 0) =
      (((Finset.range (2 ^ k)).filter fun X => (3 * X + 2) / 2 ^ k = 0).card : ℚ) := by
    rw [Finset.sum_boole]
  rw [hcount, neg_div]
  have hmarkov := carryMat_pow_apply 3 k 2 0
  have hclosed := carryMat_three_pow_entry_two_zero k
  rw [hclosed] at hmarkov
  have hval2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hval0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  rw [hval2, hval0] at hmarkov
  rw [← hmarkov]; ring

/-- Exact Syracuse specialization: `syracuseStep` has the IDENTICAL closed-form popcount drop! -/
theorem syracuse_oddPopcountDropAvg_eq {L : ℕ} (hL : 1 ≤ L) :
    (∑ n ∈ oddLt L, ((popcount (syracuseStep n) : ℚ) - (popcount n : ℚ))) / (2 : ℚ) ^ (L - 1) =
      -(1 - (1 / 4 : ℚ) ^ ((L - 1) / 2)) / 3 := by
  have hcongr : ∑ n ∈ oddLt L, ((popcount (syracuseStep n) : ℚ) - (popcount n : ℚ)) =
      ∑ n ∈ oddLt L, ((popcount (3 * n + 1) : ℚ) - (popcount n : ℚ)) :=
    Finset.sum_congr rfl fun n _ => by rw [popcount_syracuseStep]
  rw [hcongr]
  exact oddPopcountDropAvg_eq hL

/-- **EXACT CLOSED-FORM ALL-`n` COMPRESSED COLLATZ POPCOUNT DROP (`compPopcountDropAvg_eq`)**:
for EVERY `L ≥ 1`, `compPopcountDropAvg L = -(1 - (1 / 4 : ℚ) ^ ((L - 1) / 2)) / 6`! -/
theorem compPopcountDropAvg_eq {L : ℕ} (hL : 1 ≤ L) :
    compPopcountDropAvg L = -(1 - (1 / 4 : ℚ) ^ ((L - 1) / 2)) / 6 := by
  unfold compPopcountDropAvg
  set k := L - 1
  have hL_eq : L = k + 1 := by omega
  have hsum_eq :
      ∑ n ∈ Finset.range (2 ^ L), ((popcount (compStep n) : ℚ) - (popcount n : ℚ)) =
      ∑ n ∈ oddLt L, ((popcount (3 * n + 1) : ℚ) - (popcount n : ℚ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ L)) Odd]
    have hev_zero : ∑ n ∈ (Finset.range (2 ^ L)).filter (fun n => ¬ Odd n),
        ((popcount (compStep n) : ℚ) - (popcount n : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have he : Even n := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hn).2
      rw [popcount_compStep_even he, sub_self]
    rw [hev_zero, add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [popcount_compStep_odd (Finset.mem_filter.mp hn).2]
  rw [hsum_eq]
  have hodd := oddPopcountDropAvg_eq hL
  unfold oddPopcountDropAvg at hodd
  have hpow : (2 : ℚ) ^ L = 2 * (2 : ℚ) ^ (L - 1) := by rw [hL_eq, pow_succ']; rfl
  rw [hpow, ← div_div, div_right_comm, hodd]
  ring

/-- **Exact Asymptotic Popcount-Drop Limits (`tendsto_popcountDropAvg`)**:
- Odd inputs (`3n + 1` & `syracuseStep`): `oddPopcountDropAvg L → -1 / 3`;
- All inputs (`compStep`): `compPopcountDropAvg L → -1 / 6`! -/
theorem tendsto_popcountDropAvg :
    Filter.Tendsto (fun L => (oddPopcountDropAvg L : ℝ)) Filter.atTop (nhds (-1 / 3 : ℝ)) ∧
    Filter.Tendsto (fun L => (compPopcountDropAvg L : ℝ)) Filter.atTop (nhds (-1 / 6 : ℝ)) := by
  have hhalf_atTop : Filter.Tendsto (fun L : ℕ => (L - 1) / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b + 1, fun L hL => by omega⟩
  have hgeom : Filter.Tendsto (fun L : ℕ => (1 / 4 : ℝ) ^ ((L - 1) / 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hhalf_atTop
  have h1 : Filter.Tendsto (fun L : ℕ => -(1 - (1 / 4 : ℝ) ^ ((L - 1) / 2)) / 3)
      Filter.atTop (nhds (-1 / 3 : ℝ)) := by
    have ht := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hgeom).neg).div_const (3 : ℝ))
    simpa using ht
  have h2 : Filter.Tendsto (fun L : ℕ => -(1 - (1 / 4 : ℝ) ^ ((L - 1) / 2)) / 6)
      Filter.atTop (nhds (-1 / 6 : ℝ)) := by
    have ht := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hgeom).neg).div_const (6 : ℝ))
    simpa using ht
  constructor
  · refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    rw [oddPopcountDropAvg_eq hL]; push_cast; rfl
  · refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    rw [compPopcountDropAvg_eq hL]; push_cast; rfl

/-- Certified exact rational values of `oddPopcountDropAvg L` for `L = 1..10`:
`0, 0, -1/4, -1/4, -5/16, -5/16, -21/64, -21/64, -85/256, -85/256`! -/
theorem oddPopcountDropAvg_values_1_to_10 :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map oddPopcountDropAvg =
      [0, 0, -1 / 4, -1 / 4, -5 / 16, -5 / 16, -21 / 64, -21 / 64, -85 / 256, -85 / 256] := by
  simp only [List.map_cons, List.map_nil,
    oddPopcountDropAvg_eq (by decide : 1 ≤ 1),
    oddPopcountDropAvg_eq (by decide : 1 ≤ 2),
    oddPopcountDropAvg_eq (by decide : 1 ≤ 3),
    oddPopcountDropAvg_eq (by decide : 1 ≤ 4),
    oddPopcountDropAvg_eq (by decide : 1 ≤ 5),
    oddPopcountDropAvg_eq (by decide : 1 ≤ 6),
    oddPopcountDropAvg_eq (by decide : 1 ≤ 7),
    oddPopcountDropAvg_eq (by decide : 1 ≤ 8),
    oddPopcountDropAvg_eq (by decide : 1 ≤ 9),
    oddPopcountDropAvg_eq (by decide : 1 ≤ 10)]
  norm_num

end ExactCollatzPopcountDrop

/-!
## Part 4 — Exact Kummer Carry Identity, Sharp Bound `s_2(3n + 1) ≤ 2 s_2(n) - 1`,
## & Both Exact Extremal Families (`k → 1` Collapse vs `k → 2k - 1` Maximal Growth)
-/

section KummerCarryAndExtremalPopcount

/-- Fuel-bounded binary addition carry counter starting with incoming carry `cin ∈ {0, 1}`. -/
def binCarriesFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, cin, a, b =>
    let cout := (a % 2 + b % 2 + cin) / 2
    cout + binCarriesFuel k cout (a / 2) (b / 2)

/-- Exact total number of binary carries generated when adding `a + b` in base `2`. -/
def binCarries (a b : ℕ) : ℕ :=
  binCarriesFuel (a + b + 1) 0 a b

private lemma binCarriesFuel_kummer (k cin a b : ℕ) (hcin : cin ≤ 1) (hsum : a + b + cin < 2 ^ k) :
    popcount (a + b + cin) + binCarriesFuel k cin a b = popcount a + popcount b + cin := by
  induction k generalizing cin a b with
  | zero =>
    have h0 : a + b + cin = 0 := by omega
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : cin = 0 := by omega
    subst ha hb hc; simp [binCarriesFuel, popcount_zero]
  | succ k ih =>
    unfold binCarriesFuel
    set cout := (a % 2 + b % 2 + cin) / 2
    set s0 := (a % 2 + b % 2 + cin) % 2
    have hcout_le : cout ≤ 1 := by omega
    have hs0_le : s0 ≤ 1 := by omega
    have hbit : 2 * cout + s0 = a % 2 + b % 2 + cin := by omega
    have hdecomp : a + b + cin = 2 * (a / 2 + b / 2 + cout) + s0 := by omega
    have hlt' : a / 2 + b / 2 + cout < 2 ^ k := by rw [pow_succ'] at hsum; omega
    have hih := ih cout (a / 2) (b / 2) hcout_le hlt'
    have hpop_sum : popcount (a + b + cin) = popcount (a / 2 + b / 2 + cout) + s0 := by
      rw [hdecomp]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs0_le with hs | hs
      · rw [hs, add_zero, popcount_two_mul, add_zero]
      · rw [hs, popcount_two_mul_add_one]
    have hpop_a : popcount a = popcount (a / 2) + a % 2 := by
      have ha_eq : a = 2 * (a / 2) + a % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · conv_lhs => rw [ha_eq, h0, add_zero]
        rw [popcount_two_mul, h0, add_zero]
      · conv_lhs => rw [ha_eq, h1]
        rw [popcount_two_mul_add_one, h1]
    have hpop_b : popcount b = popcount (b / 2) + b % 2 := by
      have hb_eq : b = 2 * (b / 2) + b % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · conv_lhs => rw [hb_eq, h0, add_zero]
        rw [popcount_two_mul, h0, add_zero]
      · conv_lhs => rw [hb_eq, h1]
        rw [popcount_two_mul_add_one, h1]
    change popcount (a + b + cin) + (cout + binCarriesFuel k cout (a / 2) (b / 2)) =
      popcount a + popcount b + cin
    omega

/-- **Kummer's Binary Carry Theorem (`kummer_binCarries`)**:
for ALL `a, b : ℕ`, `popcount (a + b) + binCarries a b = popcount a + popcount b`! -/
theorem kummer_binCarries (a b : ℕ) :
    popcount (a + b) + binCarries a b = popcount a + popcount b := by
  have hlt : a + b + 0 < 2 ^ (a + b + 1) := by
    have h := Nat.lt_two_pow_self (n := a + b)
    rw [pow_succ']; omega
  have h := binCarriesFuel_kummer (a + b + 1) 0 a b (by decide) hlt
  simpa [binCarries] using h

/-- Alignment of `Collatz.Basic.twoVal` with Mathlib's `2`-adic valuation `multiplicity 2`. -/
theorem twoVal_eq_multiplicity {n : ℕ} (hn : 1 ≤ n) :
    twoVal n = multiplicity 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · rw [twoVal_even (by omega) hev]
      have h2 : n = 2 * (n / 2) := by omega
      conv_rhs => rw [h2]
      rw [Nat.multiplicity_mul (by decide : (2 : ℕ) ≠ 0) (by omega : n / 2 ≠ 0),
        Nat.Prime.multiplicity_self, ih (n / 2) (by omega) (by omega)]
      omega
    · rw [twoVal_odd hodd]
      have hndvd : ¬ 2 ∣ n := by omega
      exact (multiplicity_eq_zero_of_not_dvd hndvd).symm

/-- **Exact Increment–Valuation Identity (`popcount_succ_add_multiplicity`)**:
for ALL `n : ℕ`, `popcount (n + 1) + multiplicity 2 (n + 1) = popcount n + 1`! -/
theorem popcount_succ_add_multiplicity (n : ℕ) :
    popcount (n + 1) + multiplicity 2 (n + 1) = popcount n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hndvd : ¬ 2 ∣ (m + m + 1) := by omega
      have hval : multiplicity 2 (m + m + 1) = 0 := multiplicity_eq_zero_of_not_dvd hndvd
      rw [hval, add_zero, show m + m = 2 * m by omega, popcount_two_mul_add_one, popcount_two_mul]
    · have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      have hval : multiplicity 2 (2 * (m + 1)) = 1 + multiplicity 2 (m + 1) := by
        rw [Nat.multiplicity_mul (by decide : (2 : ℕ) ≠ 0) (Nat.succ_ne_zero m),
          Nat.Prime.multiplicity_self]
      rw [h2, hval, popcount_two_mul, popcount_two_mul_add_one]
      have hih := ih m (by omega)
      omega

/-- **Exact Collatz Kummer Carry Identity (`collatz_kummer_popcount_identity`)**:
for EVERY `n : ℕ`:
`popcount (3 * n + 1) + multiplicity 2 (n + 1) + binCarries (2 * n) (n + 1) = 2 * popcount n + 1`! -/
theorem collatz_kummer_popcount_identity (n : ℕ) :
    popcount (3 * n + 1) + multiplicity 2 (n + 1) + binCarries (2 * n) (n + 1) =
      2 * popcount n + 1 := by
  have hk := kummer_binCarries (2 * n) (n + 1)
  have h3 : 2 * n + (n + 1) = 3 * n + 1 := by omega
  rw [h3, popcount_two_mul] at hk
  have hs := popcount_succ_add_multiplicity n
  omega

/-- **SHARP UNIVERSAL ODD UPPER BOUND (`popcount_three_mul_add_one_le`)**:
for EVERY odd `n ≥ 1`, `2 ≤ multiplicity 2 (n + 1) + binCarries (2 * n) (n + 1)`, hence
`popcount (3 * n + 1) + 1 ≤ 2 * popcount n` (equivalently `popcount (3 * n + 1) ≤ 2 * popcount n - 1`,
NEVER reaching `2 * popcount n`!)! -/
theorem popcount_three_mul_add_one_le {n : ℕ} (ho : Odd n) :
    2 ≤ multiplicity 2 (n + 1) + binCarries (2 * n) (n + 1) ∧
    popcount (3 * n + 1) + 1 ≤ 2 * popcount n ∧
    popcount (3 * n + 1) ≤ 2 * popcount n - 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn_pos : 1 ≤ n := by rcases ho with ⟨m, rfl⟩; omega
  have hge2 : 2 ≤ multiplicity 2 (n + 1) + binCarries (2 * n) (n + 1) := by
    have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by rcases ho with ⟨m, rfl⟩; omega
    rcases hmod4 with h1 | h3
    · have hv1 : 1 ≤ multiplicity 2 (n + 1) := by
        have h2 : 2 ∣ (n + 1) := by omega
        exact one_le_multiplicity_of_dvd (Nat.succ_ne_zero n) h2
      have hc1 : 1 ≤ binCarries (2 * n) (n + 1) := by
        unfold binCarries
        have hfuel : 2 * n + (n + 1) + 1 = (2 * n + n) + 2 := by omega
        rw [hfuel]
        simp only [binCarriesFuel]
        have ha0 : (2 * n) % 2 = 0 := by omega
        have hb0 : (n + 1) % 2 = 0 := by omega
        have ha1 : (2 * n / 2) % 2 = 1 := by omega
        have hb1 : ((n + 1) / 2) % 2 = 1 := by omega
        simp only [ha0, hb0, add_zero, Nat.zero_div, ha1, hb1]
        omega
      omega
    · have h4 : 2 ^ 2 ∣ (n + 1) := by omega
      have hv2 : 2 ≤ multiplicity 2 (n + 1) :=
        (multiplicity_dvd_iff_le (Nat.succ_ne_zero n)).mp h4
      omega
  have hid := collatz_kummer_popcount_identity n
  exact ⟨hge2, by omega, by omega⟩

/-! ### Exact Sharp Extremal Families: Arbitrary Collapse (`k → 1`) & Maximal Growth (`k → 2k - 1`) -/

/-- Extremal popcount-collapse family: `collapseNum k := (4^k - 1) / 3` (`k ≥ 1`, equals `altNum k`),
with `popcount (collapseNum k) = k` and `popcount (3 * collapseNum k + 1) = 1`! -/
def collapseNum (k : ℕ) : ℕ :=
  (4 ^ k - 1) / 3

theorem collapseNum_eq_altNum (k : ℕ) : collapseNum k = altNum k :=
  (altNum_eq_div_three k).symm

/-- **Arbitrary Popcount Collapse (`k → 1`)**: for EVERY `k ≥ 1`, `collapseNum k` is odd with
`3 * collapseNum k + 1 = 4 ^ k`, `popcount (collapseNum k) = k`, and
`popcount (3 * collapseNum k + 1) = 1`! -/
theorem collapseNum_properties {k : ℕ} (hk : 1 ≤ k) :
    Odd (collapseNum k) ∧
    3 * collapseNum k + 1 = 4 ^ k ∧
    popcount (collapseNum k) = k ∧
    popcount (3 * collapseNum k + 1) = 1 := by
  rw [collapseNum_eq_altNum]
  have h3 := three_mul_altNum_add_one k
  have hcol := altNum_popcount_collapse k
  have hodd : Odd (altNum k) := by
    have h4 : 4 ^ k % 2 = 0 := by
      have : 4 ^ k = 4 * 4 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega
    rw [Nat.odd_iff]; omega
  exact ⟨hodd, h3, hcol.1, hcol.2.1⟩

/-- Extremal maximal-popcount-increase family: `maxGrowNum k := (2^(2*k + 1) - 5) / 3` (`k ≥ 1`:
`1, 9, 41, 169, 681, 2729, ...`), achieving `popcount: k → 2k - 1` inside `2k` bits! -/
def maxGrowNum (k : ℕ) : ℕ :=
  (2 ^ (2 * k + 1) - 5) / 3

theorem three_mul_maxGrowNum_add_one {k : ℕ} (hk : 1 ≤ k) :
    3 * maxGrowNum k + 1 = 2 ^ (2 * k + 1) - 4 := by
  have hdvd : 3 ∣ (2 ^ (2 * k + 1) - 5) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hge5 : 5 ≤ 2 ^ (2 * k + 1) := by
        have h1 : 2 ^ 3 ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hstep : 2 ^ (2 * (k + 1) + 1) - 5 = 4 * (2 ^ (2 * k + 1) - 5) + 15 := by
        have hp : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
        omega
      rw [hstep]
      exact dvd_add (dvd_mul_of_dvd_right ih 4) (by decide)
  have hge5 : 5 ≤ 2 ^ (2 * k + 1) := by
    have h1 : 2 ^ 3 ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  unfold maxGrowNum
  have hmul : 3 * ((2 ^ (2 * k + 1) - 5) / 3) = 2 ^ (2 * k + 1) - 5 := Nat.mul_div_cancel' hdvd
  omega

/-- **Maximal Popcount Growth Family (`k → 2k - 1`)**: for EVERY `k ≥ 1`, `maxGrowNum k` is odd,
`< 2 ^ (2 * k)`, has `popcount (maxGrowNum k) = k`, and has
`popcount (3 * maxGrowNum k + 1) = 2 * k - 1`! -/
theorem maxGrowNum_properties {k : ℕ} (hk : 1 ≤ k) :
    Odd (maxGrowNum k) ∧
    maxGrowNum k < 2 ^ (2 * k) ∧
    popcount (maxGrowNum k) = k ∧
    popcount (3 * maxGrowNum k + 1) = 2 * k - 1 := by
  have h3 := three_mul_maxGrowNum_add_one hk
  have hlt : maxGrowNum k < 2 ^ (2 * k) := by
    have hp : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ']
    omega
  have hodd : Odd (maxGrowNum k) := by
    have hev : 2 ^ (2 * k + 1) % 2 = 0 := by rw [pow_succ']; omega
    have hge4 : 4 ≤ 2 ^ (2 * k + 1) := by
      have : 2 ^ 3 ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.odd_iff]; omega
  have hpop_out : popcount (3 * maxGrowNum k + 1) = 2 * k - 1 := by
    rw [h3]
    have h4 : 2 ^ (2 * k + 1) - 4 = 2 ^ 2 * (2 ^ (2 * k - 1) - 1) := by
      have hp : 2 ^ (2 * k + 1) = 2 ^ 2 * 2 ^ (2 * k - 1) := by
        rw [← pow_add, show 2 + (2 * k - 1) = 2 * k + 1 by omega]
      rw [hp, Nat.mul_sub_left_distrib, mul_one]; norm_num
    rw [h4, popcount_two_pow_mul, popcount_mersenne]
  have hpop_in : popcount (maxGrowNum k) = k := by
    clear h3 hlt hodd hpop_out
    induction k, hk using Nat.le_induction with
    | base =>
      have : maxGrowNum 1 = 1 := by decide
      rw [this, popcount_one]
    | succ k hk ih =>
      have hrec : maxGrowNum (k + 1) = maxGrowNum k + 2 ^ (2 * k + 1) * 1 := by
        have h3k := three_mul_maxGrowNum_add_one hk
        have h3k1 := three_mul_maxGrowNum_add_one (by omega : 1 ≤ k + 1)
        have hp : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
        have hge4 : 4 ≤ 2 ^ (2 * k + 1) := by
          have : 2 ^ 3 ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      have hlt_k : maxGrowNum k < 2 ^ (2 * k + 1) := by
        have h3k := three_mul_maxGrowNum_add_one hk
        omega
      rw [hrec, popcount_add_two_pow_mul hlt_k, ih, popcount_one]
  exact ⟨hodd, hlt, hpop_in, hpop_out⟩

/-- Helper: `popcount x ≤ K` for `x < 2 ^ K`, with equality iff `x = 2 ^ K - 1`! -/
private lemma popcount_le_and_eq_iff {x K : ℕ} (hx : x < 2 ^ K) :
    popcount x ≤ K ∧ (popcount x = K ↔ x = 2 ^ K - 1) := by
  induction K generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp [popcount_zero]
  | succ K ih =>
    have hdiv_lt : x / 2 < 2 ^ K := by rw [pow_succ'] at hx; omega
    have ⟨hle, heq_iff⟩ := ih hdiv_lt
    have hx_eq : x = 2 * (x / 2) + x % 2 := by omega
    have hpop : popcount x = popcount (x / 2) + x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · conv_lhs => rw [hx_eq, h0, add_zero]
        rw [popcount_two_mul, h0, add_zero]
      · conv_lhs => rw [hx_eq, h1]
        rw [popcount_two_mul_add_one, h1]
    have hmod_le : x % 2 ≤ 1 := by omega
    refine ⟨by omega, ?_⟩
    constructor
    · intro hK1
      have hm1 : x % 2 = 1 := by omega
      have hpK : popcount (x / 2) = K := by omega
      have hdiv_eq : x / 2 = 2 ^ K - 1 := heq_iff.mp hpK
      have hge1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      rw [pow_succ']; omega
    · intro hval
      rw [hval, popcount_mersenne]

/-- **EXACT SHARP `L`-BIT MAXIMAL POPCOUNT INCREASE THEOREM (`collatz_popcount_max_increase`)**:
for EVERY `L ≥ 2`:
1. EVERY odd `n < 2 ^ L` satisfies `(popcount (3 * n + 1) : ℤ) - popcount n ≤ (L / 2 : ℤ) - 1`;
2. This bound is **EXACTLY ATTAINED** by the odd witness `n = maxGrowNum (L / 2) < 2 ^ L`! -/
theorem collatz_popcount_max_increase {L : ℕ} (hL : 2 ≤ L) :
    (∀ n < 2 ^ L, Odd n → (popcount (3 * n + 1) : ℤ) - (popcount n : ℤ) ≤ ((L / 2 : ℕ) : ℤ) - 1) ∧
    (∃ n < 2 ^ L, Odd n ∧ (popcount (3 * n + 1) : ℤ) - (popcount n : ℤ) = ((L / 2 : ℕ) : ℤ) - 1) := by
  constructor
  · intro n hn ho
    have hA := (popcount_three_mul_add_one_le ho).2.1
    -- Bound B: `popcount (3 * n + 1) ≤ L` (with exact equality characterization!)
    set m := 3 * n + 1
    have hm_even : m % 2 = 0 := by rcases ho with ⟨k, rfl⟩; omega
    have hm_lt : m < 3 * 2 ^ L := by omega
    have hm_split : m = m % 2 ^ L + 2 ^ L * (m / 2 ^ L) := by
      rw [add_comm]; exact (Nat.div_add_mod m (2 ^ L)).symm
    have hpop_m : popcount m = popcount (m % 2 ^ L) + popcount (m / 2 ^ L) := by
      conv_lhs => rw [hm_split]
      exact popcount_add_two_pow_mul (Nat.mod_lt _ (Nat.two_pow_pos L))
    have hrem_even : (m % 2 ^ L) % 2 = 0 := by
      have h2dvd : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
      have hmod2 : (m % 2 ^ L) % 2 = m % 2 := Nat.mod_mod_of_dvd m h2dvd
      omega
    have hrem_pop : popcount (m % 2 ^ L) = popcount ((m % 2 ^ L) / 2) := by
      have h2 : m % 2 ^ L = 2 * ((m % 2 ^ L) / 2) := by omega
      conv_lhs => rw [h2]
      exact popcount_two_mul _
    have hrem_lt : (m % 2 ^ L) / 2 < 2 ^ (L - 1) := by
      have hlt := Nat.mod_lt m (Nat.two_pow_pos L)
      have hp : 2 ^ L = 2 * 2 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
      omega
    have ⟨hrem_le, hrem_eq_iff⟩ := popcount_le_and_eq_iff hrem_lt
    have hquot_lt : m / 2 ^ L < 3 := Nat.div_lt_of_lt_mul (by omega : m < 2 ^ L * 3)
    have hlt3 : ∀ z : ℕ, z < 3 → z = 0 ∨ z = 1 ∨ z = 2 := by omega
    have h2_pop : popcount 2 = 1 := by
      rw [show (2 : ℕ) = 2 * 1 by rfl, popcount_two_mul, popcount_one]
    have hquot_le : popcount (m / 2 ^ L) ≤ 1 := by
      rcases hlt3 _ hquot_lt with h0 | h1 | h2
      · rw [h0, popcount_zero]; decide
      · rw [h1, popcount_one]
      · rw [h2, h2_pop]
    have hB : popcount m ≤ L := by omega
    rcases Nat.even_or_odd L with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · -- `L = 2 * k`: `2 * Δ ≤ L - 1 = 2k - 1 ⇒ Δ ≤ k - 1`!
      have : (k + k) / 2 = k := by omega
      rw [this]; omega
    · -- `L = 2 * k + 1` (`k ≥ 1`): `Δ = k` would force BOTH A and B tight, impossible!
      have hk1 : 1 ≤ k := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      by_contra hgt
      have htight_pop_n : popcount n = k + 1 := by omega
      have htight_pop_m : popcount m = 2 * k + 1 := by omega
      have hrem_tight : popcount ((m % 2 ^ (2 * k + 1)) / 2) = 2 * k := by omega
      have hquot_tight : popcount (m / 2 ^ (2 * k + 1)) = 1 := by omega
      have hrem_half : (m % 2 ^ (2 * k + 1)) / 2 = 2 ^ (2 * k) - 1 := by
        have := hrem_eq_iff.mp (by simpa using hrem_tight)
        simpa using this
      have hrem_val : m % 2 ^ (2 * k + 1) = 2 ^ (2 * k + 1) - 2 := by
        have hp : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ']
        have hge1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
        omega
      have hquot_val : m / 2 ^ (2 * k + 1) = 1 ∨ m / 2 ^ (2 * k + 1) = 2 := by
        rcases hlt3 _ hquot_lt with h0 | h1 | h2
        · rw [h0, popcount_zero] at hquot_tight; omega
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hquot_val with hq1 | hq2
      · -- Case `m / 2^(2k+1) = 1`: `m = 2^(2k+2) - 2 ≡ 2 (mod 3)`, contradicting `m = 3n + 1`!
        have hm_val : 3 * n + 1 = 2 ^ (2 * k + 2) - 2 := by
          have hp : 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := by
            rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ']
          have hge2 : 2 ≤ 2 ^ (2 * k + 1) := by
            have : 2 ^ 1 ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          change m = 2 ^ (2 * k + 2) - 2
          rw [hm_split, hrem_val, hq1, mul_one, hp, ← Nat.sub_add_comm hge2]
          congr 1; ring
        have h4mod3 : 2 ^ (2 * k + 2) % 3 = 1 := by
          have h4 : 2 ^ (2 * k + 2) = 4 ^ (k + 1) := by
            rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
          rw [h4, Nat.pow_mod]; norm_num
        have hge2 : 2 ≤ 2 ^ (2 * k + 2) := by
          have : 2 ^ 2 ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      · -- Case `m / 2^(2k+1) = 2`: `m = 3 * 2^(2k+1) - 2 ⇒ n = 2^(2k+1) - 1 ⇒ popcount n = 2k+1 ≠ k+1`!
        have hn_val : n = 2 ^ (2 * k + 1) - 1 := by
          have hge2 : 2 ≤ 2 ^ (2 * k + 1) := by
            have : 2 ^ 1 ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hm_val : 3 * n + 1 = 3 * 2 ^ (2 * k + 1) - 2 := by
            change m = 3 * 2 ^ (2 * k + 1) - 2
            rw [hm_split, hrem_val, hq2, ← Nat.sub_add_comm hge2]
            congr 1; ring
          omega
        rw [hn_val, popcount_mersenne] at htight_pop_n
        omega
  · have hk : 1 ≤ L / 2 := by omega
    have ⟨hodd, hlt, hpin, hpout⟩ := maxGrowNum_properties hk
    refine ⟨maxGrowNum (L / 2), ?_, hodd, ?_⟩
    · exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [hpin, hpout]; omega

end KummerCarryAndExtremalPopcount

/-!
## Part 5 — Master Capstone Theorem
-/

section CarryMarkovMasterCapstone

/-- **Master Capstone Theorem (`collatz_carry_markov_and_popcount_master`)**:
Unites all four pillars of the Diaconis–Fulman Binary Carry Markov Chain & Exact Collatz
Binary Popcount theory:
1. **Exact `q`-State Transducer, Doubly Stochasticity, & Symmetry Classification**:
   exact `L`-bit transducer reconstruction for all `q, L`, universal row/column sum `= 1`,
   and `(carryMat q).transpose = carryMat q ↔ q = 3` across all odd `q ≥ 3`;
2. **Universal Exact Power Theorem & Exact `|λ| = 1/2` Spectral Rigidity**:
   `carryMat q ^ d = (1 / 2^d) • I + ((1 - 1 / 2^d) / q) • J` whenever `q ∣ (2^d - 1)`,
   explicit `q = 3, 5, 7` laws, exact `‖λ‖ = 1/2` for EVERY nontrivial eigenvalue of EVERY odd
   `q ≥ 3`, and Collatz `q = 3` `L^2` contraction `(1/4)^k` on `1^⊥`;
3. **Exact Closed-Form Collatz Binary Popcount Drop**:
   for ALL `L ≥ 1`, `oddPopcountDropAvg L = -(1 - (1/4)^((L-1)/2)) / 3 → -1/3` (matching
   `syracuseStep` identically!) and `compPopcountDropAvg L = -(1 - (1/4)^((L-1)/2)) / 6 → -1/6`;
4. **Exact Kummer Carry Identity, Sharp Bound `s_2(3n + 1) ≤ 2 s_2(n) - 1`, & Both Exact Extremal
   Families**:
   `popcount (3n + 1) + padicValNat 2 (n + 1) + binCarries (2n) (n + 1) = 2 * popcount n + 1`,
   universal odd bound `popcount (3n + 1) ≤ 2 * popcount n - 1`, arbitrary `k → 1` collapse via
   `collapseNum k = (4^k - 1)/3`, and exact sharp `L`-bit maximal increase `L / 2 - 1` attained
   by `maxGrowNum (L / 2) = (2^(2*(L/2)+1) - 5)/3`! -/
theorem collatz_carry_markov_and_popcount_master :
    -- (1) Transducer correctness, universal doubly stochasticity, & symmetry classification
    ((∀ q L c n : ℕ, n < 2 ^ L → c < q →
        (carryRun q L c n).1 = (q * n + c) / 2 ^ L ∧
        (carryRun q L c n).2 = (q * n + c) % 2 ^ L ∧
        (carryRun q L c n).1 < q) ∧
     (∀ (q : ℕ) (c : Fin q), ∑ c' : Fin q, carryMat q c c' = 1 ∧
        ∑ c' : Fin q, carryMat q c' c = 1) ∧
     (∀ q : ℕ, 3 ≤ q → Odd q → ((carryMat q).transpose = carryMat q ↔ q = 3))) ∧
    -- (2) Universal exact power theorem & universal exact |λ| = 1/2 spectral rigidity
    ((∀ q d : ℕ, 0 < q → 1 ≤ d → q ∣ (2 ^ d - 1) →
        carryMat q ^ d =
          (1 / (2 : ℚ) ^ d) • (1 : Matrix (Fin q) (Fin q) ℚ) +
          ((1 - 1 / (2 : ℚ) ^ d) / (q : ℚ)) • Matrix.of (fun _ _ => (1 : ℚ))) ∧
     (∀ (q : ℕ), 3 ≤ q → Odd q → ∀ (lam : ℂ) (v : Fin q → ℂ),
        v ≠ 0 → ∑ i : Fin q, v i = 0 →
        ((carryMat q).map (algebraMap ℚ ℂ)) *ᵥ v = lam • v → ‖lam‖ = (1 / 2 : ℝ))) ∧
    -- (3) Exact closed-form -1/3 and -1/6 binary popcount drop & limits
    ((∀ L : ℕ, 1 ≤ L →
        oddPopcountDropAvg L = -(1 - (1 / 4 : ℚ) ^ ((L - 1) / 2)) / 3 ∧
        compPopcountDropAvg L = -(1 - (1 / 4 : ℚ) ^ ((L - 1) / 2)) / 6) ∧
     (Filter.Tendsto (fun L => (oddPopcountDropAvg L : ℝ)) Filter.atTop (nhds (-1 / 3 : ℝ)) ∧
      Filter.Tendsto (fun L => (compPopcountDropAvg L : ℝ)) Filter.atTop (nhds (-1 / 6 : ℝ)))) ∧
    -- (4) Kummer identity, sharp universal odd bound, k → 1 collapse, & sharp L/2 - 1 max increase
    ((∀ n : ℕ, popcount (3 * n + 1) + multiplicity 2 (n + 1) + binCarries (2 * n) (n + 1) =
        2 * popcount n + 1) ∧
     (∀ n : ℕ, Odd n → popcount (3 * n + 1) ≤ 2 * popcount n - 1) ∧
     (∀ k : ℕ, 1 ≤ k → popcount (collapseNum k) = k ∧ popcount (3 * collapseNum k + 1) = 1) ∧
     (∀ L : ℕ, 2 ≤ L →
        (∀ n < 2 ^ L, Odd n →
          (popcount (3 * n + 1) : ℤ) - (popcount n : ℤ) ≤ ((L / 2 : ℕ) : ℤ) - 1) ∧
        (∃ n < 2 ^ L, Odd n ∧
          (popcount (3 * n + 1) : ℤ) - (popcount n : ℤ) = ((L / 2 : ℕ) : ℤ) - 1))) :=
  ⟨⟨fun _ _ _ _ hn hc =>
      let h := carryRun_correct_of_lt hn hc
      ⟨h.1, h.2.1, h.2.2.1⟩,
    fun q c => ⟨carryMat_row_sum q c, carryMat_col_sum q c⟩,
    fun _ hq3 hodd => carryMat_transpose_eq_iff hq3 hodd⟩,
   ⟨fun _ _ hq hd hdvd => carryMat_pow_eq_rankOne hq hd hdvd,
    fun _ hq3 hodd lam v hv0 hmean heig =>
      (carryMat_nontrivial_eigenvalue_norm hq3 hodd lam v hv0 hmean heig).2⟩,
   ⟨fun _ hL => ⟨oddPopcountDropAvg_eq hL, compPopcountDropAvg_eq hL⟩,
    tendsto_popcountDropAvg⟩,
   ⟨collatz_kummer_popcount_identity,
    fun _ ho => (popcount_three_mul_add_one_le ho).2.2,
    fun _ hk => ⟨(collapseNum_properties hk).2.2.1, (collapseNum_properties hk).2.2.2⟩,
    fun _ hL => collatz_popcount_max_increase hL⟩⟩

end CarryMarkovMasterCapstone

end

