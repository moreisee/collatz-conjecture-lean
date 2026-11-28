module

public import Collatz.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Non-Commutative Hurwitz & Lipschitz Quaternion Collatz Dynamics (`π = 1 + i`)

This module extends our algebraic-number-theoretic Collatz program (`Collatz.QuadraticIntegerCollatz`,
`Collatz.RealQuadraticCollatz`) into the **non-commutative** quaternion setting, formalizing
unconditionally:

1. **Part 1 — Exact Hurwitz (`ℍ_H`) & Lipschitz (`ℍ_L`) Quaternion Rings, `24` Units, &
   Norm-Parity / Residue-Field Dichotomy**:
   - Exact `ℤ`-basis representation `Hurwitz` (`a + b·i + c·j + d·ω`, `ω = (1 + i + j + k)/2`)
     with zero side-condition invariant, full non-commutative `Ring Hurwitz` instance, anti-homomorphic
     conjugation `conj`, multiplicative integer/natural norm `normZ` / `norm`, exact pure-integer
     Cauchy–Schwarz inequality, exact `24`-element Hurwitz unit group vs `8`-element Lipschitz unit group.
   - **Lipschitz vs Hurwitz Dichotomy (`π = 1 + i`, `N(π) = 2`)**:
     * In Lipschitz `ℍ_L = ℤ[i, j, k]`: `(1 + i) ∣_L q ↔ (1 + i) ∣_R q ↔ Even(x + y) ∧ Even(z + w)`,
       yet `1 + j ∈ ℍ_L` has even norm `2` while NEITHER its left nor right `(1 + i)`-quotient lies
       in `ℍ_L`, those two Hurwitz quotients are DISTINCT (`(1 - i + j - k)/2 ≠ (1 - i + j + k)/2`),
       and `(1 + j)^2 = 2j ∈ P_2^L` witnesses a nonzero nilpotent in `ℍ_L / P_2^L ≅ 𝔽_2[ε]/(ε^2)`.
     * In Hurwitz `ℍ_H = ℤ[i, j, k, ω]`: `(∃ r, π * r = q) ↔ (∃ r, r * π = q) ↔ Even (norm q)`,
       and `ℍ_H / P_2 ≅ 𝔽_4` is a genuine finite field with canonical unit-or-zero coset
       representatives `{0, 1, ω, ω^2}` (all 3 nonzero representatives have norm `1`).

2. **Part 2 — Non-Commutative Left & Right Hurwitz Collatz Maps `T_{u, L}` / `T_{u, R}` &
   Universal `(1 + i)`-Adic `𝔽_4`-Shift Bijection**:
   - Exact two-sided ideal tower `P_2^k = π^k ℍ_H = ℍ_H π^k = {q : 2^k ∣ norm q}` for EVERY `k : ℕ`.
   - Left and right Collatz maps `hurwitzStepL u` and `hurwitzStepR u` for any odd-norm multiplier `u`.
   - **Universal Non-Commutative `(1 + i)`-Adic `𝔽_4`-Shift Bijection**: for EVERY `k : ℕ` and
     EVERY `u` with `Odd (norm u)`, the `k`-step `𝔽_4`-digit vector maps on `ℍ_H / P_2^k`
     (`4^k` canonical cosets) are exact **BIJECTIONS** for BOTH `T_{u, L}` and `T_{u, R}`!

3. **Part 3 — Unconditional Infinite-Ring Global Contraction (`N(q) ≤ 5`, `313`-Point Ball) for
   ALL `24` Hurwitz Units**:
   - Pure-integer Cauchy–Schwarz Lyapunov contraction: for EVERY Hurwitz unit `u` (`norm u = 1`)
     and EVERY `q : Hurwitz` with `norm q ≥ 6`, `norm (T_{u, L} q) < norm q` and
     `norm (T_{u, R} q) < norm q`.
   - Complete enumeration of the exact `313`-element Lyapunov ball `hurwitzBox5List` and
     unconditional global finite-time entry into `{q | norm q ≤ 5}` for EVERY `q ∈ ℍ_H`.

4. **Part 4 — The Stark Non-Commutative Left-vs-Right Global Phase Split at `u = j`
   (`{0}` vs `[1, 4, 4]`), Central/`ω` Profiles, & Expansive `u = 3` Contrast**:
   - **Central `u = 1` & Order-`6` Unit `u = ω`**: BOTH `T_L` and `T_R` converge globally for all
     `q ∈ ℍ_H` to exactly `4` norm-`≤ 1` fixed points (cycle profile `[1, 1, 1, 1]`).
   - **Stark Non-Commutative Left-vs-Right Phase Split at `u = j`**:
     * `T_{j, L}` converges GLOBALLY for EVERY `q ∈ ℍ_H` to the **UNIQUE fixed point `{0}`**!
     * `T_{j, R}` splits GLOBALLY for EVERY `q ∈ ℍ_H` into **EXACTLY THREE DISJOINT CYCLES
       (`[1, 4, 4]`)**: `{0}` plus TWO explicit norm-`1` unit `4`-cycles!
     * **Unconditional Non-Conjugacy**: NO bijection `φ : Hurwitz ≃ Hurwitz` can conjugate
       `T_{j, L}` to `T_{j, R}` (`1` periodic point vs `9` periodic points)!
   - **Expansive `u = 3` Contrast**: exact `𝔽_4`-adic norm Lyapunov exponent
     `(1/4) log(1/2) + (3/4) log(9/2) = (1/4) log(729/16) > 0`, unconditional odd-step norm
     doubling `2 * norm q ≤ norm (T_{3, L/R} q)`, and power-saving `𝔽_4`-adic exponential norm
     growth `2^(k/5) * norm q ≤ norm (T_{3, L/R}^[k] q)` on density `≥ 1 - (3125/4096)^(k/5)`!

5. **Part 5 — Master Capstone**: `hurwitz_quaternion_collatz_master`.
-/

@[expose] public section

/-!
## Part 1 — Exact Hurwitz (`ℍ_H`) & Lipschitz (`ℍ_L`) Quaternion Rings, `24` Units, & Dichotomy
-/

section HurwitzRingAndDichotomy

/-- A **Hurwitz quaternion** in the exact `ℤ`-basis `{1, i, j, ω}` where
`ω = (1 + i + j + k) / 2`: `⟨a, b, c, d⟩` represents `a + b·i + c·j + d·ω`, equivalently
`((2a + d) + (2b + d)·i + (2c + d)·j + d·k) / 2`. Zero side-condition invariant! -/
@[ext]
structure Hurwitz where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace Hurwitz

/-- Basis imaginary unit `i`. -/
def hI : Hurwitz := ⟨0, 1, 0, 0⟩

/-- Basis imaginary unit `j`. -/
def hJ : Hurwitz := ⟨0, 0, 1, 0⟩

/-- Half-integer Hurwitz generator `ω = (1 + i + j + k) / 2`. -/
def hOmega : Hurwitz := ⟨0, 0, 0, 1⟩

/-- Basis imaginary unit `k = i · j = -1 - i - j + 2ω`. -/
def hK : Hurwitz := ⟨-1, -1, -1, 2⟩

/-- `ω^2 = (-1 + i + j + k) / 2 = -1 + ω`. -/
def hOmegaSq : Hurwitz := ⟨-1, 0, 0, 1⟩

/-- The canonical norm-`2` prime `π = 1 + i`. -/
def hPi : Hurwitz := ⟨1, 1, 0, 0⟩

/-- Conjugate norm-`2` prime `π̄ = 1 - i`. -/
def hPiConj : Hurwitz := ⟨1, -1, 0, 0⟩

/-- Expansive central integer multiplier `3`. -/
def hThree : Hurwitz := ⟨3, 0, 0, 0⟩

instance : Zero Hurwitz := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Hurwitz := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Hurwitz := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩⟩
instance : Neg Hurwitz := ⟨fun p => ⟨-p.a, -p.b, -p.c, -p.d⟩⟩
instance : Sub Hurwitz := ⟨fun p q => ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d⟩⟩
instance : NatCast Hurwitz := ⟨fun n => ⟨(n : ℤ), 0, 0, 0⟩⟩
instance : IntCast Hurwitz := ⟨fun n => ⟨n, 0, 0, 0⟩⟩

/-- Exact non-commutative quaternion multiplication in the `ℤ`-basis `{1, i, j, ω}`. -/
def mulImpl (p q : Hurwitz) : Hurwitz :=
  ⟨p.a * q.a - p.b * q.b - p.b * q.c - p.b * q.d + p.c * q.b - p.c * q.c - p.d * q.c - p.d * q.d,
   p.a * q.b + p.b * q.a - p.b * q.c + p.c * q.b + p.c * q.d + p.d * q.b - p.d * q.c,
   p.a * q.c - p.b * q.c - p.b * q.d + p.c * q.a + p.c * q.b + p.c * q.d + p.d * q.b,
   p.a * q.d + 2 * p.b * q.c + p.b * q.d - 2 * p.c * q.b - p.c * q.d +
     p.d * q.a - p.d * q.b + p.d * q.c + p.d * q.d⟩

instance : Mul Hurwitz := ⟨mulImpl⟩

@[simp] theorem zero_a : (0 : Hurwitz).a = 0 := rfl
@[simp] theorem zero_b : (0 : Hurwitz).b = 0 := rfl
@[simp] theorem zero_c : (0 : Hurwitz).c = 0 := rfl
@[simp] theorem zero_d : (0 : Hurwitz).d = 0 := rfl
@[simp] theorem one_a : (1 : Hurwitz).a = 1 := rfl
@[simp] theorem one_b : (1 : Hurwitz).b = 0 := rfl
@[simp] theorem one_c : (1 : Hurwitz).c = 0 := rfl
@[simp] theorem one_d : (1 : Hurwitz).d = 0 := rfl
@[simp] theorem add_a (p q : Hurwitz) : (p + q).a = p.a + q.a := rfl
@[simp] theorem add_b (p q : Hurwitz) : (p + q).b = p.b + q.b := rfl
@[simp] theorem add_c (p q : Hurwitz) : (p + q).c = p.c + q.c := rfl
@[simp] theorem add_d (p q : Hurwitz) : (p + q).d = p.d + q.d := rfl
@[simp] theorem neg_a (p : Hurwitz) : (-p).a = -p.a := rfl
@[simp] theorem neg_b (p : Hurwitz) : (-p).b = -p.b := rfl
@[simp] theorem neg_c (p : Hurwitz) : (-p).c = -p.c := rfl
@[simp] theorem neg_d (p : Hurwitz) : (-p).d = -p.d := rfl
@[simp] theorem sub_a (p q : Hurwitz) : (p - q).a = p.a - q.a := rfl
@[simp] theorem sub_b (p q : Hurwitz) : (p - q).b = p.b - q.b := rfl
@[simp] theorem sub_c (p q : Hurwitz) : (p - q).c = p.c - q.c := rfl
@[simp] theorem sub_d (p q : Hurwitz) : (p - q).d = p.d - q.d := rfl
@[simp] theorem mul_a (p q : Hurwitz) : (p * q).a =
    p.a * q.a - p.b * q.b - p.b * q.c - p.b * q.d + p.c * q.b - p.c * q.c - p.d * q.c - p.d * q.d := rfl
@[simp] theorem mul_b (p q : Hurwitz) : (p * q).b =
    p.a * q.b + p.b * q.a - p.b * q.c + p.c * q.b + p.c * q.d + p.d * q.b - p.d * q.c := rfl
@[simp] theorem mul_c (p q : Hurwitz) : (p * q).c =
    p.a * q.c - p.b * q.c - p.b * q.d + p.c * q.a + p.c * q.b + p.c * q.d + p.d * q.b := rfl
@[simp] theorem mul_d (p q : Hurwitz) : (p * q).d =
    p.a * q.d + 2 * p.b * q.c + p.b * q.d - 2 * p.c * q.b - p.c * q.d +
      p.d * q.a - p.d * q.b + p.d * q.c + p.d * q.d := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : Hurwitz).a = (n : ℤ) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : Hurwitz).b = 0 := rfl
@[simp] theorem natCast_c (n : ℕ) : (n : Hurwitz).c = 0 := rfl
@[simp] theorem natCast_d (n : ℕ) : (n : Hurwitz).d = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : Hurwitz).a = n := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : Hurwitz).b = 0 := rfl
@[simp] theorem intCast_c (n : ℤ) : (n : Hurwitz).c = 0 := rfl
@[simp] theorem intCast_d (n : ℤ) : (n : Hurwitz).d = 0 := rfl

instance : Ring Hurwitz where
  add_assoc p q r := by ext <;> simp <;> ring
  zero_add p := by ext <;> simp
  add_zero p := by ext <;> simp
  nsmul := nsmulRec
  add_comm p q := by ext <;> simp <;> ring
  left_distrib p q r := by ext <;> simp <;> ring
  right_distrib p q r := by ext <;> simp <;> ring
  zero_mul p := by ext <;> simp
  mul_zero p := by ext <;> simp
  mul_assoc p q r := by ext <;> simp <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  zsmul := zsmulRec
  sub_eq_add_neg p q := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel p := by ext <;> simp
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    ext
    · simp only [intCast_a, neg_a, natCast_a]; omega
    · simp
    · simp
    · simp

instance : Nontrivial Hurwitz := ⟨⟨0, 1, by decide⟩⟩

/-- Explicit non-commutativity of the Hurwitz ring: `i * j = k ≠ -k = j * i`. -/
theorem noncommutative_ij :
    hI * hJ = hK ∧ hJ * hI = -hK ∧ hI * hJ ≠ hJ * hI := by
  decide

/-- Minimal polynomial identities of `ω = (1 + i + j + k) / 2`: `ω^2 = ω - 1` and `ω^3 = -1`. -/
theorem hOmega_identities :
    hOmega * hOmega = hOmegaSq ∧ hOmegaSq = hOmega - 1 ∧ hOmega * hOmegaSq = -1 := by
  decide

/-- Quaternion conjugation `conj (a + b i + c j + d ω) = (a + d) - b i - c j - d ω`. -/
def conj (q : Hurwitz) : Hurwitz :=
  ⟨q.a + q.d, -q.b, -q.c, -q.d⟩

theorem conj_conj (q : Hurwitz) : q.conj.conj = q := by
  ext <;> simp [conj]

theorem conj_add (p q : Hurwitz) : (p + q).conj = p.conj + q.conj := by
  ext <;> simp [conj] <;> ring

theorem conj_mul (p q : Hurwitz) : (p * q).conj = q.conj * p.conj := by
  ext <;> simp [conj] <;> ring

/-- Exact integer reduced norm `normZ ⟨a, b, c, d⟩ = a² + b² + c² + d² + ad + bd + cd`. -/
def normZ (q : Hurwitz) : ℤ :=
  q.a ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 + q.a * q.d + q.b * q.d + q.c * q.d

/-- Exact 4-squares identity: `4 * normZ q = (2a + d)^2 + (2b + d)^2 + (2c + d)^2 + d^2`. -/
theorem four_mul_normZ (q : Hurwitz) :
    4 * q.normZ = (2 * q.a + q.d) ^ 2 + (2 * q.b + q.d) ^ 2 + (2 * q.c + q.d) ^ 2 + q.d ^ 2 := by
  unfold normZ; ring

theorem normZ_nonneg (q : Hurwitz) : 0 ≤ q.normZ := by
  have h := four_mul_normZ q
  nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d),
    sq_nonneg (2 * q.c + q.d), sq_nonneg q.d]

/-- Natural-number reduced norm `norm q : ℕ`. -/
def norm (q : Hurwitz) : ℕ :=
  q.normZ.toNat

theorem norm_cast (q : Hurwitz) : (q.norm : ℤ) = q.normZ :=
  Int.toNat_of_nonneg (normZ_nonneg q)

theorem mul_conj (q : Hurwitz) : q * q.conj = ⟨q.normZ, 0, 0, 0⟩ := by
  ext <;> simp [conj, normZ] <;> ring

theorem conj_mul_self (q : Hurwitz) : q.conj * q = ⟨q.normZ, 0, 0, 0⟩ := by
  ext <;> simp [conj, normZ] <;> ring

theorem normZ_mul (p q : Hurwitz) : (p * q).normZ = p.normZ * q.normZ := by
  unfold normZ; simp only [mul_a, mul_b, mul_c, mul_d]; ring

theorem norm_mul (p q : Hurwitz) : (p * q).norm = p.norm * q.norm := by
  zify; rw [norm_cast, norm_cast, norm_cast, normZ_mul]

theorem norm_pow (q : Hurwitz) (k : ℕ) : (q ^ k).norm = q.norm ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, norm_mul, ih, pow_succ]

theorem norm_zero : (0 : Hurwitz).norm = 0 := rfl
theorem norm_one : (1 : Hurwitz).norm = 1 := rfl
theorem norm_neg (q : Hurwitz) : (-q).norm = q.norm := by
  zify; rw [norm_cast, norm_cast]; unfold normZ; simp
theorem norm_conj (q : Hurwitz) : q.conj.norm = q.norm := by
  zify; rw [norm_cast, norm_cast]; unfold normZ conj; simp; ring
theorem norm_hPi : hPi.norm = 2 := rfl
theorem norm_hPiConj : hPiConj.norm = 2 := rfl
theorem norm_hI : hI.norm = 1 := rfl
theorem norm_hJ : hJ.norm = 1 := rfl
theorem norm_hK : hK.norm = 1 := rfl
theorem norm_hOmega : hOmega.norm = 1 := rfl
theorem norm_hOmegaSq : hOmegaSq.norm = 1 := rfl
theorem norm_hThree : hThree.norm = 9 := rfl

theorem norm_eq_zero_iff (q : Hurwitz) : q.norm = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hz : q.normZ = 0 := by rw [← norm_cast, h]; rfl
    have h4 := four_mul_normZ q
    rw [hz] at h4
    have ha : 2 * q.a + q.d = 0 := by nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d), sq_nonneg q.d]
    have hb : 2 * q.b + q.d = 0 := by nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d), sq_nonneg q.d]
    have hc : 2 * q.c + q.d = 0 := by nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d), sq_nonneg q.d]
    have hd : q.d = 0 := by nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d), sq_nonneg q.d]
    ext <;> simp <;> omega
  · rintro rfl; rfl

theorem mul_eq_zero_iff {p q : Hurwitz} : p * q = 0 ↔ p = 0 ∨ q = 0 := by
  rw [← norm_eq_zero_iff, norm_mul, mul_eq_zero, norm_eq_zero_iff, norm_eq_zero_iff]

/-- Pure-integer 4-dimensional Cauchy–Schwarz inequality for `Hurwitz`:
`(normZ (p + q) - normZ p - normZ q)^2 ≤ 4 * normZ p * normZ q`! -/
theorem normZ_add_cauchy_schwarz (p q : Hurwitz) :
    (normZ (p + q) - normZ p - normZ q) ^ 2 ≤ 4 * normZ p * normZ q := by
  set ap := 2 * p.a + p.d
  set bp := 2 * p.b + p.d
  set cp := 2 * p.c + p.d
  set dp := p.d
  set aq := 2 * q.a + q.d
  set bq := 2 * q.b + q.d
  set cq := 2 * q.c + q.d
  set dq := q.d
  have hlag :
      16 * normZ p * normZ q - 4 * (normZ (p + q) - normZ p - normZ q) ^ 2 =
        (ap * bq - bp * aq) ^ 2 + (ap * cq - cp * aq) ^ 2 + (ap * dq - dp * aq) ^ 2 +
        (bp * cq - cp * bq) ^ 2 + (bp * dq - dp * bq) ^ 2 + (cp * dq - dp * cq) ^ 2 := by
    simp only [ap, bp, cp, dp, aq, bq, cq, dq, normZ, add_a, add_b, add_c, add_d]
    ring
  nlinarith [sq_nonneg (ap * bq - bp * aq), sq_nonneg (ap * cq - cp * aq),
    sq_nonneg (ap * dq - dp * aq), sq_nonneg (bp * cq - cp * bq),
    sq_nonneg (bp * dq - dp * bq), sq_nonneg (cp * dq - dp * cq)]

/-- Exact unit characterization: `q : Hurwitz` is a ring unit iff `q.norm = 1`! -/
theorem isUnit_iff_norm_eq_one (q : Hurwitz) : IsUnit q ↔ q.norm = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : (u.val * u.inv).norm = 1 := by rw [u.val_inv]; rfl
    rw [norm_mul] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1
  · intro h
    have hz : q.normZ = 1 := by rw [← norm_cast, h]; rfl
    refine ⟨⟨q, q.conj, ?_, ?_⟩, rfl⟩
    · rw [mul_conj, hz]; rfl
    · rw [conj_mul_self, hz]; rfl

/-! ### Exact Lipschitz Subring `ℍ_L = ℤ[i, j, k]`, `8` Lipschitz Units vs `24` Hurwitz Units -/

/-- The Lipschitz subring `ℍ_L = ℤ[i, j, k]` inside `ℍ_H`: integer standard coordinates iff `Even q.d`. -/
def IsLipschitz (q : Hurwitz) : Prop :=
  Even q.d

/-- Exact coordinate embedding `x + y·i + z·j + w·k ↦ ⟨x - w, y - w, z - w, 2w⟩ ∈ ℍ_H`. -/
def ofLipschitz (x y z w : ℤ) : Hurwitz :=
  ⟨x - w, y - w, z - w, 2 * w⟩

theorem ofLipschitz_isLipschitz (x y z w : ℤ) : (ofLipschitz x y z w).IsLipschitz :=
  ⟨w, by simp [ofLipschitz]; ring⟩

theorem isLipschitz_iff_exists_ofLipschitz (q : Hurwitz) :
    q.IsLipschitz ↔ ∃ x y z w : ℤ, q = ofLipschitz x y z w := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨q.a + w, q.b + w, q.c + w, w, ?_⟩
    ext
    · simp [ofLipschitz]
    · simp [ofLipschitz]
    · simp [ofLipschitz]
    · simp [ofLipschitz]; omega
  · rintro ⟨x, y, z, w, rfl⟩
    exact ofLipschitz_isLipschitz x y z w

theorem normZ_ofLipschitz (x y z w : ℤ) :
    (ofLipschitz x y z w).normZ = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  unfold ofLipschitz normZ; ring

theorem lipschitz_subring_closed (p q : Hurwitz) (hp : p.IsLipschitz) (hq : q.IsLipschitz) :
    (0 : Hurwitz).IsLipschitz ∧ (1 : Hurwitz).IsLipschitz ∧
    hI.IsLipschitz ∧ hJ.IsLipschitz ∧ hK.IsLipschitz ∧
    (p + q).IsLipschitz ∧ (-p).IsLipschitz ∧ (p * q).IsLipschitz ∧ p.conj.IsLipschitz := by
  rcases hp with ⟨kp, hkp⟩
  rcases hq with ⟨kq, hkq⟩
  refine ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨kp + kq, by simp [hkp, hkq]; ring⟩
  · exact ⟨-kp, by simp [hkp]⟩
  · refine ⟨p.a * kq + p.b * q.c + p.b * kq - p.c * q.b - p.c * kq +
        kp * q.a - kp * q.b + kp * q.c + 2 * kp * kq, ?_⟩
    simp [hkp, hkq]; ring
  · exact ⟨-kp, by simp [conj, hkp]⟩

end Hurwitz

open Hurwitz

/-- Computable integer interval `[lo, hi]` as a `List ℤ`. -/
def intRange (lo hi : ℤ) : List ℤ :=
  (List.range (hi - lo + 1).toNat).map (fun (n : ℕ) => lo + (n : ℤ))

theorem mem_intRange {lo hi x : ℤ} :
    x ∈ intRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold intRange
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩; omega
  · rintro ⟨h1, h2⟩
    refine ⟨(x - lo).toNat, ?_, ?_⟩ <;> omega

theorem intRange_nodup (lo hi : ℤ) : (intRange lo hi).Nodup := by
  unfold intRange
  refine List.Nodup.map ?_ List.nodup_range
  intro m n h
  exact Int.ofNat.inj (add_left_cancel h)

/-- Complete enumeration of the **24 Hurwitz units** `{q : Hurwitz | q.norm = 1}`. -/
def hurwitzUnits24List : List Hurwitz :=
  (intRange (-2) 2).flatMap fun d =>
    (intRange (-1) 1).flatMap fun a =>
      (intRange (-1) 1).flatMap fun b =>
        ((intRange (-1) 1).filter fun c =>
          (2 * a + d) ^ 2 + (2 * b + d) ^ 2 + (2 * c + d) ^ 2 + d ^ 2 == 4).map fun c =>
          ⟨a, b, c, d⟩

/-- Exact list of the **8 Lipschitz units** `{±1, ±i, ±j, ±k}`. -/
def lipschitzUnits8List : List Hurwitz :=
  [1, -1, hI, -hI, hJ, -hJ, hK, -hK]

theorem mem_hurwitzUnits24List (q : Hurwitz) :
    q ∈ hurwitzUnits24List ↔ q.norm = 1 := by
  unfold hurwitzUnits24List
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq, mem_intRange]
  constructor
  · rintro ⟨d, _, a, _, b, _, c, ⟨_, h4⟩, rfl⟩
    have hnorm := four_mul_normZ ⟨a, b, c, d⟩
    have hz : (⟨a, b, c, d⟩ : Hurwitz).normZ = 1 := by linarith
    have hc := norm_cast ⟨a, b, c, d⟩
    omega
  · intro h1
    have hz : q.normZ = 1 := by rw [← norm_cast, h1]; rfl
    have h4 := four_mul_normZ q
    rw [hz] at h4
    have hd : -2 ≤ q.d ∧ q.d ≤ 2 := by
      constructor <;> nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d)]
    have ha : -1 ≤ q.a ∧ q.a ≤ 1 := by
      have hsq : (2 * q.a) ^ 2 ≤ 2 * (2 * q.a + q.d) ^ 2 + 2 * q.d ^ 2 := by
        nlinarith [sq_nonneg (2 * q.a + 2 * q.d)]
      constructor <;> nlinarith [sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d)]
    have hb : -1 ≤ q.b ∧ q.b ≤ 1 := by
      have hsq : (2 * q.b) ^ 2 ≤ 2 * (2 * q.b + q.d) ^ 2 + 2 * q.d ^ 2 := by
        nlinarith [sq_nonneg (2 * q.b + 2 * q.d)]
      constructor <;> nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.c + q.d)]
    have hc : -1 ≤ q.c ∧ q.c ≤ 1 := by
      have hsq : (2 * q.c) ^ 2 ≤ 2 * (2 * q.c + q.d) ^ 2 + 2 * q.d ^ 2 := by
        nlinarith [sq_nonneg (2 * q.c + 2 * q.d)]
      constructor <;> nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d)]
    refine ⟨q.d, hd, q.a, ha, q.b, hb, q.c, ⟨hc, by linarith⟩, by cases q; rfl⟩

theorem hurwitzUnits24List_nodup_and_length :
    hurwitzUnits24List.Nodup ∧ hurwitzUnits24List.length = 24 := by
  decide

theorem lipschitzUnits8List_nodup_and_length :
    lipschitzUnits8List.Nodup ∧ lipschitzUnits8List.length = 8 := by
  decide

theorem mem_lipschitzUnits8List (q : Hurwitz) :
    q ∈ lipschitzUnits8List ↔ q.IsLipschitz ∧ q.norm = 1 := by
  constructor
  · intro h
    simp only [lipschitzUnits8List, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by unfold IsLipschitz; decide, by decide⟩
  · rintro ⟨hlip, hnorm⟩
    have h24 : q ∈ hurwitzUnits24List := (mem_hurwitzUnits24List q).mpr hnorm
    have hcheck : ∀ x ∈ hurwitzUnits24List, x.d % 2 = 0 → x ∈ lipschitzUnits8List := by decide
    have hd0 : q.d % 2 = 0 := by rcases hlip with ⟨k, hk⟩; omega
    exact hcheck q h24 hd0

/-! ### Exact Norm-Parity Divisibility by `π = 1 + i` & Lipschitz vs Hurwitz Dichotomy -/

/-- Exact left quotient by `π = 1 + i` on even-norm Hurwitz quaternions: `hPi * divL q = q`. -/
def hurwitzDivL (q : Hurwitz) : Hurwitz :=
  ⟨(q.a + q.b + q.c + q.d) / 2, (q.b - q.a + q.c) / 2, q.c + q.d / 2, -q.c⟩

/-- Exact right quotient by `π = 1 + i` on even-norm Hurwitz quaternions: `divR q * hPi = q`. -/
def hurwitzDivR (q : Hurwitz) : Hurwitz :=
  ⟨(q.a + q.b - q.c) / 2, (-q.a + q.b - q.c - q.d) / 2, -(q.d / 2), q.c + q.d⟩

/-- Exact parity characterization of `Even q.norm`:
`Even q.norm ↔ Even q.d ∧ Even (q.a + q.b + q.c)`! -/
theorem even_norm_iff (q : Hurwitz) :
    Even q.norm ↔ Even q.d ∧ Even (q.a + q.b + q.c) := by
  have hcast : Even q.norm ↔ q.normZ % 2 = 0 := by
    rw [even_iff_two_dvd, ← Int.natCast_dvd_natCast, norm_cast, Int.dvd_iff_emod_eq_zero]
    rfl
  rw [hcast]
  have hd_ev : Even q.d ↔ q.d % 2 = 0 := Int.even_iff
  have hs_ev : Even (q.a + q.b + q.c) ↔ (q.a + q.b + q.c) % 2 = 0 := Int.even_iff
  rw [hd_ev, hs_ev]
  have hmod : q.normZ % 2 = ((q.a + q.b + q.c) * (1 + q.d) + q.d) % 2 := by
    have hdiff : q.normZ - ((q.a + q.b + q.c) * (1 + q.d) + q.d) =
        q.a * (q.a - 1) + q.b * (q.b - 1) + q.c * (q.c - 1) + q.d * (q.d - 1) := by
      unfold normZ; ring
    have hev : ∀ x : ℤ, (x * (x - 1)) % 2 = 0 := fun x => by
      rcases Int.emod_two_eq_zero_or_one x with h | h <;>
        simp [Int.mul_emod, Int.sub_emod, h]
    have h2dvd : (2 : ℤ) ∣ q.normZ - ((q.a + q.b + q.c) * (1 + q.d) + q.d) := by
      rw [hdiff]
      exact dvd_add (dvd_add (dvd_add
        (Int.dvd_iff_emod_eq_zero.mpr (hev q.a))
        (Int.dvd_iff_emod_eq_zero.mpr (hev q.b)))
        (Int.dvd_iff_emod_eq_zero.mpr (hev q.c)))
        (Int.dvd_iff_emod_eq_zero.mpr (hev q.d))
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h2dvd)
  rw [hmod]
  rcases Int.emod_two_eq_zero_or_one q.d with hd | hd <;>
    rcases Int.emod_two_eq_zero_or_one (q.a + q.b + q.c) with hs | hs <;>
    simp [Int.add_emod, Int.mul_emod, hd, hs]

theorem hPi_mul_hurwitzDivL {q : Hurwitz} (he : Even q.norm) :
    hPi * hurwitzDivL q = q := by
  have ⟨⟨kd, hkd⟩, ⟨ks, hks⟩⟩ := (even_norm_iff q).mp he
  ext <;> simp [hPi, hurwitzDivL] <;> omega

theorem hurwitzDivR_mul_hPi {q : Hurwitz} (he : Even q.norm) :
    hurwitzDivR q * hPi = q := by
  have ⟨⟨kd, hkd⟩, ⟨ks, hks⟩⟩ := (even_norm_iff q).mp he
  ext <;> simp [hPi, hurwitzDivR] <;> omega

theorem norm_hurwitzDivL {q : Hurwitz} (he : Even q.norm) :
    2 * (hurwitzDivL q).norm = q.norm := by
  have h := congrArg norm (hPi_mul_hurwitzDivL he)
  rw [norm_mul, norm_hPi] at h
  exact h

theorem norm_hurwitzDivR {q : Hurwitz} (he : Even q.norm) :
    2 * (hurwitzDivR q).norm = q.norm := by
  have h := congrArg norm (hurwitzDivR_mul_hPi he)
  rw [norm_mul, norm_hPi, mul_comm] at h
  exact h

/-- **Hurwitz Norm-Parity Divisibility Theorem**: in `ℍ_H`, left divisibility by `π = 1 + i`,
right divisibility by `π = 1 + i`, and norm-evenness `Even q.norm` are ALL EQUIVALENT! -/
theorem hurwitz_pi_dvd_iff_even_norm (q : Hurwitz) :
    ((∃ r : Hurwitz, hPi * r = q) ↔ Even q.norm) ∧
    ((∃ r : Hurwitz, r * hPi = q) ↔ Even q.norm) := by
  refine ⟨⟨?_, fun he => ⟨hurwitzDivL q, hPi_mul_hurwitzDivL he⟩⟩,
          ⟨?_, fun he => ⟨hurwitzDivR q, hurwitzDivR_mul_hPi he⟩⟩⟩
  · rintro ⟨r, rfl⟩; rw [norm_mul, norm_hPi]; exact even_two_mul r.norm
  · rintro ⟨r, rfl⟩; rw [norm_mul, norm_hPi, mul_comm]; exact even_two_mul r.norm

/-- **Lipschitz `(1 + i)`-Divisibility Characterization**: for `q = ofLipschitz x y z w ∈ ℍ_L`,
BOTH left and right divisibility inside `ℍ_L` hold iff `Even (x + y) ∧ Even (z + w)`. -/
theorem lipschitz_pi_dvd_iff (x y z w : ℤ) :
    ((∃ r : Hurwitz, r.IsLipschitz ∧ hPi * r = ofLipschitz x y z w) ↔
      Even (x + y) ∧ Even (z + w)) ∧
    ((∃ r : Hurwitz, r.IsLipschitz ∧ r * hPi = ofLipschitz x y z w) ↔
      Even (x + y) ∧ Even (z + w)) := by
  constructor
  · constructor
    · rintro ⟨r, ⟨kr, hkr⟩, heq⟩
      have ha := congrArg Hurwitz.a heq
      have hb := congrArg Hurwitz.b heq
      have hc := congrArg Hurwitz.c heq
      have hd := congrArg Hurwitz.d heq
      simp only [hPi, ofLipschitz, mul_a, mul_b, mul_c, mul_d] at ha hb hc hd
      constructor <;> rw [Int.even_iff] <;> omega
    · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
      refine ⟨ofLipschitz k1 (y - k1) k2 (w - k2), ofLipschitz_isLipschitz _ _ _ _, ?_⟩
      ext <;> simp [hPi, ofLipschitz] <;> omega
  · constructor
    · rintro ⟨r, ⟨kr, hkr⟩, heq⟩
      have ha := congrArg Hurwitz.a heq
      have hb := congrArg Hurwitz.b heq
      have hc := congrArg Hurwitz.c heq
      have hd := congrArg Hurwitz.d heq
      simp only [hPi, ofLipschitz, mul_a, mul_b, mul_c, mul_d] at ha hb hc hd
      constructor <;> rw [Int.even_iff] <;> omega
    · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
      refine ⟨ofLipschitz k1 (y - k1) (z - k2) k2, ofLipschitz_isLipschitz _ _ _ _, ?_⟩
      ext <;> simp [hPi, ofLipschitz] <;> omega

/-- **Lipschitz vs Hurwitz Norm-Parity & Residue-Field Dichotomy (`lipschitz_vs_hurwitz_dichotomy`)**:
In Lipschitz `ℍ_L = ℤ[i, j, k]`, the element `1 + j` has EVEN norm `2`, yet:
1. NEITHER its left nor right quotient by `π = 1 + i` lies in `ℍ_L`;
2. BOTH quotients exist in Hurwitz `ℍ_H`, lie strictly outside `ℍ_L`, and are **DISTINCT**
   (`(1 - i + j - k)/2 ≠ (1 - i + j + k)/2` — pure non-commutative quotient asymmetry!);
3. `(1 + j)^2 = 2 * j` IS divisible by `π` inside `ℍ_L`, witnessing a nonzero nilpotent of square
   zero in `ℍ_L / P_2^L ≅ 𝔽_2[ε]/(ε^2)` (so `ℍ_L / P_2^L` is NOT a field!). -/
theorem lipschitz_vs_hurwitz_dichotomy :
    let q := (1 : Hurwitz) + hJ
    q.IsLipschitz ∧ q.norm = 2 ∧
    (¬ ∃ r : Hurwitz, r.IsLipschitz ∧ hPi * r = q) ∧
    (¬ ∃ r : Hurwitz, r.IsLipschitz ∧ r * hPi = q) ∧
    (hPi * hurwitzDivL q = q ∧ hurwitzDivR q * hPi = q) ∧
    (¬ (hurwitzDivL q).IsLipschitz ∧ ¬ (hurwitzDivR q).IsLipschitz) ∧
    hurwitzDivL q ≠ hurwitzDivR q ∧
    (∃ r : Hurwitz, r.IsLipschitz ∧ hPi * r = q * q) := by
  have hq_eq : (1 : Hurwitz) + hJ = ofLipschitz 1 0 1 0 := by decide
  have hq2_eq : ((1 : Hurwitz) + hJ) * ((1 : Hurwitz) + hJ) = ofLipschitz 0 0 2 0 := by decide
  refine ⟨⟨0, rfl⟩, rfl, ?_, ?_, ⟨by decide, by decide⟩, ⟨?_, ?_⟩, by decide, ?_⟩
  · rw [hq_eq, (lipschitz_pi_dvd_iff 1 0 1 0).1]; rintro ⟨⟨k, hk⟩, _⟩; omega
  · rw [hq_eq, (lipschitz_pi_dvd_iff 1 0 1 0).2]; rintro ⟨⟨k, hk⟩, _⟩; omega
  · rintro ⟨k, hk⟩; change (-1 : ℤ) = k + k at hk; omega
  · rintro ⟨k, hk⟩; change (1 : ℤ) = k + k at hk; omega
  · rw [hq2_eq, (lipschitz_pi_dvd_iff 0 0 2 0).1]
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩

/-! ### Exact `𝔽_4` Residue-Field Structure `ℍ_H / P_2 ≅ 𝔽_4` -/

/-- Exact residue map `ℍ_H → Fin 4` sending `q` to the bit-pair `(q.d % 2, (q.a + q.b + q.c) % 2)`:
`0 ↔ 0`, `1 ↔ 1`, `2 ↔ ω`, `3 ↔ ω^2`. -/
def hurwitzModPi (q : Hurwitz) : Fin 4 :=
  if q.d % 2 = 0 then
    if (q.a + q.b + q.c) % 2 = 0 then 0 else 1
  else
    if (q.a + q.b + q.c) % 2 = 0 then 2 else 3

/-- The four canonical unit-or-zero coset representatives `{0, 1, ω, ω^2}` of `ℍ_H / P_2 ≅ 𝔽_4`. -/
def hurwitzCanonRep (c : Fin 4) : Hurwitz :=
  match c.1 with
  | 0 => 0
  | 1 => 1
  | 2 => hOmega
  | _ => hOmegaSq

/-- Explicit `𝔽_4` addition (`char = 2` bitwise XOR on `Fin 4`). -/
def hurwitzF4Add (x y : Fin 4) : Fin 4 :=
  ⟨(x.1 ^^^ y.1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Explicit `𝔽_4` multiplication (`0 = 0, 1 = 1, 2 = ω, 3 = ω^2`, `ω^2 = ω + 1`). -/
def hurwitzF4Mul (x y : Fin 4) : Fin 4 :=
  match x.1, y.1 with
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => y
  | _, 1 => x
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | _, _ => 2

theorem hurwitzCanonRep_norm_eq_one {c : Fin 4} (hc : c ≠ 0) :
    (hurwitzCanonRep c).norm = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl
  · rfl
  · rfl

theorem hurwitzModPi_canonRep (c : Fin 4) : hurwitzModPi (hurwitzCanonRep c) = c := by
  fin_cases c <;> decide

theorem hurwitzModPi_eq_zero_iff (q : Hurwitz) :
    hurwitzModPi q = 0 ↔ Even q.norm := by
  rw [even_norm_iff, Int.even_iff, Int.even_iff]
  unfold hurwitzModPi
  rcases Int.emod_two_eq_zero_or_one q.d with hd | hd <;>
    rcases Int.emod_two_eq_zero_or_one (q.a + q.b + q.c) with hs | hs <;>
    simp [hd, hs]

theorem hurwitzModPi_add (p q : Hurwitz) :
    hurwitzModPi (p + q) = hurwitzF4Add (hurwitzModPi p) (hurwitzModPi q) := by
  unfold hurwitzModPi
  have hsum : (p + q).a + (p + q).b + (p + q).c = (p.a + p.b + p.c) + (q.a + q.b + q.c) := by
    simp; ring
  have hd : (p + q).d = p.d + q.d := rfl
  rw [hsum, hd]
  rcases Int.emod_two_eq_zero_or_one p.d with hpd | hpd <;>
    rcases Int.emod_two_eq_zero_or_one q.d with hqd | hqd <;>
    rcases Int.emod_two_eq_zero_or_one (p.a + p.b + p.c) with hps | hps <;>
    rcases Int.emod_two_eq_zero_or_one (q.a + q.b + q.c) with hqs | hqs <;>
    simp [Int.add_emod, hpd, hqd, hps, hqs] <;> decide

theorem hurwitzModPi_neg (q : Hurwitz) : hurwitzModPi (-q) = hurwitzModPi q := by
  have h := hurwitzModPi_add (-q) q
  rw [neg_add_cancel] at h
  have h0 : hurwitzModPi (0 : Hurwitz) = 0 := rfl
  rw [h0] at h
  have hinv : ∀ x y : Fin 4, (0 : Fin 4) = hurwitzF4Add x y → x = y := by decide
  exact hinv _ _ h

theorem hurwitzModPi_sub (p q : Hurwitz) :
    hurwitzModPi (p - q) = hurwitzF4Add (hurwitzModPi p) (hurwitzModPi q) := by
  rw [sub_eq_add_neg, hurwitzModPi_add, hurwitzModPi_neg]

theorem hurwitzModPi_eq_iff_even_norm_sub (p q : Hurwitz) :
    hurwitzModPi p = hurwitzModPi q ↔ Even (p - q).norm := by
  rw [← hurwitzModPi_eq_zero_iff, hurwitzModPi_sub]
  have h : ∀ x y : Fin 4, x = y ↔ hurwitzF4Add x y = 0 := by decide
  exact h _ _

/-- **Residue Ring Homomorphism `ℍ_H → 𝔽_4` (`hurwitzModPi_mul`)**:
`hurwitzModPi (p * q) = hurwitzF4Mul (hurwitzModPi p) (hurwitzModPi q)` for ALL `p, q : Hurwitz`! -/
theorem hurwitzModPi_mul (p q : Hurwitz) :
    hurwitzModPi (p * q) = hurwitzF4Mul (hurwitzModPi p) (hurwitzModPi q) := by
  set rp := hurwitzCanonRep (hurwitzModPi p)
  set rq := hurwitzCanonRep (hurwitzModPi q)
  set ep := p - rp
  set eq_ := q - rq
  have hep : Even ep.norm := by
    rw [← hurwitzModPi_eq_iff_even_norm_sub, hurwitzModPi_canonRep]
  have heq : Even eq_.norm := by
    rw [← hurwitzModPi_eq_iff_even_norm_sub, hurwitzModPi_canonRep]
  have hp_eq : p = rp + ep := by simp [ep]
  have hq_eq : q = rq + eq_ := by simp [eq_]
  have hdecomp : p * q = rp * rq + (rp * eq_ + ep * rq + ep * eq_) := by
    conv_lhs => rw [hp_eq, hq_eq]
    rw [add_mul, mul_add, mul_add]; abel
  have hm1 : hurwitzModPi (rp * eq_) = 0 := by
    rw [hurwitzModPi_eq_zero_iff, norm_mul]; exact Even.mul_left heq _
  have hm2 : hurwitzModPi (ep * rq) = 0 := by
    rw [hurwitzModPi_eq_zero_iff, norm_mul]; exact Even.mul_right hep _
  have hm3 : hurwitzModPi (ep * eq_) = 0 := by
    rw [hurwitzModPi_eq_zero_iff, norm_mul]; exact Even.mul_right hep _
  rw [hdecomp, hurwitzModPi_add, hurwitzModPi_add, hurwitzModPi_add, hm1, hm2, hm3]
  have hadd0 : ∀ x : Fin 4, hurwitzF4Add x (hurwitzF4Add (hurwitzF4Add 0 0) 0) = x := by decide
  rw [hadd0]
  have htable : ∀ x y : Fin 4,
      hurwitzModPi (hurwitzCanonRep x * hurwitzCanonRep y) = hurwitzF4Mul x y := by decide
  exact htable (hurwitzModPi p) (hurwitzModPi q)

/-- Exact finite-field laws for `(Fin 4, hurwitzF4Add, hurwitzF4Mul)` (`𝔽_4` has zero nonzero
nilpotents and multiplicative inverses for every nonzero residue!). -/
theorem hurwitzF4_field_laws :
    (∀ x y : Fin 4, hurwitzF4Add x y = hurwitzF4Add y x) ∧
    (∀ x y z : Fin 4, hurwitzF4Add (hurwitzF4Add x y) z = hurwitzF4Add x (hurwitzF4Add y z)) ∧
    (∀ x : Fin 4, hurwitzF4Add x x = 0) ∧
    (∀ x y : Fin 4, hurwitzF4Mul x y = hurwitzF4Mul y x) ∧
    (∀ x y z : Fin 4, hurwitzF4Mul (hurwitzF4Mul x y) z = hurwitzF4Mul x (hurwitzF4Mul y z)) ∧
    (∀ x y z : Fin 4, hurwitzF4Mul x (hurwitzF4Add y z) =
      hurwitzF4Add (hurwitzF4Mul x y) (hurwitzF4Mul x z)) ∧
    (∀ x : Fin 4, x ≠ 0 → ∃ y : Fin 4, hurwitzF4Mul x y = 1) := by
  decide

/-- **Unique Canonical Coset Representative**: every `q : Hurwitz` has a UNIQUE `c : Fin 4`
such that `q + hurwitzCanonRep c` has even norm (namely `c = hurwitzModPi q`)! -/
theorem hurwitz_unique_coset_rep (q : Hurwitz) :
    ∃! c : Fin 4, Even (q + hurwitzCanonRep c).norm := by
  refine ⟨hurwitzModPi q, ?_, ?_⟩
  · dsimp only
    rw [← hurwitzModPi_eq_zero_iff, hurwitzModPi_add, hurwitzModPi_canonRep]
    exact hurwitzF4_field_laws.2.2.1 _
  · intro c hc
    rw [← hurwitzModPi_eq_zero_iff, hurwitzModPi_add, hurwitzModPi_canonRep] at hc
    have h : ∀ x y : Fin 4, hurwitzF4Add x y = 0 → y = x := by decide
    exact h _ _ hc

/-!
## Part 2 — Non-Commutative Left & Right Hurwitz Collatz Maps & Universal `(1 + i)`-Adic Bijection
-/

section HurwitzCollatzAndAdicBijection

/-- **Exact Two-Sided Ideal Tower `P_2^k = π^k ℍ_H = ℍ_H π^k = {q : 2^k ∣ q.norm}`** for ALL `k : ℕ`! -/
theorem piPow_dvd_iff (k : ℕ) (q : Hurwitz) :
    ((∃ r : Hurwitz, hPi ^ k * r = q) ↔ 2 ^ k ∣ q.norm) ∧
    ((∃ r : Hurwitz, r * hPi ^ k = q) ↔ 2 ^ k ∣ q.norm) := by
  induction k generalizing q with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, one_dvd, iff_true]
    exact ⟨⟨q, rfl⟩, ⟨q, rfl⟩⟩
  | succ k ih =>
    constructor
    · constructor
      · rintro ⟨r, rfl⟩
        rw [norm_mul, norm_pow, norm_hPi]
        exact dvd_mul_right _ _
      · intro hdvd
        have hev : Even q.norm := even_iff_two_dvd.mpr
          (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hdvd)
        have hq := hPi_mul_hurwitzDivL hev
        have h2 : 2 * (hurwitzDivL q).norm = q.norm := norm_hurwitzDivL hev
        have hdvd' : 2 ^ k ∣ (hurwitzDivL q).norm := by
          rw [pow_succ', ← h2] at hdvd
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
        rcases (ih (hurwitzDivL q)).1.mpr hdvd' with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [pow_succ', mul_assoc, hr, hq]
    · constructor
      · rintro ⟨r, rfl⟩
        rw [norm_mul, norm_pow, norm_hPi, mul_comm]
        exact dvd_mul_right _ _
      · intro hdvd
        have hev : Even q.norm := even_iff_two_dvd.mpr
          (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hdvd)
        have hq := hurwitzDivR_mul_hPi hev
        have h2 : 2 * (hurwitzDivR q).norm = q.norm := norm_hurwitzDivR hev
        have hdvd' : 2 ^ k ∣ (hurwitzDivR q).norm := by
          rw [pow_succ', ← h2] at hdvd
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
        rcases (ih (hurwitzDivR q)).2.mpr hdvd' with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [pow_succ, ← mul_assoc, hr, hq]

theorem piPow_dvd_add {k : ℕ} {p q : Hurwitz} (hp : 2 ^ k ∣ p.norm) (hq : 2 ^ k ∣ q.norm) :
    2 ^ k ∣ (p + q).norm := by
  rcases (piPow_dvd_iff k p).1.mpr hp with ⟨rp, rfl⟩
  rcases (piPow_dvd_iff k q).1.mpr hq with ⟨rq, rfl⟩
  rw [← mul_add, norm_mul, norm_pow, norm_hPi]
  exact dvd_mul_right _ _

theorem piPow_dvd_sub {k : ℕ} {p q : Hurwitz} (hp : 2 ^ k ∣ p.norm) (hq : 2 ^ k ∣ q.norm) :
    2 ^ k ∣ (p - q).norm := by
  rw [sub_eq_add_neg]
  exact piPow_dvd_add hp (by rwa [norm_neg])

/-- Exact two-sided congruence setoid `p ≡ q (mod P_2^k)` (`2^k ∣ (p - q).norm`). -/
def hurwitzPiPowSetoid (k : ℕ) : Setoid Hurwitz where
  r p q := 2 ^ k ∣ (p - q).norm
  iseqv :=
    { refl := fun p => by simp [norm_zero]
      symm := fun {p q} h => by rw [← norm_neg, neg_sub]; exact h
      trans := fun {p q r} h1 h2 => by
        have hsum : p - r = (p - q) + (q - r) := by abel
        rw [hsum]; exact piPow_dvd_add h1 h2 }

/-- **Left Non-Commutative Hurwitz Collatz Map `T_{u, L}`**:
if `Even q.norm`, return `π⁻¹ * q`; otherwise return `π⁻¹ * (u * q + canonRep (modPi (u * q)))`. -/
def hurwitzStepL (u q : Hurwitz) : Hurwitz :=
  if hurwitzModPi q = 0 then hurwitzDivL q
  else
    let uq := u * q
    hurwitzDivL (uq + hurwitzCanonRep (hurwitzModPi uq))

/-- **Right Non-Commutative Hurwitz Collatz Map `T_{u, R}`**:
if `Even q.norm`, return `q * π⁻¹`; otherwise return `(q * u + canonRep (modPi (q * u))) * π⁻¹`. -/
def hurwitzStepR (u q : Hurwitz) : Hurwitz :=
  if hurwitzModPi q = 0 then hurwitzDivR q
  else
    let qu := q * u
    hurwitzDivR (qu + hurwitzCanonRep (hurwitzModPi qu))

theorem hurwitzStepL_even (u : Hurwitz) {q : Hurwitz} (he : Even q.norm) :
    hurwitzStepL u q = hurwitzDivL q := by
  unfold hurwitzStepL
  have h0 : hurwitzModPi q = 0 := (hurwitzModPi_eq_zero_iff q).mpr he
  simp only [h0, ↓reduceIte]

theorem hurwitzStepL_odd (u : Hurwitz) {q : Hurwitz} (ho : Odd q.norm) :
    hurwitzStepL u q = hurwitzDivL (u * q + hurwitzCanonRep (hurwitzModPi (u * q))) := by
  unfold hurwitzStepL
  have hne : hurwitzModPi q ≠ 0 := by
    intro h0; exact (Nat.not_even_iff_odd.mpr ho) ((hurwitzModPi_eq_zero_iff q).mp h0)
  simp only [hne, ↓reduceIte]

theorem hurwitzStepR_even (u : Hurwitz) {q : Hurwitz} (he : Even q.norm) :
    hurwitzStepR u q = hurwitzDivR q := by
  unfold hurwitzStepR
  have h0 : hurwitzModPi q = 0 := (hurwitzModPi_eq_zero_iff q).mpr he
  simp only [h0, ↓reduceIte]

theorem hurwitzStepR_odd (u : Hurwitz) {q : Hurwitz} (ho : Odd q.norm) :
    hurwitzStepR u q = hurwitzDivR (q * u + hurwitzCanonRep (hurwitzModPi (q * u))) := by
  unfold hurwitzStepR
  have hne : hurwitzModPi q ≠ 0 := by
    intro h0; exact (Nat.not_even_iff_odd.mpr ho) ((hurwitzModPi_eq_zero_iff q).mp h0)
  simp only [hne, ↓reduceIte]

theorem hPi_mul_hurwitzStepL_even (u : Hurwitz) {q : Hurwitz} (he : Even q.norm) :
    hPi * hurwitzStepL u q = q := by
  rw [hurwitzStepL_even u he, hPi_mul_hurwitzDivL he]

theorem hPi_mul_hurwitzStepL_odd (u : Hurwitz) {q : Hurwitz} (ho : Odd q.norm) :
    hPi * hurwitzStepL u q = u * q + hurwitzCanonRep (hurwitzModPi (u * q)) := by
  rw [hurwitzStepL_odd u ho, hPi_mul_hurwitzDivL]
  rw [← hurwitzModPi_eq_zero_iff, hurwitzModPi_add, hurwitzModPi_canonRep]
  exact hurwitzF4_field_laws.2.2.1 _

theorem hurwitzStepR_even_mul_hPi (u : Hurwitz) {q : Hurwitz} (he : Even q.norm) :
    hurwitzStepR u q * hPi = q := by
  rw [hurwitzStepR_even u he, hurwitzDivR_mul_hPi he]

theorem hurwitzStepR_odd_mul_hPi (u : Hurwitz) {q : Hurwitz} (ho : Odd q.norm) :
    hurwitzStepR u q * hPi = q * u + hurwitzCanonRep (hurwitzModPi (q * u)) := by
  rw [hurwitzStepR_odd u ho, hurwitzDivR_mul_hPi]
  rw [← hurwitzModPi_eq_zero_iff, hurwitzModPi_add, hurwitzModPi_canonRep]
  exact hurwitzF4_field_laws.2.2.1 _

/-- The `k`-step `𝔽_4`-digit trajectory word of `q` under `T_{u, L}`. -/
def hurwitzWordL (u : Hurwitz) (k : ℕ) (q : Hurwitz) : Fin k → Fin 4 :=
  fun j => hurwitzModPi ((hurwitzStepL u)^[j.1] q)

/-- The `k`-step `𝔽_4`-digit trajectory word of `q` under `T_{u, R}`. -/
def hurwitzWordR (u : Hurwitz) (k : ℕ) (q : Hurwitz) : Fin k → Fin 4 :=
  fun j => hurwitzModPi ((hurwitzStepR u)^[j.1] q)

/-- Canonical `4^k` left `π`-adic coset representatives `∑_{j<k} π^j · canonRep(d_j)` of `ℍ_H / P_2^k`. -/
def hurwitzFromDigitsL : (k : ℕ) → (Fin k → Fin 4) → Hurwitz
  | 0, _ => 0
  | k + 1, d => hurwitzCanonRep (d 0) + hPi * hurwitzFromDigitsL k (fun i => d i.succ)

/-- Canonical `4^k` right `π`-adic coset representatives `∑_{j<k} canonRep(d_j) · π^j` of `ℍ_H / P_2^k`. -/
def hurwitzFromDigitsR : (k : ℕ) → (Fin k → Fin 4) → Hurwitz
  | 0, _ => 0
  | k + 1, d => hurwitzCanonRep (d 0) + hurwitzFromDigitsR k (fun i => d i.succ) * hPi

/-- Complete residue system of cardinality `4^k` for `ℍ_H / P_2^k` via `hurwitzFromDigitsL`. -/
theorem hurwitzFromDigitsL_complete (k : ℕ) (q : Hurwitz) :
    ∃! d : Fin k → Fin 4, 2 ^ k ∣ (q - hurwitzFromDigitsL k d).norm := by
  induction k generalizing q with
  | zero =>
    refine ⟨Fin.elim0, by simp, fun d _ => funext fun i => i.elim0⟩
  | succ k ih =>
    set c0 := hurwitzModPi q
    have hdiff_ev : Even (q - hurwitzCanonRep c0).norm := by
      rw [← hurwitzModPi_eq_iff_even_norm_sub, hurwitzModPi_canonRep]
    set q' := hurwitzDivL (q - hurwitzCanonRep c0)
    have hq_decomp : q - hurwitzCanonRep c0 = hPi * q' := (hPi_mul_hurwitzDivL hdiff_ev).symm
    obtain ⟨d', hd'_dvd, hd'_uniq⟩ := ih q'
    refine ⟨Fin.cons c0 d', ?_, ?_⟩
    · dsimp only
      have hfd : hurwitzFromDigitsL (k + 1) (Fin.cons c0 d') =
          hurwitzCanonRep c0 + hPi * hurwitzFromDigitsL k d' := by
        simp [hurwitzFromDigitsL]
      rw [hfd]
      have hsub : q - (hurwitzCanonRep c0 + hPi * hurwitzFromDigitsL k d') =
          hPi * (q' - hurwitzFromDigitsL k d') := by
        rw [mul_sub, ← hq_decomp]; abel
      rw [hsub, norm_mul, norm_hPi, pow_succ']
      exact Nat.mul_dvd_mul_left 2 hd'_dvd
    · intro d hd
      have hfd : hurwitzFromDigitsL (k + 1) d =
          hurwitzCanonRep (d 0) + hPi * hurwitzFromDigitsL k (fun i => d i.succ) := rfl
      rw [hfd] at hd
      have h2_dvd : Even (q - (hurwitzCanonRep (d 0) + hPi * hurwitzFromDigitsL k (fun i => d i.succ))).norm :=
        even_iff_two_dvd.mpr (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hd)
      have hd0_eq : d 0 = c0 := by
        have hmod := (hurwitzModPi_eq_zero_iff _).mpr h2_dvd
        have hpi0 : hurwitzModPi (hPi * hurwitzFromDigitsL k (fun i => d i.succ)) = 0 := by
          rw [hurwitzModPi_eq_zero_iff, norm_mul, norm_hPi]; exact even_two_mul _
        rw [hurwitzModPi_sub, hurwitzModPi_add, hurwitzModPi_canonRep, hpi0] at hmod
        have hzero : ∀ x y : Fin 4, hurwitzF4Add x (hurwitzF4Add y 0) = 0 → y = x := by decide
        exact hzero _ _ hmod
      have hsub : q - (hurwitzCanonRep (d 0) + hPi * hurwitzFromDigitsL k (fun i => d i.succ)) =
          hPi * (q' - hurwitzFromDigitsL k (fun i => d i.succ)) := by
        rw [hd0_eq, mul_sub, ← hq_decomp]; abel
      rw [hsub, norm_mul, norm_hPi, pow_succ'] at hd
      have htail_dvd : 2 ^ k ∣ (q' - hurwitzFromDigitsL k (fun i => d i.succ)).norm :=
        (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
      have htail_eq : (fun i => d i.succ) = d' := hd'_uniq _ htail_dvd
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hd0_eq]
      · intro j; simpa using congrFun htail_eq j

/-- Complete residue system of cardinality `4^k` for `ℍ_H / P_2^k` via `hurwitzFromDigitsR`. -/
theorem hurwitzFromDigitsR_complete (k : ℕ) (q : Hurwitz) :
    ∃! d : Fin k → Fin 4, 2 ^ k ∣ (q - hurwitzFromDigitsR k d).norm := by
  induction k generalizing q with
  | zero =>
    refine ⟨Fin.elim0, by simp, fun d _ => funext fun i => i.elim0⟩
  | succ k ih =>
    set c0 := hurwitzModPi q
    have hdiff_ev : Even (q - hurwitzCanonRep c0).norm := by
      rw [← hurwitzModPi_eq_iff_even_norm_sub, hurwitzModPi_canonRep]
    set q' := hurwitzDivR (q - hurwitzCanonRep c0)
    have hq_decomp : q - hurwitzCanonRep c0 = q' * hPi := (hurwitzDivR_mul_hPi hdiff_ev).symm
    obtain ⟨d', hd'_dvd, hd'_uniq⟩ := ih q'
    refine ⟨Fin.cons c0 d', ?_, ?_⟩
    · dsimp only
      have hfd : hurwitzFromDigitsR (k + 1) (Fin.cons c0 d') =
          hurwitzCanonRep c0 + hurwitzFromDigitsR k d' * hPi := by
        simp [hurwitzFromDigitsR]
      rw [hfd]
      have hsub : q - (hurwitzCanonRep c0 + hurwitzFromDigitsR k d' * hPi) =
          (q' - hurwitzFromDigitsR k d') * hPi := by
        rw [sub_mul, ← hq_decomp]; abel
      rw [hsub, norm_mul, norm_hPi, mul_comm, pow_succ']
      exact Nat.mul_dvd_mul_left 2 hd'_dvd
    · intro d hd
      have hfd : hurwitzFromDigitsR (k + 1) d =
          hurwitzCanonRep (d 0) + hurwitzFromDigitsR k (fun i => d i.succ) * hPi := rfl
      rw [hfd] at hd
      have h2_dvd : Even (q - (hurwitzCanonRep (d 0) + hurwitzFromDigitsR k (fun i => d i.succ) * hPi)).norm :=
        even_iff_two_dvd.mpr (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hd)
      have hd0_eq : d 0 = c0 := by
        have hmod := (hurwitzModPi_eq_zero_iff _).mpr h2_dvd
        have hpi0 : hurwitzModPi (hurwitzFromDigitsR k (fun i => d i.succ) * hPi) = 0 := by
          rw [hurwitzModPi_eq_zero_iff, norm_mul, norm_hPi, mul_comm]; exact even_two_mul _
        rw [hurwitzModPi_sub, hurwitzModPi_add, hurwitzModPi_canonRep, hpi0] at hmod
        have hzero : ∀ x y : Fin 4, hurwitzF4Add x (hurwitzF4Add y 0) = 0 → y = x := by decide
        exact hzero _ _ hmod
      have hsub : q - (hurwitzCanonRep (d 0) + hurwitzFromDigitsR k (fun i => d i.succ) * hPi) =
          (q' - hurwitzFromDigitsR k (fun i => d i.succ)) * hPi := by
        rw [hd0_eq, sub_mul, ← hq_decomp]; abel
      rw [hsub, norm_mul, norm_hPi, mul_comm, pow_succ'] at hd
      have htail_dvd : 2 ^ k ∣ (q' - hurwitzFromDigitsR k (fun i => d i.succ)).norm :=
        (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd
      have htail_eq : (fun i => d i.succ) = d' := hd'_uniq _ htail_dvd
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hd0_eq]
      · intro j; simpa using congrFun htail_eq j

/-- **Exact Congruence–Word Equivalence for `T_{u, L}`**: for EVERY odd-norm `u`, EVERY `k : ℕ`,
and ALL `p, q : Hurwitz`, `hurwitzWordL u k p = hurwitzWordL u k q ↔ 2^k ∣ (p - q).norm`! -/
theorem hurwitzWordL_eq_iff_piPow_dvd {u : Hurwitz} (hu : Odd u.norm) (k : ℕ) (p q : Hurwitz) :
    hurwitzWordL u k p = hurwitzWordL u k q ↔ 2 ^ k ∣ (p - q).norm := by
  induction k generalizing p q with
  | zero =>
    simp only [pow_zero, one_dvd, iff_true]
    exact funext fun i => i.elim0
  | succ k ih =>
    have hsplit : hurwitzWordL u (k + 1) p = hurwitzWordL u (k + 1) q ↔
        hurwitzModPi p = hurwitzModPi q ∧
        hurwitzWordL u k (hurwitzStepL u p) = hurwitzWordL u k (hurwitzStepL u q) := by
      constructor
      · intro h
        refine ⟨by simpa [hurwitzWordL] using congrFun h 0, funext fun j => ?_⟩
        have hj := congrFun h j.succ
        simpa [hurwitzWordL, Function.iterate_succ_apply] using hj
      · rintro ⟨h0, htail⟩
        funext j
        refine Fin.cases ?_ ?_ j
        · simpa [hurwitzWordL] using h0
        · intro i
          simpa [hurwitzWordL, Function.iterate_succ_apply] using congrFun htail i
    rw [hsplit, ih]
    constructor
    · rintro ⟨h0, hstep⟩
      rcases Nat.even_or_odd p.norm with hep | hop
      · have heq : Even q.norm := (hurwitzModPi_eq_zero_iff q).mp (h0 ▸ (hurwitzModPi_eq_zero_iff p).mpr hep)
        have hdiff : p - q = hPi * (hurwitzStepL u p - hurwitzStepL u q) := by
          rw [mul_sub, hPi_mul_hurwitzStepL_even u hep, hPi_mul_hurwitzStepL_even u heq]
        rw [hdiff, norm_mul, norm_hPi, pow_succ']
        exact Nat.mul_dvd_mul_left 2 hstep
      · have hoq : Odd q.norm := by
          rw [← Nat.not_even_iff_odd, ← hurwitzModPi_eq_zero_iff, ← h0, hurwitzModPi_eq_zero_iff]
          exact Nat.not_even_iff_odd.mpr hop
        have hmod_u : hurwitzModPi (u * p) = hurwitzModPi (u * q) := by
          rw [hurwitzModPi_mul, hurwitzModPi_mul, h0]
        have hdiff : u * (p - q) = hPi * (hurwitzStepL u p - hurwitzStepL u q) := by
          conv_rhs => rw [mul_sub, hPi_mul_hurwitzStepL_odd u hop, hPi_mul_hurwitzStepL_odd u hoq, hmod_u]
          rw [mul_sub]; abel
        have hdvd_u : 2 ^ (k + 1) ∣ u.norm * (p - q).norm := by
          rw [← norm_mul, hdiff, norm_mul, norm_hPi, pow_succ']
          exact Nat.mul_dvd_mul_left 2 hstep
        have hcop : Nat.Coprime (2 ^ (k + 1)) u.norm :=
          Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr
            (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hu))
        exact hcop.dvd_of_dvd_mul_left hdvd_u
    · intro hdvd
      have h0 : hurwitzModPi p = hurwitzModPi q := by
        rw [hurwitzModPi_eq_iff_even_norm_sub]
        exact even_iff_two_dvd.mpr (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hdvd)
      refine ⟨h0, ?_⟩
      rcases Nat.even_or_odd p.norm with hep | hop
      · have heq : Even q.norm := (hurwitzModPi_eq_zero_iff q).mp (h0 ▸ (hurwitzModPi_eq_zero_iff p).mpr hep)
        have hdiff : p - q = hPi * (hurwitzStepL u p - hurwitzStepL u q) := by
          rw [mul_sub, hPi_mul_hurwitzStepL_even u hep, hPi_mul_hurwitzStepL_even u heq]
        rw [hdiff, norm_mul, norm_hPi, pow_succ'] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
      · have hoq : Odd q.norm := by
          rw [← Nat.not_even_iff_odd, ← hurwitzModPi_eq_zero_iff, ← h0, hurwitzModPi_eq_zero_iff]
          exact Nat.not_even_iff_odd.mpr hop
        have hmod_u : hurwitzModPi (u * p) = hurwitzModPi (u * q) := by
          rw [hurwitzModPi_mul, hurwitzModPi_mul, h0]
        have hdiff : hPi * (hurwitzStepL u p - hurwitzStepL u q) = u * (p - q) := by
          rw [mul_sub, hPi_mul_hurwitzStepL_odd u hop, hPi_mul_hurwitzStepL_odd u hoq, hmod_u]
          rw [mul_sub]; abel
        have hdvd2 : 2 ^ (k + 1) ∣ (hPi * (hurwitzStepL u p - hurwitzStepL u q)).norm := by
          rw [hdiff, norm_mul]; exact dvd_mul_of_dvd_right hdvd u.norm
        rw [norm_mul, norm_hPi, pow_succ'] at hdvd2
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd2

/-- **Exact Congruence–Word Equivalence for `T_{u, R}`**: for EVERY odd-norm `u`, EVERY `k : ℕ`,
and ALL `p, q : Hurwitz`, `hurwitzWordR u k p = hurwitzWordR u k q ↔ 2^k ∣ (p - q).norm`! -/
theorem hurwitzWordR_eq_iff_piPow_dvd {u : Hurwitz} (hu : Odd u.norm) (k : ℕ) (p q : Hurwitz) :
    hurwitzWordR u k p = hurwitzWordR u k q ↔ 2 ^ k ∣ (p - q).norm := by
  induction k generalizing p q with
  | zero =>
    simp only [pow_zero, one_dvd, iff_true]
    exact funext fun i => i.elim0
  | succ k ih =>
    have hsplit : hurwitzWordR u (k + 1) p = hurwitzWordR u (k + 1) q ↔
        hurwitzModPi p = hurwitzModPi q ∧
        hurwitzWordR u k (hurwitzStepR u p) = hurwitzWordR u k (hurwitzStepR u q) := by
      constructor
      · intro h
        refine ⟨by simpa [hurwitzWordR] using congrFun h 0, funext fun j => ?_⟩
        have hj := congrFun h j.succ
        simpa [hurwitzWordR, Function.iterate_succ_apply] using hj
      · rintro ⟨h0, htail⟩
        funext j
        refine Fin.cases ?_ ?_ j
        · simpa [hurwitzWordR] using h0
        · intro i
          simpa [hurwitzWordR, Function.iterate_succ_apply] using congrFun htail i
    rw [hsplit, ih]
    constructor
    · rintro ⟨h0, hstep⟩
      rcases Nat.even_or_odd p.norm with hep | hop
      · have heq : Even q.norm := (hurwitzModPi_eq_zero_iff q).mp (h0 ▸ (hurwitzModPi_eq_zero_iff p).mpr hep)
        have hdiff : p - q = (hurwitzStepR u p - hurwitzStepR u q) * hPi := by
          rw [sub_mul, hurwitzStepR_even_mul_hPi u hep, hurwitzStepR_even_mul_hPi u heq]
        rw [hdiff, norm_mul, norm_hPi, mul_comm, pow_succ']
        exact Nat.mul_dvd_mul_left 2 hstep
      · have hoq : Odd q.norm := by
          rw [← Nat.not_even_iff_odd, ← hurwitzModPi_eq_zero_iff, ← h0, hurwitzModPi_eq_zero_iff]
          exact Nat.not_even_iff_odd.mpr hop
        have hmod_u : hurwitzModPi (p * u) = hurwitzModPi (q * u) := by
          rw [hurwitzModPi_mul, hurwitzModPi_mul, h0]
        have hdiff : (p - q) * u = (hurwitzStepR u p - hurwitzStepR u q) * hPi := by
          conv_rhs => rw [sub_mul, hurwitzStepR_odd_mul_hPi u hop, hurwitzStepR_odd_mul_hPi u hoq, hmod_u]
          rw [sub_mul]; abel
        have hdvd_u : 2 ^ (k + 1) ∣ (p - q).norm * u.norm := by
          rw [← norm_mul, hdiff, norm_mul, norm_hPi, mul_comm, pow_succ']
          exact Nat.mul_dvd_mul_left 2 hstep
        have hcop : Nat.Coprime (2 ^ (k + 1)) u.norm :=
          Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr
            (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hu))
        exact hcop.dvd_of_dvd_mul_right hdvd_u
    · intro hdvd
      have h0 : hurwitzModPi p = hurwitzModPi q := by
        rw [hurwitzModPi_eq_iff_even_norm_sub]
        exact even_iff_two_dvd.mpr (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hdvd)
      refine ⟨h0, ?_⟩
      rcases Nat.even_or_odd p.norm with hep | hop
      · have heq : Even q.norm := (hurwitzModPi_eq_zero_iff q).mp (h0 ▸ (hurwitzModPi_eq_zero_iff p).mpr hep)
        have hdiff : p - q = (hurwitzStepR u p - hurwitzStepR u q) * hPi := by
          rw [sub_mul, hurwitzStepR_even_mul_hPi u hep, hurwitzStepR_even_mul_hPi u heq]
        rw [hdiff, norm_mul, norm_hPi, mul_comm, pow_succ'] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
      · have hoq : Odd q.norm := by
          rw [← Nat.not_even_iff_odd, ← hurwitzModPi_eq_zero_iff, ← h0, hurwitzModPi_eq_zero_iff]
          exact Nat.not_even_iff_odd.mpr hop
        have hmod_u : hurwitzModPi (p * u) = hurwitzModPi (q * u) := by
          rw [hurwitzModPi_mul, hurwitzModPi_mul, h0]
        have hdiff : (hurwitzStepR u p - hurwitzStepR u q) * hPi = (p - q) * u := by
          rw [sub_mul, hurwitzStepR_odd_mul_hPi u hop, hurwitzStepR_odd_mul_hPi u hoq, hmod_u]
          rw [sub_mul]; abel
        have hdvd2 : 2 ^ (k + 1) ∣ ((hurwitzStepR u p - hurwitzStepR u q) * hPi).norm := by
          rw [hdiff, norm_mul]; exact dvd_mul_of_dvd_left hdvd u.norm
        rw [norm_mul, norm_hPi, mul_comm, pow_succ'] at hdvd2
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd2

/-- **Universal Non-Commutative `(1 + i)`-Adic `𝔽_4`-Shift Bijection (`hurwitzWordL_bijective`)**:
For EVERY `k : ℕ` and EVERY `u : Hurwitz` with `Odd u.norm`:
1. On the `4^k` canonical coset representatives `hurwitzFromDigitsL k`, the `k`-step `𝔽_4`-digit
   vector map `(Fin k → Fin 4) → (Fin k → Fin 4)` is **BIJECTIVE**;
2. The induced quotient map `Quotient (hurwitzPiPowSetoid k) → (Fin k → Fin 4)` is **BIJECTIVE**! -/
theorem hurwitzWordL_bijective {u : Hurwitz} (hu : Odd u.norm) (k : ℕ) :
    Function.Bijective (fun d : Fin k → Fin 4 => hurwitzWordL u k (hurwitzFromDigitsL k d)) ∧
    Function.Bijective
      (Quotient.lift (hurwitzWordL u k)
        (fun p q (h : 2 ^ k ∣ (p - q).norm) => (hurwitzWordL_eq_iff_piPow_dvd hu k p q).mpr h) :
        Quotient (hurwitzPiPowSetoid k) → (Fin k → Fin 4)) := by
  have hinj_d : Function.Injective
      (fun d : Fin k → Fin 4 => hurwitzWordL u k (hurwitzFromDigitsL k d)) := by
    intro d₁ d₂ heq
    have hdvd : 2 ^ k ∣ (hurwitzFromDigitsL k d₁ - hurwitzFromDigitsL k d₂).norm :=
      (hurwitzWordL_eq_iff_piPow_dvd hu k _ _).mp heq
    exact (hurwitzFromDigitsL_complete k (hurwitzFromDigitsL k d₁)).unique
      (by rw [sub_self, norm_zero]; exact dvd_zero _) hdvd
  have hbij_d : Function.Bijective
      (fun d : Fin k → Fin 4 => hurwitzWordL u k (hurwitzFromDigitsL k d)) :=
    Finite.injective_iff_bijective.mp hinj_d
  refine ⟨hbij_d, ?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.inductionOn with
    | h p =>
      induction y using Quotient.inductionOn with
      | h q =>
        exact Quotient.sound ((hurwitzWordL_eq_iff_piPow_dvd hu k p q).mp hxy)
  · intro w
    rcases hbij_d.2 w with ⟨d, hd⟩
    exact ⟨Quotient.mk (hurwitzPiPowSetoid k) (hurwitzFromDigitsL k d), hd⟩

/-- **Universal Non-Commutative Right `(1 + i)`-Adic `𝔽_4`-Shift Bijection (`hurwitzWordR_bijective`)**:
Exact right-handed counterpart for `T_{u, R}` for EVERY `k : ℕ` and EVERY odd-norm `u`! -/
theorem hurwitzWordR_bijective {u : Hurwitz} (hu : Odd u.norm) (k : ℕ) :
    Function.Bijective (fun d : Fin k → Fin 4 => hurwitzWordR u k (hurwitzFromDigitsR k d)) ∧
    Function.Bijective
      (Quotient.lift (hurwitzWordR u k)
        (fun p q (h : 2 ^ k ∣ (p - q).norm) => (hurwitzWordR_eq_iff_piPow_dvd hu k p q).mpr h) :
        Quotient (hurwitzPiPowSetoid k) → (Fin k → Fin 4)) := by
  have hinj_d : Function.Injective
      (fun d : Fin k → Fin 4 => hurwitzWordR u k (hurwitzFromDigitsR k d)) := by
    intro d₁ d₂ heq
    have hdvd : 2 ^ k ∣ (hurwitzFromDigitsR k d₁ - hurwitzFromDigitsR k d₂).norm :=
      (hurwitzWordR_eq_iff_piPow_dvd hu k _ _).mp heq
    exact (hurwitzFromDigitsR_complete k (hurwitzFromDigitsR k d₁)).unique
      (by rw [sub_self, norm_zero]; exact dvd_zero _) hdvd
  have hbij_d : Function.Bijective
      (fun d : Fin k → Fin 4 => hurwitzWordR u k (hurwitzFromDigitsR k d)) :=
    Finite.injective_iff_bijective.mp hinj_d
  refine ⟨hbij_d, ?_, ?_⟩
  · intro x y hxy
    induction x using Quotient.inductionOn with
    | h p =>
      induction y using Quotient.inductionOn with
      | h q =>
        exact Quotient.sound ((hurwitzWordR_eq_iff_piPow_dvd hu k p q).mp hxy)
  · intro w
    rcases hbij_d.2 w with ⟨d, hd⟩
    exact ⟨Quotient.mk (hurwitzPiPowSetoid k) (hurwitzFromDigitsR k d), hd⟩

end HurwitzCollatzAndAdicBijection

/-!
## Part 3 — Unconditional Infinite-Ring Global Contraction (`N(q) ≤ 5`, `313`-Point Ball)
-/

section HurwitzUnitGlobalContraction

/-- **Universal Hurwitz Unit Lyapunov Contraction (`hurwitzStep_unit_norm_lt`)**:
For EVERY Hurwitz unit `u` (`u.norm = 1`, all `24` units!) and EVERY `q : Hurwitz` with `6 ≤ q.norm`:
`(hurwitzStepL u q).norm < q.norm` AND `(hurwitzStepR u q).norm < q.norm`!
(Pure-integer Cauchy–Schwarz proof with zero reals!) -/
theorem hurwitzStep_unit_norm_lt {u : Hurwitz} (hu : u.norm = 1) {q : Hurwitz} (hq : 6 ≤ q.norm) :
    (hurwitzStepL u q).norm < q.norm ∧ (hurwitzStepR u q).norm < q.norm := by
  have hu_odd : Odd u.norm := by rw [hu]; exact odd_one
  have hbound : ∀ x r : Hurwitz, x.norm = q.norm → r.norm = 1 → Even (x + r).norm →
      (x + r).norm < 2 * q.norm := by
    intro x r hx hr _
    by_contra hge
    have hgeZ : 2 * q.normZ ≤ (x + r).normZ := by
      rw [← norm_cast, ← norm_cast]; omega
    have hcs := normZ_add_cauchy_schwarz x r
    have hxZ : x.normZ = q.normZ := by rw [← norm_cast, ← norm_cast, hx]
    have hrZ : r.normZ = 1 := by rw [← norm_cast, hr]; rfl
    have hqZ : 6 ≤ q.normZ := by rw [← norm_cast]; omega
    rw [hxZ, hrZ] at hcs
    nlinarith
  rcases Nat.even_or_odd q.norm with he | ho
  · have hL : 2 * (hurwitzStepL u q).norm = q.norm := by
      rw [hurwitzStepL_even u he]; exact norm_hurwitzDivL he
    have hR : 2 * (hurwitzStepR u q).norm = q.norm := by
      rw [hurwitzStepR_even u he]; exact norm_hurwitzDivR he
    exact ⟨by omega, by omega⟩
  · have hmod_u : hurwitzModPi u ≠ 0 := by
      intro h0; exact (Nat.not_even_iff_odd.mpr hu_odd) ((hurwitzModPi_eq_zero_iff u).mp h0)
    have hmod_q : hurwitzModPi q ≠ 0 := by
      intro h0; exact (Nat.not_even_iff_odd.mpr ho) ((hurwitzModPi_eq_zero_iff q).mp h0)
    have hmul_ne : ∀ x y : Fin 4, x ≠ 0 → y ≠ 0 → hurwitzF4Mul x y ≠ 0 := by decide
    have hmod_uq : hurwitzModPi (u * q) ≠ 0 := by
      rw [hurwitzModPi_mul]; exact hmul_ne _ _ hmod_u hmod_q
    have hmod_qu : hurwitzModPi (q * u) ≠ 0 := by
      rw [hurwitzModPi_mul]; exact hmul_ne _ _ hmod_q hmod_u
    have hL2 : 2 * (hurwitzStepL u q).norm = (u * q + hurwitzCanonRep (hurwitzModPi (u * q))).norm := by
      have h := congrArg norm (hPi_mul_hurwitzStepL_odd u ho)
      rw [norm_mul, norm_hPi] at h; exact h
    have hR2 : 2 * (hurwitzStepR u q).norm = (q * u + hurwitzCanonRep (hurwitzModPi (q * u))).norm := by
      have h := congrArg norm (hurwitzStepR_odd_mul_hPi u ho)
      rw [norm_mul, norm_hPi, mul_comm] at h; exact h
    have hLlt := hbound (u * q) (hurwitzCanonRep (hurwitzModPi (u * q)))
      (by rw [norm_mul, hu, one_mul]) (hurwitzCanonRep_norm_eq_one hmod_uq)
      (by rw [← hL2]; exact even_two_mul _)
    have hRlt := hbound (q * u) (hurwitzCanonRep (hurwitzModPi (q * u)))
      (by rw [norm_mul, hu, mul_one]) (hurwitzCanonRep_norm_eq_one hmod_qu)
      (by rw [← hR2]; exact even_two_mul _)
    exact ⟨by omega, by omega⟩

/-- **Unconditional Infinite-Ring Global Box Entry (`hurwitzStep_unit_eventually_box5`)**:
For EVERY Hurwitz unit `u` (`u.norm = 1`) and EVERY `q : Hurwitz` in the infinite ring `ℍ_H`,
BOTH `T_{u, L}` and `T_{u, R}` enter `{z | z.norm ≤ 5}` in finitely many steps! -/
theorem hurwitzStep_unit_eventually_box5 {u : Hurwitz} (hu : u.norm = 1) (q : Hurwitz) :
    (∃ k : ℕ, ((hurwitzStepL u)^[k] q).norm ≤ 5) ∧
    (∃ k : ℕ, ((hurwitzStepR u)^[k] q).norm ≤ 5) := by
  constructor
  · generalize hn : q.norm = n
    induction n using Nat.strong_induction_on generalizing q with
    | ind n ih =>
      by_cases h5 : n ≤ 5
      · exact ⟨0, by simpa [hn] using h5⟩
      · have hlt : (hurwitzStepL u q).norm < n := by
          rw [← hn]; exact (hurwitzStep_unit_norm_lt hu (by omega)).1
        obtain ⟨k, hk⟩ := ih (hurwitzStepL u q).norm hlt (hurwitzStepL u q) rfl
        exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
  · generalize hn : q.norm = n
    induction n using Nat.strong_induction_on generalizing q with
    | ind n ih =>
      by_cases h5 : n ≤ 5
      · exact ⟨0, by simpa [hn] using h5⟩
      · have hlt : (hurwitzStepR u q).norm < n := by
          rw [← hn]; exact (hurwitzStep_unit_norm_lt hu (by omega)).2
        obtain ⟨k, hk⟩ := ih (hurwitzStepR u q).norm hlt (hurwitzStepR u q) rfl
        exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

/-- The 9 exact `d`-coordinate slices `[-4, ..., 4]` of the 313-point Hurwitz Lyapunov ball. -/
def hurwitzBox5Ds : List ℤ :=
  [-4, -3, -2, -1, 0, 1, 2, 3, 4]

/-- Pruned enumeration of `{q : Hurwitz | q.d = d ∧ q.norm ≤ 5}` (at most `57` elements per `d`). -/
def hurwitzBox5ForD (d : ℤ) : List Hurwitz :=
  let dd := d * d
  ((intRange (-3) 3).filter fun a => let A := 2 * a + d; A * A + dd ≤ 20).flatMap fun a =>
    let aa := (2 * a + d) * (2 * a + d) + dd
    ((intRange (-3) 3).filter fun b => let B := 2 * b + d; aa + B * B ≤ 20).flatMap fun b =>
      let ab := aa + (2 * b + d) * (2 * b + d)
      ((intRange (-3) 3).filter fun c => let C := 2 * c + d; ab + C * C ≤ 20).map fun c =>
        ⟨a, b, c, d⟩

/-- Pruned complete enumeration of the **313-point Hurwitz Lyapunov ball** `{q | q.norm ≤ 5}`. -/
def hurwitzBox5List : List Hurwitz :=
  hurwitzBox5Ds.flatMap hurwitzBox5ForD

private lemma mem_hurwitzBox5Ds {d : ℤ} : d ∈ hurwitzBox5Ds ↔ -4 ≤ d ∧ d ≤ 4 := by
  unfold hurwitzBox5Ds
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma hurwitzBox5Ds_nodup : hurwitzBox5Ds.Nodup := by decide

theorem mem_hurwitzBox5List (q : Hurwitz) :
    q ∈ hurwitzBox5List ↔ q.norm ≤ 5 := by
  unfold hurwitzBox5List hurwitzBox5ForD
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    mem_intRange, mem_hurwitzBox5Ds]
  constructor
  · rintro ⟨d, _, a, _, b, _, c, ⟨_, h20⟩, rfl⟩
    have h4 := four_mul_normZ ⟨a, b, c, d⟩
    have hz : (⟨a, b, c, d⟩ : Hurwitz).normZ ≤ 5 := by nlinarith
    have hc := norm_cast ⟨a, b, c, d⟩
    omega
  · intro h5
    have h4 := four_mul_normZ q
    have hqZ : q.normZ ≤ 5 := by rw [← norm_cast]; omega
    have h20 : (2 * q.a + q.d) ^ 2 + (2 * q.b + q.d) ^ 2 + (2 * q.c + q.d) ^ 2 + q.d ^ 2 ≤ 20 := by
      linarith
    have hd : -4 ≤ q.d ∧ q.d ≤ 4 := by
      constructor <;> nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d)]
    have ha : -3 ≤ q.a ∧ q.a ≤ 3 := by
      have hsq : (2 * q.a) ^ 2 ≤ 2 * (2 * q.a + q.d) ^ 2 + 2 * q.d ^ 2 := by
        nlinarith [sq_nonneg (2 * q.a + 2 * q.d)]
      constructor <;> nlinarith [sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d)]
    have hb : -3 ≤ q.b ∧ q.b ≤ 3 := by
      have hsq : (2 * q.b) ^ 2 ≤ 2 * (2 * q.b + q.d) ^ 2 + 2 * q.d ^ 2 := by
        nlinarith [sq_nonneg (2 * q.b + 2 * q.d)]
      constructor <;> nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.c + q.d)]
    have hc : -3 ≤ q.c ∧ q.c ≤ 3 := by
      have hsq : (2 * q.c) ^ 2 ≤ 2 * (2 * q.c + q.d) ^ 2 + 2 * q.d ^ 2 := by
        nlinarith [sq_nonneg (2 * q.c + 2 * q.d)]
      constructor <;> nlinarith [sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d)]
    refine ⟨q.d, hd, q.a, ⟨ha, by nlinarith [sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d)]⟩,
      q.b, ⟨hb, by nlinarith [sq_nonneg (2 * q.c + q.d)]⟩, q.c, ⟨hc, by nlinarith⟩, by cases q; rfl⟩

theorem hurwitzBox5List_nodup : hurwitzBox5List.Nodup := by
  unfold hurwitzBox5List hurwitzBox5ForD
  rw [List.nodup_flatMap]
  refine ⟨fun d _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun b _ => ?_, ?_⟩
      · exact List.Nodup.map (fun _ _ h => by injection h)
          (List.Nodup.filter _ (intRange_nodup (-3) 3))
      · refine List.Pairwise.imp_of_mem (fun {b₁ b₂} _ _ hne => ?_)
          (List.Nodup.filter _ (intRange_nodup (-3) 3))
        intro q h1 h2
        simp only [List.mem_map] at h1 h2
        rcases h1 with ⟨c₁, _, rfl⟩
        rcases h2 with ⟨c₂, _, h2⟩
        injection h2 with _ hb _ _
        exact hne hb.symm
    · refine List.Pairwise.imp_of_mem (fun {a₁ a₂} _ _ hne => ?_)
        (List.Nodup.filter _ (intRange_nodup (-3) 3))
      intro q h1 h2
      simp only [List.mem_flatMap, List.mem_map] at h1 h2
      rcases h1 with ⟨_, _, _, _, rfl⟩
      rcases h2 with ⟨_, _, _, _, h2⟩
      injection h2 with ha _ _ _
      exact hne ha.symm
  · refine List.Pairwise.imp_of_mem (fun {d₁ d₂} _ _ hne => ?_) hurwitzBox5Ds_nodup
    intro q h1 h2
    simp only [List.mem_flatMap, List.mem_map] at h1 h2
    rcases h1 with ⟨_, _, _, _, _, _, rfl⟩
    rcases h2 with ⟨_, _, _, _, _, _, h2⟩
    injection h2 with _ _ _ hd
    exact hne hd.symm

theorem hurwitzBox5List_length : hurwitzBox5List.length = 313 := by
  unfold hurwitzBox5List
  rw [List.length_flatMap]
  have hlens : hurwitzBox5Ds.map (fun d => (hurwitzBox5ForD d).length) =
      [7, 32, 33, 56, 57, 56, 33, 32, 7] := by
    simp only [hurwitzBox5Ds, List.map_cons, List.map_nil]
    have h_m4 : (hurwitzBox5ForD (-4)).length = 7 := by decide
    have h_m3 : (hurwitzBox5ForD (-3)).length = 32 := by decide
    have h_m2 : (hurwitzBox5ForD (-2)).length = 33 := by decide
    have h_m1 : (hurwitzBox5ForD (-1)).length = 56 := by decide
    have h_0 : (hurwitzBox5ForD 0).length = 57 := by decide
    have h_p1 : (hurwitzBox5ForD 1).length = 56 := by decide
    have h_p2 : (hurwitzBox5ForD 2).length = 33 := by decide
    have h_p3 : (hurwitzBox5ForD 3).length = 32 := by decide
    have h_p4 : (hurwitzBox5ForD 4).length = 7 := by decide
    rw [h_m4, h_m3, h_m2, h_m1, h_0, h_p1, h_p2, h_p3, h_p4]
  rw [hlens]; decide

private lemma box5_all_of_slices (P : Hurwitz → Bool)
    (hm4 : (hurwitzBox5ForD (-4)).all P = true)
    (hm3 : (hurwitzBox5ForD (-3)).all P = true)
    (hm2 : (hurwitzBox5ForD (-2)).all P = true)
    (hm1 : (hurwitzBox5ForD (-1)).all P = true)
    (h0 : (hurwitzBox5ForD 0).all P = true)
    (hp1 : (hurwitzBox5ForD 1).all P = true)
    (hp2 : (hurwitzBox5ForD 2).all P = true)
    (hp3 : (hurwitzBox5ForD 3).all P = true)
    (hp4 : (hurwitzBox5ForD 4).all P = true) :
    ∀ q ∈ hurwitzBox5List, P q = true := by
  intro q hq
  unfold hurwitzBox5List hurwitzBox5Ds at hq
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨d, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hqd⟩
  · exact List.all_eq_true.mp hm4 q hqd
  · exact List.all_eq_true.mp hm3 q hqd
  · exact List.all_eq_true.mp hm2 q hqd
  · exact List.all_eq_true.mp hm1 q hqd
  · exact List.all_eq_true.mp h0 q hqd
  · exact List.all_eq_true.mp hp1 q hqd
  · exact List.all_eq_true.mp hp2 q hqd
  · exact List.all_eq_true.mp hp3 q hqd
  · exact List.all_eq_true.mp hp4 q hqd

end HurwitzUnitGlobalContraction

/-!
## Part 4 — Stark Non-Commutative `u = j` Left-vs-Right Phase Split (`{0}` vs `[1, 4, 4]`),
## Central/`ω` Profiles, & Expansive `u = 3` Contrast
-/

section PhaseSplitAndExpansiveContrast

/-- Early-stopping pure-kernel reachability check: returns `true` iff `p (f^[k] q) = true`
for some `k ≤ n` (dramatically accelerating kernel `decide` over `hurwitzBox5List`). -/
def reachesIn (f : Hurwitz → Hurwitz) (p : Hurwitz → Bool) : ℕ → Hurwitz → Bool
  | 0, q => p q
  | n + 1, q => if p q then true else reachesIn f p n (f q)

theorem exists_of_reachesIn {f : Hurwitz → Hurwitz} {p : Hurwitz → Bool} {n : ℕ} {q : Hurwitz}
    (h : reachesIn f p n q = true) : ∃ k : ℕ, k ≤ n ∧ p (f^[k] q) = true := by
  induction n generalizing q with
  | zero => exact ⟨0, le_rfl, h⟩
  | succ n ih =>
    unfold reachesIn at h
    cases hp : p q
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k, hkn, hk⟩ := ih h
      exact ⟨k + 1, by omega, by simpa [Function.iterate_succ_apply] using hk⟩
    · exact ⟨0, Nat.zero_le _, hp⟩

/-! ### 4A. STARK NON-COMMUTATIVE PHASE SPLIT AT `u = j` (`{0}` vs `[1, 4, 4]`) -/

/-- First norm-`1` unit `4`-cycle of `T_{j, R}`:
`(-1+i-j+k)/2 → (1-i-j+k)/2 → (1-i+j+k)/2 → (-1+i+j+k)/2 → ...` -/
def jrUnitCycle1 : List Hurwitz :=
  [⟨-1, 0, -1, 1⟩, ⟨0, -1, -1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨-1, 0, 0, 1⟩]

/-- Second norm-`1` unit `4`-cycle of `T_{j, R}`:
`-i → (1-i+j-k)/2 → ω → k → -i`. -/
def jrUnitCycle2 : List Hurwitz :=
  [⟨0, -1, 0, 0⟩, ⟨1, 0, 1, -1⟩, ⟨0, 0, 0, 1⟩, ⟨-1, -1, -1, 2⟩]

/-- Exact 9-element periodic attractor of `T_{j, R}` (`{0} ∪ jrUnitCycle1 ∪ jrUnitCycle2`). -/
def jrAttractor9 : List Hurwitz :=
  0 :: (jrUnitCycle1 ++ jrUnitCycle2)

theorem hurwitzStepL_j_zero : hurwitzStepL hJ 0 = 0 := rfl

private lemma all_of_take_drop {α : Type*} (l : List α) (n : ℕ) (p : α → Bool)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) :
    l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

private lemma stepL_j_box5_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_m1a :
    ((hurwitzBox5ForD (-1)).take 28).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_m1b :
    ((hurwitzBox5ForD (-1)).drop 28).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_0 :
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_p1a :
    ((hurwitzBox5ForD 1).take 28).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_p1b1 :
    (((hurwitzBox5ForD 1).drop 28).take 14).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_p1b2a :
    ((((hurwitzBox5ForD 1).drop 28).drop 14).take 7).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_p1b2b :
    ((((hurwitzBox5ForD 1).drop 28).drop 14).drop 7).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_p2a :
    ((hurwitzBox5ForD 2).take 16).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_p2b :
    ((hurwitzBox5ForD 2).drop 16).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_p3a :
    ((hurwitzBox5ForD 3).take 16).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_p3b :
    ((hurwitzBox5ForD 3).drop 16).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide
private lemma stepL_j_box5_p4 :
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepL hJ) (· == 0) 11) = true := by decide

theorem hurwitzStepL_j_box5_hits_zero :
    ∀ q ∈ hurwitzBox5List, reachesIn (hurwitzStepL hJ) (· == 0) 11 q = true :=
  box5_all_of_slices _
    stepL_j_box5_lo.1 stepL_j_box5_lo.2.1 stepL_j_box5_lo.2.2
    (all_of_take_drop _ 28 _ stepL_j_box5_m1a stepL_j_box5_m1b)
    stepL_j_box5_0
    (all_of_take_drop _ 28 _ stepL_j_box5_p1a
      (all_of_take_drop _ 14 _ stepL_j_box5_p1b1
        (all_of_take_drop _ 7 _ stepL_j_box5_p1b2a stepL_j_box5_p1b2b)))
    (all_of_take_drop _ 16 _ stepL_j_box5_p2a stepL_j_box5_p2b)
    (all_of_take_drop _ 16 _ stepL_j_box5_p3a stepL_j_box5_p3b)
    stepL_j_box5_p4

/-- **GLOBAL UNIQUE FIXED-POINT CONVERGENCE OF `T_{j, L}` (`hurwitzStepL_j_global_zero`)**:
For EVERY `q ∈ ℍ_H` in the infinite Hurwitz ring, `T_{j, L}^[k] q = 0` for some `k : ℕ`! -/
theorem hurwitzStepL_j_global_zero (q : Hurwitz) :
    ∃ k : ℕ, (hurwitzStepL hJ)^[k] q = 0 := by
  obtain ⟨k₁, hk₁⟩ := (hurwitzStep_unit_eventually_box5 norm_hJ q).1
  have hmem : (hurwitzStepL hJ)^[k₁] q ∈ hurwitzBox5List := (mem_hurwitzBox5List _).mpr hk₁
  obtain ⟨k₂, _, hk₂⟩ := exists_of_reachesIn (hurwitzStepL_j_box5_hits_zero _ hmem)
  rw [← Function.iterate_add_apply] at hk₂
  exact ⟨k₂ + k₁, beq_iff_eq.mp hk₂⟩

/-- **`T_{j, L}` Has ONLY ONE Periodic Point (`0`) in All of `ℍ_H`**! -/
theorem hurwitzStepL_j_unique_periodic (q : Hurwitz) {p : ℕ} (hp : 0 < p)
    (hper : (hurwitzStepL hJ)^[p] q = q) : q = 0 := by
  obtain ⟨k, hk⟩ := hurwitzStepL_j_global_zero q
  have hfix : ∀ m : ℕ, (hurwitzStepL hJ)^[m] 0 = 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hurwitzStepL_j_zero]
  have hmul : ∀ t : ℕ, (hurwitzStepL hJ)^[t * p] q = q := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  have heq : (hurwitzStepL hJ)^[k * p] q = 0 := by
    rw [show k * p = (k * p - k) + k by omega, Function.iterate_add_apply, hk, hfix]
  rw [hmul k] at heq
  exact heq

/-- Exact `T_{j, R}` cycle certification: `{0}` is fixed, `jrUnitCycle1` and `jrUnitCycle2` are
two pairwise-disjoint norm-`1` unit `4`-cycles of exact minimal period `4`, and `jrAttractor9`
has exact cardinality `9` with zero duplicates! -/
theorem hurwitzStepR_j_cycles_certified :
    jrAttractor9.Nodup ∧ jrAttractor9.length = 9 ∧
    hurwitzStepR hJ 0 = 0 ∧
    (∀ q ∈ jrUnitCycle1, q.norm = 1 ∧ (hurwitzStepR hJ)^[4] q = q ∧
      hurwitzStepR hJ q ≠ q ∧ (hurwitzStepR hJ)^[2] q ≠ q) ∧
    (∀ q ∈ jrUnitCycle2, q.norm = 1 ∧ (hurwitzStepR hJ)^[4] q = q ∧
      hurwitzStepR hJ q ≠ q ∧ (hurwitzStepR hJ)^[2] q ≠ q) ∧
    (hurwitzStepR hJ ⟨-1, 0, -1, 1⟩ = ⟨0, -1, -1, 1⟩ ∧
     hurwitzStepR hJ ⟨0, -1, -1, 1⟩ = ⟨0, -1, 0, 1⟩ ∧
     hurwitzStepR hJ ⟨0, -1, 0, 1⟩ = ⟨-1, 0, 0, 1⟩ ∧
     hurwitzStepR hJ ⟨-1, 0, 0, 1⟩ = ⟨-1, 0, -1, 1⟩) ∧
    (hurwitzStepR hJ ⟨0, -1, 0, 0⟩ = ⟨1, 0, 1, -1⟩ ∧
     hurwitzStepR hJ ⟨1, 0, 1, -1⟩ = ⟨0, 0, 0, 1⟩ ∧
     hurwitzStepR hJ ⟨0, 0, 0, 1⟩ = ⟨-1, -1, -1, 2⟩ ∧
     hurwitzStepR hJ ⟨-1, -1, -1, 2⟩ = ⟨0, -1, 0, 0⟩) := by
  decide

private lemma stepR_j_box5_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7) = true := by decide
private lemma stepR_j_box5_m1 :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7) = true := by decide
private lemma stepR_j_box5_0 :
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7) = true := by decide
private lemma stepR_j_box5_p1 :
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7) = true := by decide
private lemma stepR_j_box5_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7) = true := by decide

theorem hurwitzStepR_j_box5_hits_attractor :
    ∀ q ∈ hurwitzBox5List,
      reachesIn (hurwitzStepR hJ) (fun z => decide (z ∈ jrAttractor9)) 7 q = true :=
  box5_all_of_slices _
    stepR_j_box5_lo.1 stepR_j_box5_lo.2.1 stepR_j_box5_lo.2.2
    stepR_j_box5_m1 stepR_j_box5_0 stepR_j_box5_p1
    stepR_j_box5_hi.1 stepR_j_box5_hi.2.1 stepR_j_box5_hi.2.2

theorem hurwitzStepR_j_attractor_invariant :
    ∀ q ∈ jrAttractor9, hurwitzStepR hJ q ∈ jrAttractor9 := by
  decide

/-- **GLOBAL `[1, 4, 4]` ATTRACTOR THEOREM FOR `T_{j, R}` (`hurwitzStepR_j_global_attractor`)**:
For EVERY `q ∈ ℍ_H`, `T_{j, R}` enters the exact 9-element `[1, 4, 4]` attractor `jrAttractor9`
in finitely many steps, AND the set of ALL periodic points of `T_{j, R}` in `ℍ_H` is EXACTLY
`jrAttractor9`! -/
theorem hurwitzStepR_j_global_attractor (q : Hurwitz) :
    (∃ k : ℕ, (hurwitzStepR hJ)^[k] q ∈ jrAttractor9) ∧
    ((∃ p : ℕ, 0 < p ∧ (hurwitzStepR hJ)^[p] q = q) ↔ q ∈ jrAttractor9) := by
  have hhit : ∃ k : ℕ, (hurwitzStepR hJ)^[k] q ∈ jrAttractor9 := by
    obtain ⟨k₁, hk₁⟩ := (hurwitzStep_unit_eventually_box5 norm_hJ q).2
    have hmem : (hurwitzStepR hJ)^[k₁] q ∈ hurwitzBox5List := (mem_hurwitzBox5List _).mpr hk₁
    obtain ⟨k₂, _, hk₂⟩ := exists_of_reachesIn (hurwitzStepR_j_box5_hits_attractor _ hmem)
    rw [← Function.iterate_add_apply] at hk₂
    exact ⟨k₂ + k₁, of_decide_eq_true hk₂⟩
  refine ⟨hhit, ?_, ?_⟩
  · rintro ⟨p, hp, hper⟩
    obtain ⟨k, hk⟩ := hhit
    have hinv : ∀ m : ℕ, ∀ z ∈ jrAttractor9, (hurwitzStepR hJ)^[m] z ∈ jrAttractor9 := by
      intro m
      induction m with
      | zero => intro z hz; exact hz
      | succ m ih =>
        intro z hz
        rw [Function.iterate_succ_apply']
        exact hurwitzStepR_j_attractor_invariant _ (ih z hz)
    have hmul : ∀ t : ℕ, (hurwitzStepR hJ)^[t * p] q = q := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
    have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    have hin : (hurwitzStepR hJ)^[k * p] q ∈ jrAttractor9 := by
      rw [show k * p = (k * p - k) + k by omega, Function.iterate_add_apply]
      exact hinv _ _ hk
    rw [hmul k] at hin
    exact hin
  · intro hq
    refine ⟨4, by decide, ?_⟩
    have h4 : ∀ z ∈ jrAttractor9, (hurwitzStepR hJ)^[4] z = z := by decide
    exact h4 q hq

/-- **UNCONDITIONAL NON-CONJUGACY OF `T_{j, L}` AND `T_{j, R}` (`hurwitzStepL_j_not_conjugate_R`)**:
NO bijection `φ : Hurwitz ≃ Hurwitz` can conjugate `T_{j, L}` to `T_{j, R}` (`1` periodic point vs
`9` periodic points — pure non-commutative left-vs-right symmetry breaking!)! -/
theorem hurwitzStepL_j_not_conjugate_R :
    ¬ ∃ φ : Hurwitz ≃ Hurwitz, ∀ q : Hurwitz, φ (hurwitzStepL hJ q) = hurwitzStepR hJ (φ q) := by
  rintro ⟨φ, hconj⟩
  have hiter : ∀ n : ℕ, ∀ q : Hurwitz,
      φ ((hurwitzStepL hJ)^[n] q) = (hurwitzStepR hJ)^[n] (φ q) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ih]
  have hper_R : ∀ z : Hurwitz, (hurwitzStepR hJ)^[4] z = z → φ.symm z = 0 := by
    intro z hz
    have hL4 : (hurwitzStepL hJ)^[4] (φ.symm z) = φ.symm z := by
      apply φ.injective
      rw [hiter 4, φ.apply_symm_apply, hz]
    exact hurwitzStepL_j_unique_periodic (φ.symm z) (by decide) hL4
  have h0 : φ.symm 0 = 0 := hper_R 0 (by decide)
  have hw : φ.symm hOmega = 0 := hper_R hOmega (by decide)
  have h0w : (0 : Hurwitz) = hOmega := φ.symm.injective (h0.trans hw.symm)
  exact (by decide : (0 : Hurwitz) ≠ hOmega) h0w

/-! ### 4B. Central `u = 1` & Order-`6` Unit `u = ω` Global `[1, 1, 1, 1]` Profiles -/

/-- Exact 4-point global fixed-point sets for `T_{1, L}`, `T_{1, R}`, `T_{ω, L}`, `T_{ω, R}`. -/
def oneLFixed4 : List Hurwitz := [0, ⟨0, -1, 0, 0⟩, ⟨1, 0, 1, -1⟩, ⟨1, 1, 1, -1⟩]
def oneRFixed4 : List Hurwitz := [0, ⟨0, -1, 0, 0⟩, ⟨0, -1, -1, 1⟩, ⟨0, 0, -1, 1⟩]
def omegaLFixed4 : List Hurwitz := [0, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 1, -1⟩]
def omegaRFixed4 : List Hurwitz := [0, ⟨-1, -1, -1, 2⟩, ⟨-1, 0, -1, 1⟩, ⟨0, -1, 0, 1⟩]

theorem hurwitz_one_omega_fixed_sets_certified :
    (oneLFixed4.Nodup ∧ oneLFixed4.length = 4 ∧
     oneLFixed4.all (fun z => (hurwitzStepL 1 z == z) && (z.norm ≤ 1)) = true) ∧
    (oneRFixed4.Nodup ∧ oneRFixed4.length = 4 ∧
     oneRFixed4.all (fun z => (hurwitzStepR 1 z == z) && (z.norm ≤ 1)) = true) ∧
    (omegaLFixed4.Nodup ∧ omegaLFixed4.length = 4 ∧
     omegaLFixed4.all (fun z => (hurwitzStepL hOmega z == z) && (z.norm ≤ 1)) = true) ∧
    (omegaRFixed4.Nodup ∧ omegaRFixed4.length = 4 ∧
     omegaRFixed4.all (fun z => (hurwitzStepR hOmega z == z) && (z.norm ≤ 1)) = true) := by
  decide

private lemma stepL_one_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7) = true := by decide
private lemma stepL_one_m1 :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7) = true := by decide
private lemma stepL_one_0 :
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7) = true := by decide
private lemma stepL_one_p1 :
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7) = true := by decide
private lemma stepL_one_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7) = true := by decide

theorem hurwitzStepL_one_box5_hits_fixed :
    ∀ q ∈ hurwitzBox5List,
      reachesIn (hurwitzStepL 1) (fun z => decide (z ∈ oneLFixed4)) 7 q = true :=
  box5_all_of_slices _
    stepL_one_lo.1 stepL_one_lo.2.1 stepL_one_lo.2.2
    stepL_one_m1 stepL_one_0 stepL_one_p1
    stepL_one_hi.1 stepL_one_hi.2.1 stepL_one_hi.2.2

private lemma stepR_one_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7) = true := by decide
private lemma stepR_one_m1 :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7) = true := by decide
private lemma stepR_one_0 :
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7) = true := by decide
private lemma stepR_one_p1 :
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7) = true := by decide
private lemma stepR_one_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7) = true := by decide

theorem hurwitzStepR_one_box5_hits_fixed :
    ∀ q ∈ hurwitzBox5List,
      reachesIn (hurwitzStepR 1) (fun z => decide (z ∈ oneRFixed4)) 7 q = true :=
  box5_all_of_slices _
    stepR_one_lo.1 stepR_one_lo.2.1 stepR_one_lo.2.2
    stepR_one_m1 stepR_one_0 stepR_one_p1
    stepR_one_hi.1 stepR_one_hi.2.1 stepR_one_hi.2.2

private lemma stepL_omega_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9) = true := by decide
private lemma stepL_omega_m1 :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9) = true := by decide
private lemma stepL_omega_0 :
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9) = true := by decide
private lemma stepL_omega_p1 :
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9) = true := by decide
private lemma stepL_omega_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9) = true := by decide

theorem hurwitzStepL_omega_box5_hits_fixed :
    ∀ q ∈ hurwitzBox5List,
      reachesIn (hurwitzStepL hOmega) (fun z => decide (z ∈ omegaLFixed4)) 9 q = true :=
  box5_all_of_slices _
    stepL_omega_lo.1 stepL_omega_lo.2.1 stepL_omega_lo.2.2
    stepL_omega_m1 stepL_omega_0 stepL_omega_p1
    stepL_omega_hi.1 stepL_omega_hi.2.1 stepL_omega_hi.2.2

private lemma stepR_omega_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9) = true := by decide
private lemma stepR_omega_m1 :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9) = true := by decide
private lemma stepR_omega_0 :
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9) = true := by decide
private lemma stepR_omega_p1 :
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9) = true := by decide
private lemma stepR_omega_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9) = true := by decide

theorem hurwitzStepR_omega_box5_hits_fixed :
    ∀ q ∈ hurwitzBox5List,
      reachesIn (hurwitzStepR hOmega) (fun z => decide (z ∈ omegaRFixed4)) 9 q = true :=
  box5_all_of_slices _
    stepR_omega_lo.1 stepR_omega_lo.2.1 stepR_omega_lo.2.2
    stepR_omega_m1 stepR_omega_0 stepR_omega_p1
    stepR_omega_hi.1 stepR_omega_hi.2.1 stepR_omega_hi.2.2

/-- **Global `[1, 1, 1, 1]` Fixed-Point Convergence for `u = 1` & `u = ω` (Both Left & Right)**:
Every `q ∈ ℍ_H` converges to one of the 4 norm-`≤ 1` fixed points under `T_{1, L}`, `T_{1, R}`,
`T_{ω, L}`, and `T_{ω, R}`! -/
theorem hurwitz_one_omega_global_fixed (q : Hurwitz) :
    (∃ k, (hurwitzStepL 1)^[k] q ∈ oneLFixed4) ∧
    (∃ k, (hurwitzStepR 1)^[k] q ∈ oneRFixed4) ∧
    (∃ k, (hurwitzStepL hOmega)^[k] q ∈ omegaLFixed4) ∧
    (∃ k, (hurwitzStepR hOmega)^[k] q ∈ omegaRFixed4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨k₁, hk₁⟩ := (hurwitzStep_unit_eventually_box5 norm_one q).1
    obtain ⟨k₂, _, hk₂⟩ := exists_of_reachesIn
      (hurwitzStepL_one_box5_hits_fixed _ ((mem_hurwitzBox5List _).mpr hk₁))
    rw [← Function.iterate_add_apply] at hk₂
    exact ⟨k₂ + k₁, of_decide_eq_true hk₂⟩
  · obtain ⟨k₁, hk₁⟩ := (hurwitzStep_unit_eventually_box5 norm_one q).2
    obtain ⟨k₂, _, hk₂⟩ := exists_of_reachesIn
      (hurwitzStepR_one_box5_hits_fixed _ ((mem_hurwitzBox5List _).mpr hk₁))
    rw [← Function.iterate_add_apply] at hk₂
    exact ⟨k₂ + k₁, of_decide_eq_true hk₂⟩
  · obtain ⟨k₁, hk₁⟩ := (hurwitzStep_unit_eventually_box5 norm_hOmega q).1
    obtain ⟨k₂, _, hk₂⟩ := exists_of_reachesIn
      (hurwitzStepL_omega_box5_hits_fixed _ ((mem_hurwitzBox5List _).mpr hk₁))
    rw [← Function.iterate_add_apply] at hk₂
    exact ⟨k₂ + k₁, of_decide_eq_true hk₂⟩
  · obtain ⟨k₁, hk₁⟩ := (hurwitzStep_unit_eventually_box5 norm_hOmega q).2
    obtain ⟨k₂, _, hk₂⟩ := exists_of_reachesIn
      (hurwitzStepR_omega_box5_hits_fixed _ ((mem_hurwitzBox5List _).mpr hk₁))
    rw [← Function.iterate_add_apply] at hk₂
    exact ⟨k₂ + k₁, of_decide_eq_true hk₂⟩

/-! ### 4C. Expansive `u = 3` Contrast (`λ = (1/4) log(729/16) > 0` & Power-Saving Growth) -/

/-- Exact `𝔽_4`-adic norm Lyapunov exponent of expansive `u = 3`:
`(1/4) log(1/2) + (3/4) log(9/2) = (1/4) log(729/16) > 0`. -/
noncomputable def hurwitzThreeLyapunov : ℝ :=
  (1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (9 / 2)

theorem hurwitzThreeLyapunov_eq_and_pos :
    hurwitzThreeLyapunov = (1 / 4 : ℝ) * Real.log (729 / 16) ∧
    0 < hurwitzThreeLyapunov := by
  have heq : hurwitzThreeLyapunov = (1 / 4 : ℝ) * Real.log (729 / 16) := by
    unfold hurwitzThreeLyapunov
    have h729 : (729 / 16 : ℝ) = (1 / 2 : ℝ) * (9 / 2 : ℝ) ^ 3 := by norm_num
    rw [h729, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlog : 0 < Real.log (729 / 16 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-- **Unconditional Odd-Step Norm Doubling for `u = 3`**:
For EVERY odd-norm `q : Hurwitz`, BOTH `T_{3, L}` and `T_{3, R}` at least **DOUBLE** `q.norm`! -/
theorem hurwitzStep_three_odd_norm_ge_two_mul {q : Hurwitz} (ho : Odd q.norm) :
    2 * q.norm ≤ (hurwitzStepL hThree q).norm ∧ 2 * q.norm ≤ (hurwitzStepR hThree q).norm := by
  have hq1 : 1 ≤ q.norm := by rcases ho with ⟨m, hm⟩; omega
  have h3_odd : Odd hThree.norm := by rw [norm_hThree]; decide
  have hmod_3 : hurwitzModPi hThree ≠ 0 := by
    intro h0; exact (Nat.not_even_iff_odd.mpr h3_odd) ((hurwitzModPi_eq_zero_iff hThree).mp h0)
  have hmod_q : hurwitzModPi q ≠ 0 := by
    intro h0; exact (Nat.not_even_iff_odd.mpr ho) ((hurwitzModPi_eq_zero_iff q).mp h0)
  have hmul_ne : ∀ x y : Fin 4, x ≠ 0 → y ≠ 0 → hurwitzF4Mul x y ≠ 0 := by decide
  have hbound : ∀ x r : Hurwitz, x.norm = 9 * q.norm → r.norm = 1 →
      4 * q.norm ≤ (x + r).norm := by
    intro x r hx hr
    by_contra hlt
    have hltZ : (x + r).normZ < 4 * q.normZ := by rw [← norm_cast, ← norm_cast]; omega
    have hcs := normZ_add_cauchy_schwarz x r
    have hxZ : x.normZ = 9 * q.normZ := by rw [← norm_cast, ← norm_cast, hx]; push_cast; rfl
    have hrZ : r.normZ = 1 := by rw [← norm_cast, hr]; rfl
    have hqZ : 1 ≤ q.normZ := by rw [← norm_cast]; omega
    rw [hxZ, hrZ] at hcs
    nlinarith
  have hL2 : 2 * (hurwitzStepL hThree q).norm =
      (hThree * q + hurwitzCanonRep (hurwitzModPi (hThree * q))).norm := by
    have h := congrArg norm (hPi_mul_hurwitzStepL_odd hThree ho)
    rw [norm_mul, norm_hPi] at h; exact h
  have hR2 : 2 * (hurwitzStepR hThree q).norm =
      (q * hThree + hurwitzCanonRep (hurwitzModPi (q * hThree))).norm := by
    have h := congrArg norm (hurwitzStepR_odd_mul_hPi hThree ho)
    rw [norm_mul, norm_hPi, mul_comm] at h; exact h
  have hL4 := hbound (hThree * q) (hurwitzCanonRep (hurwitzModPi (hThree * q)))
    (by rw [norm_mul, norm_hThree])
    (hurwitzCanonRep_norm_eq_one (by rw [hurwitzModPi_mul]; exact hmul_ne _ _ hmod_3 hmod_q))
  have hR4 := hbound (q * hThree) (hurwitzCanonRep (hurwitzModPi (q * hThree)))
    (by rw [norm_mul, norm_hThree, mul_comm])
    (hurwitzCanonRep_norm_eq_one (by rw [hurwitzModPi_mul]; exact hmul_ne _ _ hmod_q hmod_3))
  exact ⟨by omega, by omega⟩

/-- Number of nonzero (`odd-norm`) digits in an `𝔽_4`-word `w : Fin k → Fin 4`. -/
def f4OddCount {k : ℕ} (w : Fin k → Fin 4) : ℕ :=
  (Finset.univ.filter fun j : Fin k => w j ≠ 0).card

/-- Number of zero (`even-norm`) digits in an `𝔽_4`-word `w : Fin k → Fin 4`. -/
def f4EvenCount {k : ℕ} (w : Fin k → Fin 4) : ℕ :=
  (Finset.univ.filter fun j : Fin k => w j = 0).card

theorem f4OddCount_add_evenCount {k : ℕ} (w : Fin k → Fin 4) :
    f4OddCount w + f4EvenCount w = k := by
  unfold f4OddCount f4EvenCount
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ j : Fin k, (if w j ≠ 0 then 1 else 0) + (if w j = 0 then 1 else 0) = 1 := fun j => by
    by_cases h : w j = 0 <;> simp [h]
  rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  simp

/-- Exact `k`-step norm lower bound for `T_{3, L}` and `T_{3, R}` in terms of `f4OddCount`:
`2 ^ oddCount * q.norm ≤ 2 ^ evenCount * (T_3^[k] q).norm`! -/
theorem hurwitzStep_three_iter_norm_bound (k : ℕ) (q : Hurwitz) :
    2 ^ f4OddCount (hurwitzWordL hThree k q) * q.norm ≤
      2 ^ f4EvenCount (hurwitzWordL hThree k q) * ((hurwitzStepL hThree)^[k] q).norm ∧
    2 ^ f4OddCount (hurwitzWordR hThree k q) * q.norm ≤
      2 ^ f4EvenCount (hurwitzWordR hThree k q) * ((hurwitzStepR hThree)^[k] q).norm := by
  have haux : ∀ (step : Hurwitz → Hurwitz),
      (∀ z, Even z.norm → 2 * (step z).norm = z.norm) →
      (∀ z, Odd z.norm → 2 * z.norm ≤ (step z).norm) →
      ∀ n z,
        2 ^ f4OddCount (fun j : Fin n => hurwitzModPi (step^[j.1] z)) * z.norm ≤
        2 ^ f4EvenCount (fun j : Fin n => hurwitzModPi (step^[j.1] z)) * (step^[n] z).norm := by
    intro step hev_step hodd_step n
    induction n with
    | zero =>
      intro z
      simp [f4OddCount, f4EvenCount]
    | succ n ih =>
      intro z
      set w : Fin (n + 1) → Fin 4 := fun j => hurwitzModPi (step^[j.1] z)
      set w' : Fin n → Fin 4 := fun j => hurwitzModPi (step^[j.1] (step z))
      have hw_tail : ∀ j : Fin n, w j.succ = w' j := fun j => by
        simp [w, w', Function.iterate_succ_apply]
      have hcard_split : ∀ (P : Fin 4 → Prop) [DecidablePred P],
          (Finset.univ.filter fun j : Fin (n + 1) => P (w j)).card =
          (if P (w 0) then 1 else 0) + (Finset.univ.filter fun j : Fin n => P (w' j)).card := by
        intro P _
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp [hw_tail]
      have hodd_split : f4OddCount w = (if w 0 ≠ 0 then 1 else 0) + f4OddCount w' :=
        hcard_split (fun x => x ≠ 0)
      have heven_split : f4EvenCount w = (if w 0 = 0 then 1 else 0) + f4EvenCount w' :=
        hcard_split (fun x => x = 0)
      have hih := ih (step z)
      rw [Function.iterate_succ_apply]
      rcases Nat.even_or_odd z.norm with hz_ev | hz_odd
      · have hw0 : w 0 = 0 := (hurwitzModPi_eq_zero_iff z).mpr hz_ev
        rw [hodd_split, heven_split, hw0]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        rw [add_comm 1, pow_succ', mul_assoc, ← hev_step z hz_ev]
        calc 2 ^ f4OddCount w' * (2 * (step z).norm)
            = 2 * (2 ^ f4OddCount w' * (step z).norm) := by ring
          _ ≤ 2 * (2 ^ f4EvenCount w' * (step^[n] (step z)).norm) := Nat.mul_le_mul_left 2 hih
      · have hw0 : w 0 ≠ 0 := by
          intro h0; exact (Nat.not_even_iff_odd.mpr hz_odd) ((hurwitzModPi_eq_zero_iff z).mp h0)
        rw [hodd_split, heven_split]
        simp only [hw0, ne_eq, not_false_eq_true, ↓reduceIte, zero_add]
        rw [add_comm 1, pow_succ', mul_assoc]
        calc 2 * (2 ^ f4OddCount w' * z.norm)
            = 2 ^ f4OddCount w' * (2 * z.norm) := by ring
          _ ≤ 2 ^ f4OddCount w' * (step z).norm := Nat.mul_le_mul_left _ (hodd_step z hz_odd)
          _ ≤ 2 ^ f4EvenCount w' * (step^[n] (step z)).norm := hih
  refine ⟨haux (hurwitzStepL hThree)
      (fun z he => by rw [hurwitzStepL_even hThree he]; exact norm_hurwitzDivL he)
      (fun z ho => (hurwitzStep_three_odd_norm_ge_two_mul ho).1) k q,
    haux (hurwitzStepR hThree)
      (fun z he => by rw [hurwitzStepR_even hThree he]; exact norm_hurwitzDivR he)
      (fun z ho => (hurwitzStep_three_odd_norm_ge_two_mul ho).2) k q⟩

/-- Exact generating-function identity `∑_{w : Fin k → Fin 4} 2^(f4EvenCount w) = 5^k`. -/
private lemma sum_two_pow_f4EvenCount (k : ℕ) :
    ∑ w : Fin k → Fin 4, (2 : ℝ) ^ f4EvenCount w = (5 : ℝ) ^ k := by
  have hprod : ∀ w : Fin k → Fin 4,
      (2 : ℝ) ^ f4EvenCount w = ∏ j : Fin k, (if w j = 0 then (2 : ℝ) else 1) := by
    intro w
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (c : Fin 4) => if c = 0 then (2 : ℝ) else 1)]
  have hinner : ∑ c : Fin 4, (if c = 0 then (2 : ℝ) else 1) = 5 := by
    rw [Fin.sum_univ_four]; norm_num
  simp [hinner]

/-- **Power-Saving `𝔽_4`-Adic Exponential Norm Expansion for `u = 3`
(`hurwitzThree_power_saving_expansion`)**:
For EVERY `k : ℕ` (for BOTH `T_{3, L}` and `T_{3, R}`):
1. On EVERY good `P_2^k`-coset (`5 * f4OddCount > 3 * k`), EVERY `q` in that coset enjoys strict
   exponential norm growth `2^(k / 5) * q.norm ≤ (T_3^[k] q).norm`;
2. The bad-coset fraction `|bad| / 4^k` decays exponentially via the explicit power-saving bound
   `((|bad| : ℝ) / 4^k)^5 ≤ (3125 / 4096)^k` (`3125 / 4096 < 1`)! -/
theorem hurwitzThree_power_saving_expansion (k : ℕ) :
    let badL := Finset.univ.filter fun d : Fin k → Fin 4 =>
      5 * f4OddCount (hurwitzWordL hThree k (hurwitzFromDigitsL k d)) ≤ 3 * k
    let badR := Finset.univ.filter fun d : Fin k → Fin 4 =>
      5 * f4OddCount (hurwitzWordR hThree k (hurwitzFromDigitsR k d)) ≤ 3 * k
    (∀ d : Fin k → Fin 4, d ∉ badL → ∀ q : Hurwitz, 2 ^ k ∣ (q - hurwitzFromDigitsL k d).norm →
      2 ^ (k / 5) * q.norm ≤ ((hurwitzStepL hThree)^[k] q).norm) ∧
    (∀ d : Fin k → Fin 4, d ∉ badR → ∀ q : Hurwitz, 2 ^ k ∣ (q - hurwitzFromDigitsR k d).norm →
      2 ^ (k / 5) * q.norm ≤ ((hurwitzStepR hThree)^[k] q).norm) ∧
    ((badL.card : ℝ) / (4 : ℝ) ^ k) ^ 5 ≤ (3125 / 4096 : ℝ) ^ k ∧
    ((badR.card : ℝ) / (4 : ℝ) ^ k) ^ 5 ≤ (3125 / 4096 : ℝ) ^ k := by
  have h3_odd : Odd hThree.norm := by rw [norm_hThree]; decide
  -- Pure Chernoff / Markov count bound on `Fin k → Fin 4`:
  have hbad_word :
      ((Finset.univ.filter fun w : Fin k → Fin 4 => 5 * f4OddCount w ≤ 3 * k).card : ℝ) ^ 5 *
        (4 : ℝ) ^ k ≤ (3125 : ℝ) ^ k := by
    set S := Finset.univ.filter fun w : Fin k → Fin 4 => 5 * f4OddCount w ≤ 3 * k
    set c : ℝ := (4 : ℝ) ^ ((k : ℝ) / 5)
    have hc_nonneg : 0 ≤ c := by positivity
    have hc_pow : c ^ 5 = (4 : ℝ) ^ k := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hexp : (k : ℝ) / 5 * (5 : ℕ) = (k : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hmem_ge : ∀ w ∈ S, c ≤ (2 : ℝ) ^ f4EvenCount w := by
      intro w hw
      have hodd_le : 5 * f4OddCount w ≤ 3 * k := (Finset.mem_filter.mp hw).2
      have hsum := f4OddCount_add_evenCount w
      have hev_ge : 2 * k ≤ 5 * f4EvenCount w := by omega
      have hpow5 : c ^ 5 ≤ ((2 : ℝ) ^ f4EvenCount w) ^ 5 := by
        rw [hc_pow, ← pow_mul]
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
        rw [h4]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      by_contra hlt
      have h1 : (2 : ℝ) ^ f4EvenCount w < c := lt_of_not_ge hlt
      have h2 : ((2 : ℝ) ^ f4EvenCount w) ^ 5 < c ^ 5 :=
        pow_lt_pow_left₀ h1 (by positivity) (by decide)
      linarith
    have hsum_le : (S.card : ℝ) * c ≤ (5 : ℝ) ^ k := by
      calc (S.card : ℝ) * c
          = ∑ _w ∈ S, c := by simp
        _ ≤ ∑ w ∈ S, (2 : ℝ) ^ f4EvenCount w := Finset.sum_le_sum hmem_ge
        _ ≤ ∑ w : Fin k → Fin 4, (2 : ℝ) ^ f4EvenCount w :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
        _ = (5 : ℝ) ^ k := sum_two_pow_f4EvenCount k
    have h5pow := pow_le_pow_left₀ (by positivity : 0 ≤ (S.card : ℝ) * c) hsum_le 5
    rw [mul_pow, hc_pow, ← pow_mul] at h5pow
    have h3125 : (5 : ℝ) ^ (k * 5) = (3125 : ℝ) ^ k := by
      rw [mul_comm, pow_mul]; norm_num
    rwa [h3125] at h5pow
  have hfrac_bound : ∀ bad : Finset (Fin k → Fin 4),
      bad.card = (Finset.univ.filter fun w : Fin k → Fin 4 => 5 * f4OddCount w ≤ 3 * k).card →
      ((bad.card : ℝ) / (4 : ℝ) ^ k) ^ 5 ≤ (3125 / 4096 : ℝ) ^ k := by
    intro bad hcard
    rw [hcard, div_pow, div_pow]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have h46 : ((4 : ℝ) ^ k) ^ 5 * (4 : ℝ) ^ k = (4096 : ℝ) ^ k := by
      rw [← pow_mul, ← pow_add, show k * 5 + k = 6 * k by omega, pow_mul]; norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((Finset.univ.filter fun w : Fin k → Fin 4 => 5 * f4OddCount w ≤ 3 * k).card : ℝ) ^ 5 *
          (4096 : ℝ) ^ k
        = ((Finset.univ.filter fun w : Fin k → Fin 4 => 5 * f4OddCount w ≤ 3 * k).card : ℝ) ^ 5 *
          (((4 : ℝ) ^ k) ^ 5 * (4 : ℝ) ^ k) := by rw [h46]
      _ = (((Finset.univ.filter fun w : Fin k → Fin 4 => 5 * f4OddCount w ≤ 3 * k).card : ℝ) ^ 5 *
          (4 : ℝ) ^ k) * ((4 : ℝ) ^ k) ^ 5 := by ring
      _ ≤ (3125 : ℝ) ^ k * ((4 : ℝ) ^ k) ^ 5 :=
          mul_le_mul_of_nonneg_right hbad_word (by positivity)
  have hcard_bij : ∀ (f : (Fin k → Fin 4) → (Fin k → Fin 4)), Function.Bijective f →
      (Finset.univ.filter fun d : Fin k → Fin 4 => 5 * f4OddCount (f d) ≤ 3 * k).card =
      (Finset.univ.filter fun w : Fin k → Fin 4 => 5 * f4OddCount w ≤ 3 * k).card := by
    intro f hf
    refine Finset.card_nbij f ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd
    · intro d₁ _ d₂ _ h; exact hf.1 h
    · intro w hw
      rcases hf.2 w with ⟨d, rfl⟩
      exact ⟨d, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw, rfl⟩
  dsimp only
  refine ⟨?_, ?_,
    hfrac_bound _ (hcard_bij _ (hurwitzWordL_bijective h3_odd k).1),
    hfrac_bound _ (hcard_bij _ (hurwitzWordR_bijective h3_odd k).1)⟩
  · intro d hd q hq
    have hgt : 3 * k < 5 * f4OddCount (hurwitzWordL hThree k (hurwitzFromDigitsL k d)) := by
      have := Finset.mem_filter.not.mp hd; simp at this; omega
    have hweq : hurwitzWordL hThree k q = hurwitzWordL hThree k (hurwitzFromDigitsL k d) :=
      (hurwitzWordL_eq_iff_piPow_dvd h3_odd k q _).mpr hq
    rw [← hweq] at hgt
    have hsum := f4OddCount_add_evenCount (hurwitzWordL hThree k q)
    have hgap : f4EvenCount (hurwitzWordL hThree k q) + k / 5 ≤
        f4OddCount (hurwitzWordL hThree k q) := by omega
    have hiter := (hurwitzStep_three_iter_norm_bound k q).1
    have hpow_le : 2 ^ f4EvenCount (hurwitzWordL hThree k q) * 2 ^ (k / 5) ≤
        2 ^ f4OddCount (hurwitzWordL hThree k q) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hgap
    have hmul : 2 ^ f4EvenCount (hurwitzWordL hThree k q) * (2 ^ (k / 5) * q.norm) ≤
        2 ^ f4EvenCount (hurwitzWordL hThree k q) * ((hurwitzStepL hThree)^[k] q).norm := by
      calc 2 ^ f4EvenCount (hurwitzWordL hThree k q) * (2 ^ (k / 5) * q.norm)
          = (2 ^ f4EvenCount (hurwitzWordL hThree k q) * 2 ^ (k / 5)) * q.norm := by ring
        _ ≤ 2 ^ f4OddCount (hurwitzWordL hThree k q) * q.norm := Nat.mul_le_mul_right _ hpow_le
        _ ≤ 2 ^ f4EvenCount (hurwitzWordL hThree k q) * ((hurwitzStepL hThree)^[k] q).norm := hiter
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)
  · intro d hd q hq
    have hgt : 3 * k < 5 * f4OddCount (hurwitzWordR hThree k (hurwitzFromDigitsR k d)) := by
      have := Finset.mem_filter.not.mp hd; simp at this; omega
    have hweq : hurwitzWordR hThree k q = hurwitzWordR hThree k (hurwitzFromDigitsR k d) :=
      (hurwitzWordR_eq_iff_piPow_dvd h3_odd k q _).mpr hq
    rw [← hweq] at hgt
    have hsum := f4OddCount_add_evenCount (hurwitzWordR hThree k q)
    have hgap : f4EvenCount (hurwitzWordR hThree k q) + k / 5 ≤
        f4OddCount (hurwitzWordR hThree k q) := by omega
    have hiter := (hurwitzStep_three_iter_norm_bound k q).2
    have hpow_le : 2 ^ f4EvenCount (hurwitzWordR hThree k q) * 2 ^ (k / 5) ≤
        2 ^ f4OddCount (hurwitzWordR hThree k q) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hgap
    have hmul : 2 ^ f4EvenCount (hurwitzWordR hThree k q) * (2 ^ (k / 5) * q.norm) ≤
        2 ^ f4EvenCount (hurwitzWordR hThree k q) * ((hurwitzStepR hThree)^[k] q).norm := by
      calc 2 ^ f4EvenCount (hurwitzWordR hThree k q) * (2 ^ (k / 5) * q.norm)
          = (2 ^ f4EvenCount (hurwitzWordR hThree k q) * 2 ^ (k / 5)) * q.norm := by ring
        _ ≤ 2 ^ f4OddCount (hurwitzWordR hThree k q) * q.norm := Nat.mul_le_mul_right _ hpow_le
        _ ≤ 2 ^ f4EvenCount (hurwitzWordR hThree k q) * ((hurwitzStepR hThree)^[k] q).norm := hiter
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)

end PhaseSplitAndExpansiveContrast

/-!
## Part 5 — Master Capstone Theorem
-/

section HurwitzMasterCapstone

/-- **Master Capstone Theorem (`hurwitz_quaternion_collatz_master`)**:
Unites all four pillars of Non-Commutative Hurwitz & Lipschitz Quaternion Collatz Dynamics:
1. **Non-Commutative Hurwitz Ring (`24` Units vs `8` Lipschitz Units) & Residue-Field Dichotomy**:
   `i * j = k ≠ j * i`, exact `24`-unit Hurwitz group vs `8`-unit Lipschitz group,
   `π ∣_L q ↔ π ∣_R q ↔ Even q.norm` in `ℍ_H` with exact finite-field residue homomorphism
   `ℍ_H → 𝔽_4`, contrasting with the Lipschitz witness `1 + j` (even norm `2`, non-Lipschitz
   distinct left/right quotients, nonzero nilpotent `(1 + j)^2 ∈ P_2^L`);
2. **Universal Non-Commutative `(1 + i)`-Adic `𝔽_4`-Shift Bijection**:
   For EVERY `k : ℕ` and EVERY odd-norm `u`, BOTH `T_{u, L}` and `T_{u, R}` induce exact
   bijections `ℍ_H / P_2^k ≃ (Fin k → Fin 4)`;
3. **Unconditional Infinite-Ring Global Contraction (`N ≤ 5`, `313`-Point Ball) for ALL `24` Units**:
   `6 ≤ q.norm → (T_{u, L} q).norm < q.norm ∧ (T_{u, R} q).norm < q.norm` and finite-time global
   box entry into the exact `313`-element Lyapunov ball `hurwitzBox5List`;
4. **Stark Non-Commutative `u = j` Left-vs-Right Phase Split (`{0}` vs `[1, 4, 4]`), Non-Conjugacy,
   & Expansive `u = 3` Contrast**:
   `T_{j, L}` globally converges to unique fixed point `{0}`, `T_{j, R}` splits globally into
   exact `[1, 4, 4]` (`{0}` + two unit `4`-cycles), `T_{j, L}` and `T_{j, R}` are unconditionally
   NON-CONJUGATE on `ℍ_H`, `u = 1` & `u = ω` give global `[1, 1, 1, 1]` on both sides, and
   expansive `u = 3` has `hurwitzThreeLyapunov = (1/4) log(729/16) > 0` with power-saving
   `𝔽_4`-adic exponential norm expansion! -/
theorem hurwitz_quaternion_collatz_master :
    -- (1) Non-commutative Hurwitz ring, 24 vs 8 units, & Lipschitz vs Hurwitz dichotomy
    ((hI * hJ = hK ∧ hJ * hI = -hK ∧ hI * hJ ≠ hJ * hI) ∧
     (hurwitzUnits24List.Nodup ∧ hurwitzUnits24List.length = 24 ∧
      ∀ q : Hurwitz, q ∈ hurwitzUnits24List ↔ q.norm = 1) ∧
     (lipschitzUnits8List.Nodup ∧ lipschitzUnits8List.length = 8 ∧
      ∀ q : Hurwitz, q ∈ lipschitzUnits8List ↔ q.IsLipschitz ∧ q.norm = 1) ∧
     (∀ q : Hurwitz, ((∃ r, hPi * r = q) ↔ Even q.norm) ∧ ((∃ r, r * hPi = q) ↔ Even q.norm)) ∧
     (∀ p q : Hurwitz, hurwitzModPi (p * q) = hurwitzF4Mul (hurwitzModPi p) (hurwitzModPi q)) ∧
     (let q := (1 : Hurwitz) + hJ
      q.IsLipschitz ∧ q.norm = 2 ∧
      (¬ ∃ r : Hurwitz, r.IsLipschitz ∧ hPi * r = q) ∧
      (¬ ∃ r : Hurwitz, r.IsLipschitz ∧ r * hPi = q) ∧
      hurwitzDivL q ≠ hurwitzDivR q)) ∧
    -- (2) Universal non-commutative (1 + i)-adic F_4-shift bijection (left & right, all k, all odd-norm u)
    (∀ u : Hurwitz, Odd u.norm → ∀ k : ℕ,
      Function.Bijective (fun d : Fin k → Fin 4 => hurwitzWordL u k (hurwitzFromDigitsL k d)) ∧
      Function.Bijective (fun d : Fin k → Fin 4 => hurwitzWordR u k (hurwitzFromDigitsR k d))) ∧
    -- (3) Unconditional infinite-ring Lyapunov contraction to the 313-point ball for all 24 units
    ((hurwitzBox5List.Nodup ∧ hurwitzBox5List.length = 313 ∧
      ∀ q : Hurwitz, q ∈ hurwitzBox5List ↔ q.norm ≤ 5) ∧
     (∀ u : Hurwitz, u.norm = 1 → ∀ q : Hurwitz, 6 ≤ q.norm →
      (hurwitzStepL u q).norm < q.norm ∧ (hurwitzStepR u q).norm < q.norm) ∧
     (∀ u : Hurwitz, u.norm = 1 → ∀ q : Hurwitz,
      (∃ k, ((hurwitzStepL u)^[k] q).norm ≤ 5) ∧ (∃ k, ((hurwitzStepR u)^[k] q).norm ≤ 5))) ∧
    -- (4) Stark non-commutative u = j Left-vs-Right phase split, non-conjugacy, & expansive u = 3
    ((∀ q : Hurwitz, ∃ k, (hurwitzStepL hJ)^[k] q = 0) ∧
     (∀ q : Hurwitz, (∃ k, (hurwitzStepR hJ)^[k] q ∈ jrAttractor9) ∧
      ((∃ p, 0 < p ∧ (hurwitzStepR hJ)^[p] q = q) ↔ q ∈ jrAttractor9)) ∧
     (jrAttractor9.Nodup ∧ jrAttractor9.length = 9) ∧
     (¬ ∃ φ : Hurwitz ≃ Hurwitz, ∀ q : Hurwitz, φ (hurwitzStepL hJ q) = hurwitzStepR hJ (φ q)) ∧
     (hurwitzThreeLyapunov = (1 / 4 : ℝ) * Real.log (729 / 16) ∧ 0 < hurwitzThreeLyapunov)) :=
  ⟨⟨noncommutative_ij,
    ⟨hurwitzUnits24List_nodup_and_length.1, hurwitzUnits24List_nodup_and_length.2,
     mem_hurwitzUnits24List⟩,
    ⟨lipschitzUnits8List_nodup_and_length.1, lipschitzUnits8List_nodup_and_length.2,
     mem_lipschitzUnits8List⟩,
    hurwitz_pi_dvd_iff_even_norm,
    hurwitzModPi_mul,
    ⟨lipschitz_vs_hurwitz_dichotomy.1, lipschitz_vs_hurwitz_dichotomy.2.1,
     lipschitz_vs_hurwitz_dichotomy.2.2.1, lipschitz_vs_hurwitz_dichotomy.2.2.2.1,
     lipschitz_vs_hurwitz_dichotomy.2.2.2.2.2.2.1⟩⟩,
   fun _ hu k => ⟨(hurwitzWordL_bijective hu k).1, (hurwitzWordR_bijective hu k).1⟩,
   ⟨⟨hurwitzBox5List_nodup, hurwitzBox5List_length, mem_hurwitzBox5List⟩,
    fun _ hu _ hq => hurwitzStep_unit_norm_lt hu hq,
    fun _ hu q => hurwitzStep_unit_eventually_box5 hu q⟩,
   ⟨hurwitzStepL_j_global_zero,
    hurwitzStepR_j_global_attractor,
    ⟨hurwitzStepR_j_cycles_certified.1, hurwitzStepR_j_cycles_certified.2.1⟩,
    hurwitzStepL_j_not_conjugate_R,
    hurwitzThreeLyapunov_eq_and_pos⟩⟩

end HurwitzMasterCapstone

end HurwitzRingAndDichotomy

end

