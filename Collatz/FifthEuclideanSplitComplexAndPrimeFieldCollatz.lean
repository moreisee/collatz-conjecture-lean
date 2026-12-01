module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.FunctionFieldAndCyclotomicCollatz
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# The 5th Norm-Euclidean Ring `ℤ[(1 + √-11)/2]`, Non-Euclidean `ℤ[√-5]` (`h = 2`) Norm Obstruction,
# Split-Complex `ℤ[j]/(j² - 1)` Transverse Contraction, and Universal Finite-Field Polynomial Collatz Breakdown

This standalone algebraic-dynamics module proves four unconditional Collatz classification and
obstruction theorems with **ZERO floating-point arithmetic, ZERO real square roots or logarithms,
and default Lean heartbeats**, on strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`):

1. **§1. The 5th & Final Norm-Euclidean Imaginary Quadratic Ring `ℤ[(1 + √-11)/2]`**:
   - Exact ring `Z11Int` (`ω² = ω - 3`, `N(a + b ω) = a² + a b + 3 b²`, discriminant `-11`),
     pure-`ℤ` multiplicativity, and exact Cauchy-Schwarz identity
     `4 N(z) N(w) - (N(z + w) - N(z) - N(w))² = 11 (a d - b c)² ≥ 0`.
   - **Model A (`π = ω`, `N = 3`, `𝔽_3` reps `{0, 1, -1}`)**:
     * Units `u = ±1`: strict 1-step descent `4 N(T z) ≤ 3 N(z)` for ALL `N(z) ≥ 4`, collapsing all
       of `Z11Int` into the exact `7`-point disk `{N ≤ 3}` where EVERY point reaches the UNIQUE
       fixed point `(0, 0)` in `≤ 2` steps (global logarithmic termination bound).
     * Non-unit certified dynamics: `u = 1 - ω` (`{0}` + minimal `2`-cycle `(-1, 0)`), `u = 2`
       (minimal `5`-cycle `(-1, 0)`), `u = -2` (minimal `5`-cycle `(-5, -1)` & minimal `10`-cycle
       `(-3, 1)`), and subcritical `u = 1 + ω` (`N = 5`, three fixed points `(0, 0), (±1, 0)`).
   - **Model B (`π = 2` inert, `N = 4`, `𝔽_4` minimal reps `{0, 1, ω, 1 - ω}` with `N ≤ 3`)**:
     * **Four Non-Unit Unique-Fixed-Point Global Contraction Champions**: for ALL FOUR norm-`3`
       multipliers `u ∈ {ω, -ω, 1 - ω, ω - 1}`, pure-`ℤ` inequality `N² - 42 N + 9 > 0` proves
       strict 1-step descent for ALL `N ≥ 42` and exponential decay `16 N(T z) ≤ 15 N(z)` for ALL
       `N ≥ 72`, while pure-kernel verification on the exact `75`-point disk `{N ≤ 41}` proves EVERY
       point reaches the **UNIQUE fixed point `(0, 0)`** in `≤ 11` (`ω, 1 - ω`) or `≤ 15` (`-ω, ω - 1`)
       steps, giving explicit logarithmic global termination `≤ 16 · Nat.log 2 (N(z) + 1) + 45`!
     * Units `u = ±1`: strict descent for `N ≥ 4` onto the `7`-point disk `{N ≤ 3}` (`u = -1 → {0}`
       uniquely; `u = 1 → {0, 1, ω, 1 - ω}`).

2. **§2. Non-Euclidean `ℤ[√-5]` (`h = 2`) `2`-Adic Fixed-Point Norm Obstruction & Ideal Toggle `257`-Cycle**:
   - Exact ring `Z5Int` (`θ² = -5`, `N(a + b θ) = a² + 5 b²`), non-principality obstruction
     `∀ z, z5Norm z ≠ 2` (ruling out single-element division by `𝔭 = (2, 1 + √-5)`).
   - Units `u = ±1`: exact 1-step global contraction for ALL `N ≥ 7` onto the `11`-point disk
     `{N ≤ 6}` (`u = -1 → {0}` uniquely; `u = 1 → {0, 1, θ, 1 + θ}`).
   - **Arbitrary-Length Strict Norm Growth No-Go for `u = √-5` (`N = 5 > 4`)**: via the exact
     `2`-adic fixed-point recurrence `9 · T(z) - (2 + √-5) = (√-5 / 2) · (9 z - (2 + √-5))`,
     for EVERY horizon `k ≥ 1` and EVERY box bound `B : ℕ`, there exists `z₀ : Z5Int` with
     `z5Norm z₀ ≥ B` whose norm grows STRICTLY for `k` consecutive steps (`∀ j < k, N(T^j z₀) < N(T^{j+1} z₀)`),
     ruling out ANY fixed-`k`-step norm Lyapunov proof! Plus concrete `20`-step witness
     `z₀ = (1514610, 233017)` (`100 · N(T^{20} z₀) > 8673 · N(z₀)`), standard `14`-cycle `(-7, -3)`,
     and exact pure-kernel **`257`-cycle** at `(-8825, -1117)` under the ideal-class toggle
     `x ↦ (1 + √-5) x / 2` on `𝔭 \ (2)`!

3. **§3. Split-Complex `ℤ[j]/(j² - 1)` Transverse Contraction & Exact `3x + 1` Diagonal Isomorphism**:
   - Exact ring `SplitComplex` (`j² = 1`), diagonal ring homomorphism `φ(a + b j) = (a + b, a - b)`
     mapping `u = 2 + j ↦ (3, 1)`.
   - **3-Line Unconditional Transverse Contraction Theorem**: `v(z) := |a - b|` satisfies
     `v(T z) ≤ (v z + 1) / 2` (`< v z` for all `v z ≥ 2`), collapsing EVERY orbit into the band
     `|a - b| ≤ 1` in `≤ Nat.clog 2 (v z)` steps!
   - **Exact Diagonal Isomorphism**: on `a = b`, `splitIter k ⟨a, a⟩ = ⟨compIterInt k a, compIterInt k a⟩`
     for all `a : ℤ`, yielding `CollatzConjecture ↔ ∀ n > 0, ∃ k, splitIter k ⟨n, n⟩ = ⟨1, 1⟩`!
   - Exact certification of all `7` cycles (`4` fixed `(0,0), (-1,-1), (-1,0), (0,-1)` + diagonal
     `3x + 1` cycles `(1, 1)` [period `2`], `(-10, -10)` [period `3`], `(-136, -136)` [period `11`])
     plus exhaustive box `[-15, 15]²` (`961` points) convergence!

4. **§4. Universal Finite-Field Polynomial Collatz HMYZ-Breakdown (`𝔽_{p^r}[t]` & Prime `𝔽_3[t]`)**:
   - Universal polynomial Collatz map `polyCollatzStep` on `Polynomial R` matching committed
     `FunctionFieldAndCyclotomicCollatz.f2CollatzStep` identically on `Polynomial (ZMod 2)`.
   - Exact binomial shift expansion `(I + S)^n P` and Lucas's theorem (`Choose.choose_modEq_choose_mod_mul_choose_div_nat`).
   - **Universal Non-Prime Field Theorem**: for EVERY prime `p`, EVERY field `K` of characteristic `p`,
     EVERY `ω ∈ K \ 𝔽_p`, and EVERY degree `d ≥ 1`, `P_d(t) = 1 + ω t^d` avoids `t ∣ ·` forever and
     forms an **exact pure cycle of minimal period `p ^ (Nat.log p d + 1)`** (instantiated explicitly
     on concrete `F4` (`𝔽_4[t]`) and `F9` (`𝔽_9[t]`)!).
   - **Prime Field `𝔽_3[t]` Lucas Breakdown Theorem**: for EVERY `k : ℕ`, `P_k(t) = 1 + t^{2 · 3^k}`
     in `Polynomial (ZMod 3)` avoids `t ∣ ·` forever (since `C(n, 2 · 3^k) ≡ C(⌊n/3^k⌋, 2) ∈ {0, 1} mod 3`)
     and forms an **exact pure cycle of minimal period `3 ^ (k + 1)`**, isolating `𝔽_2[t]` as truly
     unique (`|𝔽_2^×| = 1`)!

5. **§5. Master Capstone**: `fifth_euclidean_split_complex_and_prime_field_collatz_master`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial

namespace FifthEuclideanSplitComplexAndPrimeFieldCollatz

/-!
## §0. Shared Pure-`ℕ` Logarithmic Contraction & Minimal-Period Verification Helpers
-/

section SharedHelpers

/-- Generic pure-`ℕ` logarithmic decay helper: if `f` strictly drops `N` on `[B, D)` and contracts
by `15 / 16` on `[D, ∞)` (`1 ≤ D`), then every `z` reaches `{N < B}` within
`16 * Nat.log 2 (N z + 1) + (D - B)` steps. -/
private theorem log_descent_of_decay {α : Type*} (f : α → α) (N : α → ℕ) (B D : ℕ)
    (hD1 : 1 ≤ D) (hBD : B ≤ D)
    (hdrop : ∀ z, B ≤ N z → N z < D → N (f z) < N z)
    (hdecay : ∀ z, D ≤ N z → 16 * N (f z) ≤ 15 * N z) :
    ∀ z, ∃ k ≤ 16 * Nat.log 2 (N z + 1) + (D - B), N ((f^[k]) z) < B := by
  have h16_halve : ∀ z, (∀ j < 16, D ≤ N ((f^[j]) z)) → 5 * N ((f^[16]) z) ≤ 2 * N z := by
    intro z hge
    have hpow : ∀ j ≤ 16, 16 ^ j * N ((f^[j]) z) ≤ 15 ^ j * N z := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := hdecay ((f^[j]) z) (hge j (by omega))
        rw [Function.iterate_succ_apply']
        calc 16 ^ (j + 1) * N (f ((f^[j]) z))
            = 16 ^ j * (16 * N (f ((f^[j]) z))) := by ring
          _ ≤ 16 ^ j * (15 * N ((f^[j]) z)) := Nat.mul_le_mul_left _ hstep
          _ = 15 * (16 ^ j * N ((f^[j]) z)) := by ring
          _ ≤ 15 * (15 ^ j * N z) := Nat.mul_le_mul_left _ (ih (by omega))
          _ = 15 ^ (j + 1) * N z := by ring
    have h16 := hpow 16 (le_refl _)
    have hcmp : 5 * 15 ^ 16 ≤ 2 * 16 ^ 16 := by decide
    have hmul : 16 ^ 16 * (5 * N ((f^[16]) z)) ≤ 16 ^ 16 * (2 * N z) := by
      calc 16 ^ 16 * (5 * N ((f^[16]) z))
          = 5 * (16 ^ 16 * N ((f^[16]) z)) := by ring
        _ ≤ 5 * (15 ^ 16 * N z) := Nat.mul_le_mul_left 5 h16
        _ = (5 * 15 ^ 16) * N z := by ring
        _ ≤ (2 * 16 ^ 16) * N z := Nat.mul_le_mul_right _ hcmp
        _ = 16 ^ 16 * (2 * N z) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have htoD : ∀ n z, N z ≤ n → ∃ k ≤ 16 * Nat.log 2 (N z + 1), N ((f^[k]) z) < D := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hzn
      by_cases hltD : N z < D
      · exact ⟨0, Nat.zero_le _, by simpa using hltD⟩
      · have hDle : D ≤ N z := by omega
        by_cases hall : ∀ j < 16, D ≤ N ((f^[j]) z)
        · have hhalf := h16_halve z hall
          have hlt_n : N ((f^[16]) z) < n := by omega
          obtain ⟨k', hk', hdone⟩ := ih (N ((f^[16]) z)) hlt_n ((f^[16]) z) (le_refl _)
          have hlog : Nat.log 2 (N ((f^[16]) z) + 1) + 1 ≤ Nat.log 2 (N z + 1) := by
            have h2le : 2 * (N ((f^[16]) z) + 1) ≤ N z + 1 := by omega
            have h1 : Nat.log 2 (N ((f^[16]) z) + 1) + 1 = Nat.log 2 (2 * (N ((f^[16]) z) + 1)) := by
              rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
            rw [h1]
            exact Nat.log_mono_right h2le
          refine ⟨k' + 16, by omega, ?_⟩
          rw [Function.iterate_add_apply]; exact hdone
        · have hex : ∃ j < 16, N ((f^[j]) z) < D := by
            by_contra hnone
            exact hall (fun j hj => by
              by_contra hlt
              exact hnone ⟨j, hj, by omega⟩)
          obtain ⟨j, hj16, hjlt⟩ := hex
          have hlog1 : 1 ≤ Nat.log 2 (N z + 1) := by
            have h1 : Nat.log 2 2 ≤ Nat.log 2 (N z + 1) := Nat.log_mono_right (by omega)
            have h2 : Nat.log 2 2 = 1 := by decide
            omega
          exact ⟨j, by omega, hjlt⟩
  have hDtoB : ∀ d z, N z < D → N z < B + d → ∃ k ≤ d, N ((f^[k]) z) < B := by
    intro d
    induction d with
    | zero => intro z _ hz; exact ⟨0, le_refl _, by simpa using hz⟩
    | succ d ih =>
      intro z hltD' hz
      by_cases hltB : N z < B
      · exact ⟨0, Nat.zero_le _, by simpa using hltB⟩
      · have hstep := hdrop z (by omega) hltD'
        obtain ⟨k, hk, hdone⟩ := ih (f z) (by omega) (by omega)
        exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply]; exact hdone⟩
  intro z
  obtain ⟨k1, hk1, hltD⟩ := htoD (N z) z (le_refl _)
  obtain ⟨k2, hk2, hltB⟩ := hDtoB (D - B) ((f^[k1]) z) hltD (by omega)
  refine ⟨k2 + k1, by omega, ?_⟩
  rw [Function.iterate_add_apply]; exact hltB

/-- Bounded tail-recursive quantifier over `0 ≤ i < N` (keeps kernel recursion depth `O(N)`
and enables shallow 2D grid checks well below default `maxRecDepth`). -/
def forallNat (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => if P n then forallNat P n else false

private theorem forallNat_sound {P : ℕ → Bool} :
    ∀ N, forallNat P N = true → ∀ i < N, P i = true := by
  intro N
  induction N with
  | zero => intro _ _ hi; omega
  | succ N ih =>
    intro h i hi
    unfold forallNat at h
    split_ifs at h with hPn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h i hlt
    · exact hPn

/-- Chunked pure-kernel minimal-period runner (for long periods like `257` within default `maxRecDepth`). -/
def checkMinPeriodRun {α : Type*} [DecidableEq α] (f : α → α) (z₀ : α) : ℕ → α → Option α
  | 0, cur => some cur
  | n + 1, cur => if cur = z₀ then none else checkMinPeriodRun f z₀ n (f cur)

def checkMinPeriodChunks {α : Type*} [DecidableEq α] (f : α → α) (z₀ : α) (chunk : ℕ) :
    ℕ → ℕ → α → Bool
  | 0, rem, cur =>
    match checkMinPeriodRun f z₀ rem cur with
    | none => false
    | some fin => decide (fin = z₀)
  | blocks + 1, rem, cur =>
    match checkMinPeriodRun f z₀ chunk cur with
    | none => false
    | some nxt => checkMinPeriodChunks f z₀ chunk blocks rem nxt

private theorem checkMinPeriodRun_sound {α : Type*} [DecidableEq α] (f : α → α) (z₀ : α) :
    ∀ m k w, checkMinPeriodRun f z₀ m ((f^[k]) z₀) = some w →
      w = (f^[k + m]) z₀ ∧ ∀ j, k ≤ j → j < k + m → (f^[j]) z₀ ≠ z₀ := by
  intro m
  induction m with
  | zero =>
    intro k w h
    simp only [checkMinPeriodRun, Option.some.injEq] at h
    exact ⟨by simpa using h.symm, fun _ h1 h2 => by omega⟩
  | succ m ih =>
    intro k w h
    unfold checkMinPeriodRun at h
    split_ifs at h with heq
    have hrec := ih (k + 1) w (by rw [Function.iterate_succ_apply']; exact h)
    refine ⟨by rw [show k + (m + 1) = (k + 1) + m by omega]; exact hrec.1, ?_⟩
    intro j hj1 hj2
    rcases eq_or_lt_of_le hj1 with rfl | hlt
    · exact heq
    · exact hrec.2 j (by omega) (by omega)

private theorem checkMinPeriodChunks_sound {α : Type*} [DecidableEq α] (f : α → α) (z₀ : α) (chunk : ℕ) :
    ∀ blocks rem k, checkMinPeriodChunks f z₀ chunk blocks rem ((f^[k]) z₀) = true →
      (f^[k + blocks * chunk + rem]) z₀ = z₀ ∧
        ∀ j, k ≤ j → j < k + blocks * chunk + rem → (f^[j]) z₀ ≠ z₀ := by
  intro blocks
  induction blocks with
  | zero =>
    intro rem k h
    unfold checkMinPeriodChunks at h
    cases hrun : checkMinPeriodRun f z₀ rem ((f^[k]) z₀) with
    | none => simp [hrun] at h
    | some fin =>
      simp only [hrun, decide_eq_true_eq] at h
      have h1 := checkMinPeriodRun_sound f z₀ rem k fin hrun
      refine ⟨?_, ?_⟩
      · rw [zero_mul, add_zero, ← h1.1, h]
      · intro j hj1 hj2; exact h1.2 j hj1 (by omega)
  | succ blocks ih =>
    intro rem k h
    unfold checkMinPeriodChunks at h
    cases hrun : checkMinPeriodRun f z₀ chunk ((f^[k]) z₀) with
    | none => simp [hrun] at h
    | some nxt =>
      simp only [hrun] at h
      have h1 := checkMinPeriodRun_sound f z₀ chunk k nxt hrun
      rw [h1.1] at h
      have h2 := ih rem (k + chunk) h
      have hidx : k + (blocks + 1) * chunk + rem = (k + chunk) + blocks * chunk + rem := by ring
      refine ⟨by rw [hidx]; exact h2.1, ?_⟩
      intro j hj1 hj2
      by_cases hlt : j < k + chunk
      · exact h1.2 j hj1 hlt
      · exact h2.2 j (by omega) (by omega)

/-- Pure-kernel minimal-period checker: verifies `f^[p] z₀ = z₀` and `∀ 1 ≤ k < p, f^[k] z₀ ≠ z₀`. -/
def checkMinPeriodAux {α : Type*} [DecidableEq α] (f : α → α) (z₀ : α) : ℕ → α → Bool
  | 0, cur => decide (cur = z₀)
  | rem + 1, cur => decide (cur ≠ z₀) && checkMinPeriodAux f z₀ rem (f cur)

/-- `checkMinPeriod f p z₀ = true` certifies exact minimal period `p ≥ 1` for `z₀` under `f`. -/
def checkMinPeriod {α : Type*} [DecidableEq α] (f : α → α) (p : ℕ) (z₀ : α) : Bool :=
  match p with
  | 0 => false
  | p' + 1 => checkMinPeriodAux f z₀ p' (f z₀)

private theorem checkMinPeriodAux_sound {α : Type*} [DecidableEq α] (f : α → α) (z₀ : α) :
    ∀ rem k, checkMinPeriodAux f z₀ rem ((f^[k]) z₀) = true →
      (f^[k + rem]) z₀ = z₀ ∧ ∀ j, k ≤ j → j < k + rem → (f^[j]) z₀ ≠ z₀ := by
  intro rem
  induction rem with
  | zero =>
    intro k h
    simp only [checkMinPeriodAux, decide_eq_true_eq] at h
    exact ⟨by simpa using h, fun _ h1 h2 => by omega⟩
  | succ rem ih =>
    intro k h
    simp only [checkMinPeriodAux, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrec := ih (k + 1) (by rw [Function.iterate_succ_apply']; exact h.2)
    refine ⟨by rw [show k + (rem + 1) = (k + 1) + rem by omega]; exact hrec.1, ?_⟩
    intro j hj1 hj2
    rcases eq_or_lt_of_le hj1 with rfl | hlt
    · exact h.1
    · exact hrec.2 j (by omega) (by omega)

theorem checkMinPeriod_sound {α : Type*} [DecidableEq α] (f : α → α) {p : ℕ} {z₀ : α}
    (hp : 1 ≤ p) (h : checkMinPeriod f p z₀ = true) :
    (f^[p]) z₀ = z₀ ∧ ∀ k, 0 < k → k < p → (f^[k]) z₀ ≠ z₀ := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  unfold checkMinPeriod at h
  have h1 := checkMinPeriodAux_sound f z₀ p' 1 (by simpa using h)
  refine ⟨by rw [show p' + 1 = 1 + p' by omega]; exact h1.1, ?_⟩
  intro k hk1 hk2
  exact h1.2 k (by omega) (by omega)

end SharedHelpers

/-!
## §1. The 5th & Final Norm-Euclidean Imaginary Quadratic Ring `ℤ[(1 + √-11)/2]`
-/

section FifthEuclideanZ11

/-- Element `a + b · ω` of the 5th norm-Euclidean imaginary quadratic ring `ℤ[(1 + √-11)/2]`,
where `ω = (1 + √-11)/2` satisfies `ω² = ω - 3` (`N(ω) = 3`). -/
@[ext]
structure Z11Int where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def z11Zero : Z11Int := ⟨0, 0⟩
def z11One : Z11Int := ⟨1, 0⟩
def z11Omega : Z11Int := ⟨0, 1⟩
def z11Add (z w : Z11Int) : Z11Int := ⟨z.a + w.a, z.b + w.b⟩
def z11Sub (z w : Z11Int) : Z11Int := ⟨z.a - w.a, z.b - w.b⟩
def z11Neg (z : Z11Int) : Z11Int := ⟨-z.a, -z.b⟩
def z11Mul (z w : Z11Int) : Z11Int :=
  ⟨z.a * w.a - 3 * z.b * w.b, z.a * w.b + z.b * w.a + z.b * w.b⟩

/-- Algebraic norm `N(a + b ω) = a² + a b + 3 b²` on `ℤ[(1 + √-11)/2]`. -/
def z11Norm (z : Z11Int) : ℕ :=
  (z.a ^ 2 + z.a * z.b + 3 * z.b ^ 2).natAbs

theorem z11Norm_int_nonneg (z : Z11Int) :
    0 ≤ z.a ^ 2 + z.a * z.b + 3 * z.b ^ 2 := by
  nlinarith [sq_nonneg (2 * z.a + z.b), sq_nonneg z.b]

theorem z11Norm_cast (z : Z11Int) :
    (z11Norm z : ℤ) = z.a ^ 2 + z.a * z.b + 3 * z.b ^ 2 :=
  Int.natAbs_of_nonneg (z11Norm_int_nonneg z)

theorem z11Norm_eq_zero_iff (z : Z11Int) : z11Norm z = 0 ↔ z = z11Zero := by
  constructor
  · intro h
    have hZ : z.a ^ 2 + z.a * z.b + 3 * z.b ^ 2 = 0 := by
      have hc := z11Norm_cast z; rw [h] at hc; omega
    have h4 : (2 * z.a + z.b) ^ 2 + 11 * z.b ^ 2 = 0 := by linarith only [hZ]
    have hb0 : z.b = 0 := by nlinarith [sq_nonneg (2 * z.a + z.b), sq_nonneg z.b]
    have ha0 : z.a = 0 := by nlinarith [sq_nonneg (2 * z.a + z.b)]
    exact Z11Int.ext ha0 hb0
  · rintro rfl; rfl

/-- Exact multiplicativity of the norm on `ℤ[(1 + √-11)/2]`. -/
theorem z11Norm_mul (z w : Z11Int) :
    z11Norm (z11Mul z w) = z11Norm z * z11Norm w := by
  zify
  rw [z11Norm_cast, z11Norm_cast, z11Norm_cast]
  unfold z11Mul; dsimp only; ring

/-- Pure-`ℤ` discriminant-`-11` Cauchy-Schwarz identity:
`4 N(z) N(w) - (N(z + w) - N(z) - N(w))² = 11 (a d - b c)² ≥ 0` (pure integer arithmetic!). -/
theorem z11Norm_add_cauchy (z w : Z11Int) :
    ((z11Norm (z11Add z w) : ℤ) - (z11Norm z : ℤ) - (z11Norm w : ℤ)) ^ 2 ≤
      4 * (z11Norm z : ℤ) * (z11Norm w : ℤ) := by
  rw [z11Norm_cast, z11Norm_cast, z11Norm_cast]
  unfold z11Add; dsimp only
  nlinarith [sq_nonneg (z.a * w.b - z.b * w.a)]

theorem z11Norm_ne_two (z : Z11Int) : z11Norm z ≠ 2 := by
  intro h
  rcases z with ⟨a, b⟩
  have hZ : a ^ 2 + a * b + 3 * b ^ 2 = 2 := by
    have hc := z11Norm_cast ⟨a, b⟩; dsimp only at hc; rw [h] at hc; omega
  have h4 : (2 * a + b) ^ 2 + 11 * b ^ 2 = 8 := by linarith only [hZ]
  have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
  subst hb0
  have ha2 : a ^ 2 = 2 := by linarith
  have h1 : a ≤ 1 ∨ 2 ≤ a := by omega
  have h2 : -1 ≤ a ∨ a ≤ -2 := by omega
  rcases h1 with hle1 | hge2
  · rcases h2 with hge_m1 | hle_m2
    · interval_cases a <;> omega
    · nlinarith
  · nlinarith

/-! ### 1A. Model A (`π = ω`, `N(ω) = 3`, `𝔽_3` Residues `{0, 1, -1}`) -/

/-- Exact division by `ω` when `3 ∣ z.a`: `(a + b ω) / ω = (b + a/3) - (a/3) ω`. -/
def z11DivOmega (z : Z11Int) : Z11Int :=
  ⟨z.b + z.a / 3, -(z.a / 3)⟩

theorem z11Mul_omega_divOmega {z : Z11Int} (h : z.a % 3 = 0) :
    z11Mul z11Omega (z11DivOmega z) = z := by
  ext
  · simp [z11Mul, z11Omega, z11DivOmega]; omega
  · simp [z11Mul, z11Omega, z11DivOmega]

theorem three_mul_z11Norm_divOmega {z : Z11Int} (h : z.a % 3 = 0) :
    3 * z11Norm (z11DivOmega z) = z11Norm z := by
  have hm := z11Norm_mul z11Omega (z11DivOmega z)
  rw [z11Mul_omega_divOmega h] at hm
  have h3 : z11Norm z11Omega = 3 := rfl
  rw [h3] at hm; exact hm.symm

/-- Minimal `𝔽_3` residue shift `r ∈ {0, 1, -1}` (`N(r) ≤ 1`) making `3 ∣ (z + r).a`. -/
def z11ShiftA (z : Z11Int) : Z11Int :=
  if z.a % 3 = 0 then ⟨0, 0⟩
  else if z.a % 3 = 1 then ⟨-1, 0⟩
  else ⟨1, 0⟩

theorem z11ShiftA_div3 (z : Z11Int) : (z11Add z (z11ShiftA z)).a % 3 = 0 := by
  unfold z11Add z11ShiftA
  split_ifs <;> dsimp only <;> omega

theorem z11Norm_shiftA_le_one (z : Z11Int) : z11Norm (z11ShiftA z) ≤ 1 := by
  unfold z11ShiftA; split_ifs <;> decide

/-- Model A Collatz step on `ℤ[(1 + √-11)/2]` (`π = ω`, `N = 3`) with multiplier `u`. -/
def z11StepA (u z : Z11Int) : Z11Int :=
  if z.a % 3 = 0 then z11DivOmega z
  else
    let uz := z11Mul u z
    z11DivOmega (z11Add uz (z11ShiftA uz))

def z11IterA (u : Z11Int) (k : ℕ) (z : Z11Int) : Z11Int :=
  (z11StepA u)^[k] z

/-- Exact 1-step contraction for Model A units `u` (`N(u) = 1`): `4 N(T z) ≤ 3 N(z)` for ALL `N(z) ≥ 4`
(and strict descent `N(T z) < N(z)`). -/
theorem z11StepA_unit_contraction {u : Z11Int} (hu : z11Norm u = 1) (z : Z11Int)
    (h4 : 4 ≤ z11Norm z) :
    4 * z11Norm (z11StepA u z) ≤ 3 * z11Norm z ∧ z11Norm (z11StepA u z) < z11Norm z := by
  unfold z11StepA
  split_ifs with h3
  · have hdiv := three_mul_z11Norm_divOmega h3
    omega
  · dsimp only
    set uz := z11Mul u z
    set r := z11ShiftA uz
    have hdiv := three_mul_z11Norm_divOmega (z11ShiftA_div3 uz)
    change 3 * z11Norm (z11DivOmega (z11Add uz r)) = z11Norm (z11Add uz r) at hdiv
    have huz : z11Norm uz = z11Norm z := by rw [z11Norm_mul, hu, one_mul]
    have hr : z11Norm r ≤ 1 := z11Norm_shiftA_le_one uz
    have hcs := z11Norm_add_cauchy uz r
    rw [huz] at hcs
    have hle : 4 * z11Norm (z11DivOmega (z11Add uz r)) ≤ 3 * z11Norm z := by
      by_contra hgt
      have hZ : (9 * (z11Norm z : ℤ)) < 4 * (z11Norm (z11Add uz r) : ℤ) := by omega
      have hrZ : (z11Norm r : ℤ) ≤ 1 := by exact_mod_cast hr
      have h4Z : (4 : ℤ) ≤ (z11Norm z : ℤ) := by exact_mod_cast h4
      have hdiff : 5 * (z11Norm z : ℤ) - 4 <
          4 * ((z11Norm (z11Add uz r) : ℤ) - (z11Norm z : ℤ) - (z11Norm r : ℤ)) := by linarith
      have hsq : (5 * (z11Norm z : ℤ) - 4) ^ 2 <
          16 * ((z11Norm (z11Add uz r) : ℤ) - (z11Norm z : ℤ) - (z11Norm r : ℤ)) ^ 2 := by nlinarith
      nlinarith
    exact ⟨hle, by omega⟩

/-- The exact `7`-point disk `{z : Z11Int | z11Norm z ≤ 3}`. -/
def z11Disk3 : List Z11Int :=
  [⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨1, 0⟩]

theorem z11Disk3_length : z11Disk3.length = 7 := rfl

theorem mem_z11Disk3_of_norm_le_three {z : Z11Int} (h : z11Norm z ≤ 3) : z ∈ z11Disk3 := by
  have hZ : z.a ^ 2 + z.a * z.b + 3 * z.b ^ 2 ≤ 3 := by
    have hc := z11Norm_cast z; omega
  have h4 : (2 * z.a + z.b) ^ 2 + 11 * z.b ^ 2 ≤ 12 := by linarith
  have hb_lo : -1 ≤ z.b := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have hb_hi : z.b ≤ 1 := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have ha_lo : -2 ≤ z.a := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have ha_hi : z.a ≤ 2 := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  rcases z with ⟨a, b⟩; dsimp only at *
  interval_cases b <;> interval_cases a <;> first | omega | decide

private theorem z11Disk3_modelA_plus1 :
    z11Disk3.all (fun z => decide (z11IterA ⟨1, 0⟩ 2 z = z11Zero)) = true := rfl

private theorem z11Disk3_modelA_minus1 :
    z11Disk3.all (fun z => decide (z11IterA ⟨-1, 0⟩ 2 z = z11Zero)) = true := rfl

/-- **Theorem 1.1 (`z11_modelA_unit_global_unique_fixed`)**:
In Model A (`π = ω`), BOTH units `u = 1` and `u = -1` drive EVERY `z : Z11Int` to the **UNIQUE
fixed point `(0, 0)`** in `≤ 16 · Nat.log 2 (N(z) + 1) + 2` steps! -/
theorem z11_modelA_unit_global_unique_fixed (u : Z11Int) (hu : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) :
    (∀ z : Z11Int, ∃ k ≤ 16 * Nat.log 2 (z11Norm z + 1) + 2, z11IterA u k z = z11Zero) ∧
    (∀ z : Z11Int, ∀ p ≥ 1, z11IterA u p z = z → z = z11Zero) := by
  have hnu : z11Norm u = 1 := by rcases hu with rfl | rfl <;> rfl
  have hdisk : ∀ z ∈ z11Disk3, z11IterA u 2 z = z11Zero := by
    intro z hz
    rcases hu with rfl | rfl
    · exact of_decide_eq_true (List.all_eq_true.mp z11Disk3_modelA_plus1 z hz)
    · exact of_decide_eq_true (List.all_eq_true.mp z11Disk3_modelA_minus1 z hz)
  have hfix0 : z11StepA u z11Zero = z11Zero := by rcases hu with rfl | rfl <;> rfl
  have hfix0_iter : ∀ m, z11IterA u m z11Zero = z11Zero := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => unfold z11IterA at ih ⊢; rw [Function.iterate_succ_apply', ih, hfix0]
  have hreach : ∀ z : Z11Int, ∃ k ≤ 16 * Nat.log 2 (z11Norm z + 1) + 2, z11IterA u k z = z11Zero := by
    intro z
    obtain ⟨k1, hk1, hlt4⟩ := log_descent_of_decay (z11StepA u) z11Norm 4 4 (by decide) (le_refl _)
      (fun _ h1 h2 => by omega)
      (fun w hw => by have := (z11StepA_unit_contraction hnu w hw).1; omega) z
    have hmem := mem_z11Disk3_of_norm_le_three (by omega : z11Norm ((z11StepA u)^[k1] z) ≤ 3)
    have h2 := hdisk _ hmem
    refine ⟨2 + k1, by omega, ?_⟩
    unfold z11IterA at h2 ⊢; rw [Function.iterate_add_apply]; exact h2
  refine ⟨hreach, ?_⟩
  intro z p hp hper
  obtain ⟨k, _, hk⟩ := hreach z
  have hmul : ∀ m, z11IterA u (m * p) z = z := by
    intro m; induction m with
    | zero => simp [z11IterA]
    | succ m ih =>
      unfold z11IterA at ih hper ⊢
      rw [show (m + 1) * p = p + m * p by ring, Function.iterate_add_apply, ih, hper]
  have hmp : k ≤ k * p := Nat.le_mul_of_pos_right k (by omega)
  have hkp := hmul k
  have hzero : z11IterA u (k * p) z = z11Zero := by
    unfold z11IterA at hk hfix0_iter ⊢
    rw [show k * p = (k * p - k) + k by omega, Function.iterate_add_apply, hk]
    exact hfix0_iter _
  exact hkp.symm.trans hzero

/-- **Theorem 1.2 (`z11_modelA_nonunit_cycles`)**:
Certified Model A non-unit periodic orbits in `ℤ[(1 + √-11)/2]`:
- `u = 1 - ω` (`N = 3`): minimal `2`-cycle `(-1, 0) ↔ (1, 0)`;
- `u = 2` (`N = 4`): minimal `5`-cycle starting at `(-1, 0)`;
- `u = -2` (`N = 4`): minimal `5`-cycle `(-5, -1)` and minimal `10`-cycle `(-3, 1)`;
- `u = 1 + ω` (`N = 5`, subcritical): `z11Norm ⟨1, 1⟩ = 5` and three fixed points `(0, 0), (±1, 0)`. -/
theorem z11_modelA_nonunit_cycles :
    (z11IterA ⟨1, -1⟩ 2 ⟨-1, 0⟩ = ⟨-1, 0⟩ ∧ ∀ k, 0 < k → k < 2 → z11IterA ⟨1, -1⟩ k ⟨-1, 0⟩ ≠ ⟨-1, 0⟩) ∧
    (z11IterA ⟨2, 0⟩ 5 ⟨-1, 0⟩ = ⟨-1, 0⟩ ∧ ∀ k, 0 < k → k < 5 → z11IterA ⟨2, 0⟩ k ⟨-1, 0⟩ ≠ ⟨-1, 0⟩) ∧
    (z11IterA ⟨-2, 0⟩ 5 ⟨-5, -1⟩ = ⟨-5, -1⟩ ∧ ∀ k, 0 < k → k < 5 → z11IterA ⟨-2, 0⟩ k ⟨-5, -1⟩ ≠ ⟨-5, -1⟩) ∧
    (z11IterA ⟨-2, 0⟩ 10 ⟨-3, 1⟩ = ⟨-3, 1⟩ ∧ ∀ k, 0 < k → k < 10 → z11IterA ⟨-2, 0⟩ k ⟨-3, 1⟩ ≠ ⟨-3, 1⟩) ∧
    (z11Norm ⟨1, 1⟩ = 5 ∧ z11StepA ⟨1, 1⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧
      z11StepA ⟨1, 1⟩ ⟨1, 0⟩ = ⟨1, 0⟩ ∧ z11StepA ⟨1, 1⟩ ⟨-1, 0⟩ = ⟨-1, 0⟩) :=
  ⟨checkMinPeriod_sound (z11StepA ⟨1, -1⟩) (by decide) (by rfl),
   checkMinPeriod_sound (z11StepA ⟨2, 0⟩) (by decide) (by rfl),
   checkMinPeriod_sound (z11StepA ⟨-2, 0⟩) (by decide) (by rfl),
   checkMinPeriod_sound (z11StepA ⟨-2, 0⟩) (by decide) (by rfl),
   ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ### 1B. Model B (`π = 2` Inert, `N(2) = 4`, `𝔽_4` Minimal Reps `{0, 1, ω, 1 - ω}` with `N ≤ 3`) -/

/-- Minimal-norm `𝔽_4` residue shift `r ∈ {0, 1, ω, 1 - ω}` (`N(r) ≤ 3`) making `2 ∣ (z + r)`. -/
def z11ShiftB (z : Z11Int) : Z11Int :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨0, 0⟩
  else if z.a % 2 = 1 ∧ z.b % 2 = 0 then ⟨1, 0⟩
  else if z.a % 2 = 0 ∧ z.b % 2 = 1 then ⟨0, 1⟩
  else ⟨1, -1⟩

theorem z11ShiftB_div2 (z : Z11Int) :
    (z11Add z (z11ShiftB z)).a % 2 = 0 ∧ (z11Add z (z11ShiftB z)).b % 2 = 0 := by
  unfold z11Add z11ShiftB
  split_ifs <;> dsimp only <;> constructor <;> omega

theorem z11Norm_shiftB_le_three (z : Z11Int) : z11Norm (z11ShiftB z) ≤ 3 := by
  unfold z11ShiftB; split_ifs <;> decide

theorem four_mul_z11Norm_div2 {z : Z11Int} (ha : z.a % 2 = 0) (hb : z.b % 2 = 0) :
    4 * z11Norm ⟨z.a / 2, z.b / 2⟩ = z11Norm z := by
  zify
  rw [z11Norm_cast, z11Norm_cast]; dsimp only
  have h1 : 2 * (z.a / 2) = z.a := by omega
  have h2 : 2 * (z.b / 2) = z.b := by omega
  calc 4 * ((z.a / 2) ^ 2 + (z.a / 2) * (z.b / 2) + 3 * (z.b / 2) ^ 2)
      = (2 * (z.a / 2)) ^ 2 + (2 * (z.a / 2)) * (2 * (z.b / 2)) + 3 * (2 * (z.b / 2)) ^ 2 := by ring
    _ = z.a ^ 2 + z.a * z.b + 3 * z.b ^ 2 := by rw [h1, h2]

/-- Model B Collatz step on `ℤ[(1 + √-11)/2]` (`π = 2` inert, `N = 4`) with multiplier `u`. -/
def z11StepB (u z : Z11Int) : Z11Int :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨z.a / 2, z.b / 2⟩
  else
    let uz := z11Mul u z
    let w := z11Add uz (z11ShiftB uz)
    ⟨w.a / 2, w.b / 2⟩

def z11IterB (u : Z11Int) (k : ℕ) (z : Z11Int) : Z11Int :=
  (z11StepB u)^[k] z

/-- **Universal Norm-`3` Contraction Lemma in Model B**:
for ANY multiplier `u` with `z11Norm u = 3` (covering ALL FOUR champions `ω, -ω, 1 - ω, ω - 1`):
1. `N(z) ≥ 42 → N(T z) < N(z)` (pure-`ℤ` proof via `N² - 42 N + 9 > 0`);
2. `N(z) ≥ 72 → 16 N(T z) ≤ 15 N(z)` (pure-`ℤ` proof via `N² - 72 N + 16 > 0`). -/
theorem z11StepB_norm3_contraction {u : Z11Int} (hu : z11Norm u = 3) (z : Z11Int) :
    (42 ≤ z11Norm z → z11Norm (z11StepB u z) < z11Norm z) ∧
    (72 ≤ z11Norm z → 16 * z11Norm (z11StepB u z) ≤ 15 * z11Norm z) := by
  constructor
  · intro h42
    unfold z11StepB
    split_ifs with h2
    · have hdiv := four_mul_z11Norm_div2 h2.1 h2.2; omega
    · dsimp only
      set uz := z11Mul u z
      set r := z11ShiftB uz
      have hdiv2 := z11ShiftB_div2 uz
      have hdiv := four_mul_z11Norm_div2 hdiv2.1 hdiv2.2
      change 4 * z11Norm ⟨(z11Add uz r).a / 2, (z11Add uz r).b / 2⟩ = z11Norm (z11Add uz r) at hdiv
      have huz : z11Norm uz = 3 * z11Norm z := by rw [z11Norm_mul, hu]
      have hr : z11Norm r ≤ 3 := z11Norm_shiftB_le_three uz
      have hcs := z11Norm_add_cauchy uz r
      rw [huz] at hcs
      by_contra hge
      have hZ : 4 * (z11Norm z : ℤ) ≤ (z11Norm (z11Add uz r) : ℤ) := by omega
      have hrZ : (z11Norm r : ℤ) ≤ 3 := by exact_mod_cast hr
      have h42Z : (42 : ℤ) ≤ (z11Norm z : ℤ) := by exact_mod_cast h42
      have hdiff : (z11Norm z : ℤ) - 3 ≤
          (z11Norm (z11Add uz r) : ℤ) - 3 * (z11Norm z : ℤ) - (z11Norm r : ℤ) := by linarith
      have hsq : ((z11Norm z : ℤ) - 3) ^ 2 ≤
          ((z11Norm (z11Add uz r) : ℤ) - 3 * (z11Norm z : ℤ) - (z11Norm r : ℤ)) ^ 2 := by nlinarith
      have hcs' : ((z11Norm (z11Add uz r) : ℤ) - 3 * (z11Norm z : ℤ) - (z11Norm r : ℤ)) ^ 2 ≤
          36 * (z11Norm z : ℤ) := by
        push_cast at hcs
        nlinarith
      nlinarith
  · intro h72
    unfold z11StepB
    split_ifs with h2
    · have hdiv := four_mul_z11Norm_div2 h2.1 h2.2; omega
    · dsimp only
      set uz := z11Mul u z
      set r := z11ShiftB uz
      have hdiv2 := z11ShiftB_div2 uz
      have hdiv := four_mul_z11Norm_div2 hdiv2.1 hdiv2.2
      change 4 * z11Norm ⟨(z11Add uz r).a / 2, (z11Add uz r).b / 2⟩ = z11Norm (z11Add uz r) at hdiv
      have huz : z11Norm uz = 3 * z11Norm z := by rw [z11Norm_mul, hu]
      have hr : z11Norm r ≤ 3 := z11Norm_shiftB_le_three uz
      have hcs := z11Norm_add_cauchy uz r
      rw [huz] at hcs
      by_contra hgt
      have hZ : 15 * (z11Norm z : ℤ) < 4 * (z11Norm (z11Add uz r) : ℤ) := by omega
      have hrZ : (z11Norm r : ℤ) ≤ 3 := by exact_mod_cast hr
      have h72Z : (72 : ℤ) ≤ (z11Norm z : ℤ) := by exact_mod_cast h72
      have hdiff : 3 * (z11Norm z : ℤ) - 12 <
          4 * ((z11Norm (z11Add uz r) : ℤ) - 3 * (z11Norm z : ℤ) - (z11Norm r : ℤ)) := by linarith
      have hsq : (3 * (z11Norm z : ℤ) - 12) ^ 2 <
          16 * ((z11Norm (z11Add uz r) : ℤ) - 3 * (z11Norm z : ℤ) - (z11Norm r : ℤ)) ^ 2 := by nlinarith
      have hcs' : ((z11Norm (z11Add uz r) : ℤ) - 3 * (z11Norm z : ℤ) - (z11Norm r : ℤ)) ^ 2 ≤
          36 * (z11Norm z : ℤ) := by
        push_cast at hcs; nlinarith
      nlinarith

/-- The exact `75`-point disk `{z : Z11Int | z11Norm z ≤ 41}` constructed over `a ∈ [-7..7], b ∈ [-3..3]`. -/
def z11Disk41 : List Z11Int :=
  (List.range 15).flatMap (fun (ia : ℕ) =>
    (List.range 7).filterMap (fun (ib : ℕ) =>
      let z : Z11Int := ⟨(ia : ℤ) - 7, (ib : ℤ) - 3⟩
      if z11Norm z ≤ 41 then some z else none))

theorem z11Disk41_length : z11Disk41.length = 75 := rfl

theorem mem_z11Disk41_of_norm_le_41 {z : Z11Int} (h : z11Norm z ≤ 41) : z ∈ z11Disk41 := by
  have hZ : z.a ^ 2 + z.a * z.b + 3 * z.b ^ 2 ≤ 41 := by
    have hc := z11Norm_cast z; omega
  have h4 : (2 * z.a + z.b) ^ 2 + 11 * z.b ^ 2 ≤ 164 := by linarith
  have hb_lo : -3 ≤ z.b := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have hb_hi : z.b ≤ 3 := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have h2ab_lo : -12 ≤ 2 * z.a + z.b := by nlinarith [sq_nonneg z.b]
  have h2ab_hi : 2 * z.a + z.b ≤ 12 := by nlinarith [sq_nonneg z.b]
  have ha_lo : -7 ≤ z.a := by omega
  have ha_hi : z.a ≤ 7 := by omega
  have ha_cast : ((z.a + 7).toNat : ℤ) = z.a + 7 := Int.toNat_of_nonneg (by omega)
  have hb_cast : ((z.b + 3).toNat : ℤ) = z.b + 3 := Int.toNat_of_nonneg (by omega)
  have ha_mem : (z.a + 7).toNat ∈ List.range 15 := List.mem_range.mpr (by omega)
  have hb_mem : (z.b + 3).toNat ∈ List.range 7 := List.mem_range.mpr (by omega)
  unfold z11Disk41
  rw [List.mem_flatMap]
  refine ⟨(z.a + 7).toNat, ha_mem, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨(z.b + 3).toNat, hb_mem, ?_⟩
  have heq : (⟨(((z.a + 7).toNat : ℤ) - 7), (((z.b + 3).toNat : ℤ) - 3)⟩ : Z11Int) = z := by
    ext <;> dsimp only <;> omega
  dsimp only
  rw [heq]
  simp only [h, ↓reduceIte]

private def checkZ11Disk41 (u : Z11Int) (steps : ℕ) : Bool :=
  forallNat (fun ia =>
    forallNat (fun ib =>
      let z : Z11Int := ⟨(ia : ℤ) - 7, (ib : ℤ) - 3⟩
      if z11Norm z ≤ 41 then decide (z11IterB u steps z = z11Zero) else true) 7) 15

private theorem checkZ11Disk41_sound {u : Z11Int} {steps : ℕ}
    (h : checkZ11Disk41 u steps = true) :
    ∀ z : Z11Int, z11Norm z ≤ 41 → z11IterB u steps z = z11Zero := by
  intro z h41
  have hZ : z.a ^ 2 + z.a * z.b + 3 * z.b ^ 2 ≤ 41 := by
    have hc := z11Norm_cast z; omega
  have h4 : (2 * z.a + z.b) ^ 2 + 11 * z.b ^ 2 ≤ 164 := by linarith
  have hb_lo : -3 ≤ z.b := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have hb_hi : z.b ≤ 3 := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have h2ab_lo : -12 ≤ 2 * z.a + z.b := by nlinarith [sq_nonneg z.b]
  have h2ab_hi : 2 * z.a + z.b ≤ 12 := by nlinarith [sq_nonneg z.b]
  have ha_lo : -7 ≤ z.a := by omega
  have ha_hi : z.a ≤ 7 := by omega
  have ha_cast : ((z.a + 7).toNat : ℤ) = z.a + 7 := Int.toNat_of_nonneg (by omega)
  have hb_cast : ((z.b + 3).toNat : ℤ) = z.b + 3 := Int.toNat_of_nonneg (by omega)
  have h1 := forallNat_sound 15 h (z.a + 7).toNat (by omega)
  have h2 := forallNat_sound 7 h1 (z.b + 3).toNat (by omega)
  have heq : (⟨(((z.a + 7).toNat : ℤ) - 7), (((z.b + 3).toNat : ℤ) - 3)⟩ : Z11Int) = z := by
    ext <;> dsimp only <;> omega
  dsimp only at h2
  rw [heq] at h2
  simp only [h41, ↓reduceIte, decide_eq_true_eq] at h2
  exact h2

private theorem z11Disk41_modelB_omega : checkZ11Disk41 ⟨0, 1⟩ 11 = true := rfl
private theorem z11Disk41_modelB_neg_omega : checkZ11Disk41 ⟨0, -1⟩ 15 = true := rfl
private theorem z11Disk41_modelB_one_sub_omega : checkZ11Disk41 ⟨1, -1⟩ 11 = true := rfl
private theorem z11Disk41_modelB_omega_sub_one : checkZ11Disk41 ⟨-1, 1⟩ 15 = true := rfl

/-- **Theorem 1.3 (`z11_modelB_four_norm3_champions_global_unique_fixed`)**:
In Model B (`π = 2` inert) on the 5th norm-Euclidean ring `ℤ[(1 + √-11)/2]`, ALL FOUR norm-`3`
non-unit multipliers **`u ∈ {ω, -ω, 1 - ω, ω - 1}`** drive EVERY `z : Z11Int` to the **UNIQUE
fixed point `(0, 0)`** in `≤ 16 · Nat.log 2 (N(z) + 1) + 45` steps (`≤ 11` inside `{N ≤ 41}` for
`ω, 1 - ω`; `≤ 15` for `-ω, ω - 1`), with ZERO other cycles and ZERO divergent orbits! -/
theorem z11_modelB_four_norm3_champions_global_unique_fixed (u : Z11Int)
    (hu : u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, -1⟩ ∨ u = ⟨-1, 1⟩) :
    (∀ z : Z11Int, ∃ k ≤ 16 * Nat.log 2 (z11Norm z + 1) + 45, z11IterB u k z = z11Zero) ∧
    (∀ z : Z11Int, ∀ p ≥ 1, z11IterB u p z = z → z = z11Zero) := by
  have hnu : z11Norm u = 3 := by rcases hu with rfl | rfl | rfl | rfl <;> rfl
  have hfix0 : z11StepB u z11Zero = z11Zero := by rcases hu with rfl | rfl | rfl | rfl <;> rfl
  have hfix0_iter : ∀ m, z11IterB u m z11Zero = z11Zero := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => unfold z11IterB at ih ⊢; rw [Function.iterate_succ_apply', ih, hfix0]
  have hdisk : ∀ z : Z11Int, z11Norm z ≤ 41 → ∃ d ≤ 15, z11IterB u d z = z11Zero := by
    intro z hz
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨11, by omega, checkZ11Disk41_sound z11Disk41_modelB_omega z hz⟩
    · exact ⟨15, by omega, checkZ11Disk41_sound z11Disk41_modelB_neg_omega z hz⟩
    · exact ⟨11, by omega, checkZ11Disk41_sound z11Disk41_modelB_one_sub_omega z hz⟩
    · exact ⟨15, by omega, checkZ11Disk41_sound z11Disk41_modelB_omega_sub_one z hz⟩
  have hreach : ∀ z : Z11Int, ∃ k ≤ 16 * Nat.log 2 (z11Norm z + 1) + 45, z11IterB u k z = z11Zero := by
    intro z
    obtain ⟨k1, hk1, hlt42⟩ := log_descent_of_decay (z11StepB u) z11Norm 42 72 (by decide) (by decide)
      (fun w hw _ => (z11StepB_norm3_contraction hnu w).1 hw)
      (fun w hw => (z11StepB_norm3_contraction hnu w).2 hw) z
    obtain ⟨d, hd15, hd0⟩ := hdisk _ (by omega : z11Norm ((z11StepB u)^[k1] z) ≤ 41)
    refine ⟨d + k1, by omega, ?_⟩
    unfold z11IterB at hd0 ⊢; rw [Function.iterate_add_apply]; exact hd0
  refine ⟨hreach, ?_⟩
  intro z p hp hper
  obtain ⟨k, _, hk⟩ := hreach z
  have hmul : ∀ m, z11IterB u (m * p) z = z := by
    intro m; induction m with
    | zero => simp [z11IterB]
    | succ m ih =>
      unfold z11IterB at ih hper ⊢
      rw [show (m + 1) * p = p + m * p by ring, Function.iterate_add_apply, ih, hper]
  have hmp : k ≤ k * p := Nat.le_mul_of_pos_right k (by omega)
  have hkp := hmul k
  have hzero : z11IterB u (k * p) z = z11Zero := by
    unfold z11IterB at hk hfix0_iter ⊢
    rw [show k * p = (k * p - k) + k by omega, Function.iterate_add_apply, hk]
    exact hfix0_iter _
  exact hkp.symm.trans hzero

/-- Exact 1-step contraction for Model B units `u` (`N(u) = 1`): `N(T z) < N(z)` for ALL `N(z) ≥ 4`. -/
theorem z11StepB_unit_norm_lt {u : Z11Int} (hu : z11Norm u = 1) (z : Z11Int)
    (h4 : 4 ≤ z11Norm z) : z11Norm (z11StepB u z) < z11Norm z := by
  unfold z11StepB
  split_ifs with h2
  · have hdiv := four_mul_z11Norm_div2 h2.1 h2.2; omega
  · dsimp only
    set uz := z11Mul u z
    set r := z11ShiftB uz
    have hdiv2 := z11ShiftB_div2 uz
    have hdiv := four_mul_z11Norm_div2 hdiv2.1 hdiv2.2
    change 4 * z11Norm ⟨(z11Add uz r).a / 2, (z11Add uz r).b / 2⟩ = z11Norm (z11Add uz r) at hdiv
    have huz : z11Norm uz = z11Norm z := by rw [z11Norm_mul, hu, one_mul]
    have hr : z11Norm r ≤ 3 := z11Norm_shiftB_le_three uz
    have hcs := z11Norm_add_cauchy uz r
    rw [huz] at hcs
    by_contra hge
    have hZ : 4 * (z11Norm z : ℤ) ≤ (z11Norm (z11Add uz r) : ℤ) := by omega
    have hrZ : (z11Norm r : ℤ) ≤ 3 := by exact_mod_cast hr
    have h4Z : (4 : ℤ) ≤ (z11Norm z : ℤ) := by exact_mod_cast h4
    have hdiff : 3 * (z11Norm z : ℤ) - 3 ≤
        (z11Norm (z11Add uz r) : ℤ) - (z11Norm z : ℤ) - (z11Norm r : ℤ) := by linarith
    have hsq : (3 * (z11Norm z : ℤ) - 3) ^ 2 ≤
        ((z11Norm (z11Add uz r) : ℤ) - (z11Norm z : ℤ) - (z11Norm r : ℤ)) ^ 2 := by nlinarith
    nlinarith

private theorem z11Disk3_modelB_minus1 :
    z11Disk3.all (fun z => decide (z11IterB ⟨-1, 0⟩ 2 z = z11Zero)) = true := rfl

private theorem z11Disk3_modelB_plus1 :
    z11Disk3.all (fun z =>
      let w := z11IterB ⟨1, 0⟩ 1 z
      decide (w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, -1⟩)) = true := rfl

/-- **Theorem 1.4 (`z11_modelB_units_global_classification`)**:
In Model B (`π = 2`), units `u = ±1` contract EVERY `z : Z11Int` onto the `7`-pt disk `{N ≤ 3}`:
- `u = -1`: EVERY `z` reaches the UNIQUE fixed point `(0, 0)`;
- `u = 1`: EVERY `z` reaches one of the exact four fixed points `{(0, 0), (1, 0), (0, 1), (1, -1)}`. -/
theorem z11_modelB_units_global_classification :
    (∀ z : Z11Int, ∃ k, z11IterB ⟨-1, 0⟩ k z = z11Zero) ∧
    (∀ z : Z11Int, ∃ k,
      let w := z11IterB ⟨1, 0⟩ k z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, -1⟩) ∧
    (z11StepB ⟨1, 0⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧ z11StepB ⟨1, 0⟩ ⟨1, 0⟩ = ⟨1, 0⟩ ∧
      z11StepB ⟨1, 0⟩ ⟨0, 1⟩ = ⟨0, 1⟩ ∧ z11StepB ⟨1, 0⟩ ⟨1, -1⟩ = ⟨1, -1⟩) := by
  have hdesc : ∀ (u : Z11Int), z11Norm u = 1 → ∀ n z, z11Norm z ≤ n →
      ∃ k, z11Norm (z11IterB u k z) ≤ 3 := by
    intro u hu n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hzn
      by_cases h3 : z11Norm z ≤ 3
      · exact ⟨0, h3⟩
      · have hlt := z11StepB_unit_norm_lt hu z (by omega)
        obtain ⟨k, hk⟩ := ih (z11Norm (z11StepB u z)) (by omega) (z11StepB u z) (le_refl _)
        exact ⟨k + 1, by unfold z11IterB at hk ⊢; rw [Function.iterate_succ_apply]; exact hk⟩
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨-1, 0⟩ rfl (z11Norm z) z (le_refl _)
    have h2 := of_decide_eq_true (List.all_eq_true.mp z11Disk3_modelB_minus1 _ (mem_z11Disk3_of_norm_le_three hk1))
    exact ⟨2 + k1, by unfold z11IterB at h2 ⊢; rw [Function.iterate_add_apply]; exact h2⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨1, 0⟩ rfl (z11Norm z) z (le_refl _)
    have h1 := of_decide_eq_true (List.all_eq_true.mp z11Disk3_modelB_plus1 _ (mem_z11Disk3_of_norm_le_three hk1))
    exact ⟨1 + k1, by unfold z11IterB at h1 ⊢; rw [Function.iterate_add_apply]; exact h1⟩

end FifthEuclideanZ11

/-!
## §2. Non-Euclidean `ℤ[√-5]` (`h = 2`): `2`-Adic Fixed-Point Norm Obstruction & Ideal Toggle `257`-Cycle
-/

section NonEuclideanZSqrtMinus5

/-- Element `a + b · √-5` of the class-number-`2` non-Euclidean ring `ℤ[√-5]`. -/
@[ext]
structure Z5Int where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def z5Zero : Z5Int := ⟨0, 0⟩
def z5One : Z5Int := ⟨1, 0⟩
def z5Theta : Z5Int := ⟨0, 1⟩
def z5Add (z w : Z5Int) : Z5Int := ⟨z.a + w.a, z.b + w.b⟩
def z5Sub (z w : Z5Int) : Z5Int := ⟨z.a - w.a, z.b - w.b⟩
def z5Mul (z w : Z5Int) : Z5Int := ⟨z.a * w.a - 5 * z.b * w.b, z.a * w.b + z.b * w.a⟩
def z5Scale (c : ℤ) (z : Z5Int) : Z5Int := ⟨c * z.a, c * z.b⟩

/-- Quadratic norm `N(a + b √-5) = a² + 5 b²` on `ℤ[√-5]`. -/
def z5Norm (z : Z5Int) : ℕ :=
  (z.a ^ 2 + 5 * z.b ^ 2).natAbs

theorem z5Norm_cast (z : Z5Int) : (z5Norm z : ℤ) = z.a ^ 2 + 5 * z.b ^ 2 :=
  Int.natAbs_of_nonneg (by positivity)

theorem z5Norm_mul (z w : Z5Int) : z5Norm (z5Mul z w) = z5Norm z * z5Norm w := by
  zify; rw [z5Norm_cast, z5Norm_cast, z5Norm_cast]; unfold z5Mul; dsimp only; ring

theorem z5Norm_scale (c : ℤ) (z : Z5Int) : z5Norm (z5Scale c z) = c.natAbs ^ 2 * z5Norm z := by
  zify; rw [z5Norm_cast, z5Norm_cast, sq_abs]; unfold z5Scale; dsimp only; ring

/-- Pure-`ℤ` discriminant-`-20` Cauchy-Schwarz identity on `ℤ[√-5]`:
`4 N(z) N(w) - (N(z + w) - N(z) - N(w))² = 20 (a d - b c)² ≥ 0`. -/
theorem z5Norm_add_cauchy (z w : Z5Int) :
    ((z5Norm (z5Add z w) : ℤ) - (z5Norm z : ℤ) - (z5Norm w : ℤ)) ^ 2 ≤
      4 * (z5Norm z : ℤ) * (z5Norm w : ℤ) := by
  rw [z5Norm_cast, z5Norm_cast, z5Norm_cast]
  unfold z5Add; dsimp only
  nlinarith [sq_nonneg (z.a * w.b - z.b * w.a)]

/-- **Non-Principality Obstruction in `ℤ[√-5]` (`h = 2`)**:
no element has norm `2`, so the prime ideal `𝔭 = (2, 1 + √-5)` (`N(𝔭) = 2`, `𝔭² = (2)`)
is non-principal and forbids single-element division by `𝔭`. -/
theorem z5Norm_ne_two (z : Z5Int) : z5Norm z ≠ 2 := by
  intro h
  rcases z with ⟨a, b⟩
  have hZ : a ^ 2 + 5 * b ^ 2 = 2 := by
    have hc := z5Norm_cast ⟨a, b⟩; dsimp only at hc; rw [h] at hc; omega
  have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  subst hb0
  have h1 : a ≤ 1 ∨ 2 ≤ a := by omega
  have h2 : -1 ≤ a ∨ a ≤ -2 := by omega
  rcases h1 with hle1 | hge2
  · rcases h2 with hge_m1 | hle_m2
    · interval_cases a <;> omega
    · nlinarith
  · nlinarith

theorem four_mul_z5Norm_div2 {z : Z5Int} (ha : z.a % 2 = 0) (hb : z.b % 2 = 0) :
    4 * z5Norm ⟨z.a / 2, z.b / 2⟩ = z5Norm z := by
  zify; rw [z5Norm_cast, z5Norm_cast]; dsimp only
  have h1 : 2 * (z.a / 2) = z.a := by omega
  have h2 : 2 * (z.b / 2) = z.b := by omega
  calc 4 * ((z.a / 2) ^ 2 + 5 * (z.b / 2) ^ 2)
      = (2 * (z.a / 2)) ^ 2 + 5 * (2 * (z.b / 2)) ^ 2 := by ring
    _ = z.a ^ 2 + 5 * z.b ^ 2 := by rw [h1, h2]

/-- Standard mod-`(2)` Collatz map on `ℤ[√-5]` with multiplier `u`:
`z / 2` if `2 ∣ z`, else `(u * z + r) / 2` with `r ∈ {0, 1, √-5, 1 + √-5}` (`N(r) ≤ 6`). -/
def z5Step (u z : Z5Int) : Z5Int :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨z.a / 2, z.b / 2⟩
  else
    let uz := z5Mul u z
    ⟨(uz.a + uz.a % 2) / 2, (uz.b + uz.b % 2) / 2⟩

def z5Iter (u : Z5Int) (k : ℕ) (z : Z5Int) : Z5Int :=
  (z5Step u)^[k] z

/-- Ideal-class toggle Collatz map on `ℤ[√-5]` (`u = √-5`):
- `z / 2` on `(2)`;
- pure-multiplicative ideal-class toggle `(1 + √-5) z / 2` on `𝔭 \ (2)` (`a, b` both odd, `N ↦ (3/2) N`);
- `(√-5 · z + r) / 2` on `ℤ[√-5] \ 𝔭`. -/
def z5ToggleStep (z : Z5Int) : Z5Int :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨z.a / 2, z.b / 2⟩
  else if z.a % 2 = 1 ∧ z.b % 2 = 1 then ⟨(z.a - 5 * z.b) / 2, (z.a + z.b) / 2⟩
  else
    let na := -5 * z.b
    let nb := z.a
    ⟨(na + na % 2) / 2, (nb + nb % 2) / 2⟩

def z5ToggleIter (k : ℕ) (z : Z5Int) : Z5Int :=
  z5ToggleStep^[k] z

/-! ### 2A. Units `u = ±1` Global 1-Step Contraction (`N ≥ 7`, Exact `11`-Point Disk `{N ≤ 6}`) -/

theorem z5Step_unit_norm_lt {u : Z5Int} (hu : z5Norm u = 1) (z : Z5Int) (h7 : 7 ≤ z5Norm z) :
    z5Norm (z5Step u z) < z5Norm z := by
  unfold z5Step
  split_ifs with h2
  · have hdiv := four_mul_z5Norm_div2 h2.1 h2.2; omega
  · dsimp only
    set uz := z5Mul u z
    set r : Z5Int := ⟨uz.a % 2, uz.b % 2⟩
    have ha2 : (z5Add uz r).a % 2 = 0 := by unfold z5Add; dsimp only [r]; omega
    have hb2 : (z5Add uz r).b % 2 = 0 := by unfold z5Add; dsimp only [r]; omega
    have hdiv := four_mul_z5Norm_div2 ha2 hb2
    have huz : z5Norm uz = z5Norm z := by rw [z5Norm_mul, hu, one_mul]
    have hr : z5Norm r ≤ 6 := by
      have ha : uz.a % 2 = 0 ∨ uz.a % 2 = 1 := by omega
      have hb : uz.b % 2 = 0 ∨ uz.b % 2 = 1 := by omega
      have hrc : (z5Norm r : ℤ) = (uz.a % 2) ^ 2 + 5 * (uz.b % 2) ^ 2 := z5Norm_cast r
      rcases ha with h | h <;> rcases hb with k | k <;> (rw [h, k] at hrc; norm_num at hrc; omega)
    have hcs := z5Norm_add_cauchy uz r
    rw [huz] at hcs
    change z5Norm ⟨(z5Add uz r).a / 2, (z5Add uz r).b / 2⟩ < z5Norm z
    by_contra hge
    have hZ : 4 * (z5Norm z : ℤ) ≤ (z5Norm (z5Add uz r) : ℤ) := by omega
    have hrZ : (z5Norm r : ℤ) ≤ 6 := by exact_mod_cast hr
    have h7Z : (7 : ℤ) ≤ (z5Norm z : ℤ) := by exact_mod_cast h7
    have hdiff : 3 * (z5Norm z : ℤ) - 6 ≤
        (z5Norm (z5Add uz r) : ℤ) - (z5Norm z : ℤ) - (z5Norm r : ℤ) := by linarith
    have hsq : (3 * (z5Norm z : ℤ) - 6) ^ 2 ≤
        ((z5Norm (z5Add uz r) : ℤ) - (z5Norm z : ℤ) - (z5Norm r : ℤ)) ^ 2 := by nlinarith
    nlinarith

/-- The exact `11`-point disk `{z : Z5Int | z5Norm z ≤ 6}`. -/
def z5Disk6 : List Z5Int :=
  [⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩]

theorem z5Disk6_length : z5Disk6.length = 11 := rfl

theorem mem_z5Disk6_of_norm_le_six {z : Z5Int} (h : z5Norm z ≤ 6) : z ∈ z5Disk6 := by
  have hZ : z.a ^ 2 + 5 * z.b ^ 2 ≤ 6 := by have hc := z5Norm_cast z; omega
  have hb_lo : -1 ≤ z.b := by nlinarith [sq_nonneg z.a]
  have hb_hi : z.b ≤ 1 := by nlinarith [sq_nonneg z.a]
  have ha_lo : -2 ≤ z.a := by nlinarith [sq_nonneg z.b]
  have ha_hi : z.a ≤ 2 := by nlinarith [sq_nonneg z.b]
  rcases z with ⟨a, b⟩; dsimp only at *
  interval_cases b <;> interval_cases a <;> first | omega | decide

private theorem z5Disk6_minus1 :
    z5Disk6.all (fun z => decide (z5Iter ⟨-1, 0⟩ 3 z = z5Zero)) = true := rfl

private theorem z5Disk6_plus1 :
    z5Disk6.all (fun z =>
      let w := z5Iter ⟨1, 0⟩ 2 z
      decide (w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 1⟩)) = true := rfl

/-- **Theorem 2.1 (`z5_units_global_classification`)**:
For units `u = ±1` on `ℤ[√-5]`, strict 1-step descent holds for ALL `N(z) ≥ 7`, collapsing every
orbit into the `11`-point disk `{N ≤ 6}`:
- `u = -1`: EVERY `z : Z5Int` reaches the UNIQUE fixed point `(0, 0)`;
- `u = 1`: EVERY `z : Z5Int` reaches one of the four fixed points `{(0, 0), (1, 0), (0, 1), (1, 1)}`. -/
theorem z5_units_global_classification :
    (∀ z : Z5Int, ∃ k, z5Iter ⟨-1, 0⟩ k z = z5Zero) ∧
    (∀ z : Z5Int, ∃ k,
      let w := z5Iter ⟨1, 0⟩ k z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 1⟩) ∧
    (z5Step ⟨1, 0⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧ z5Step ⟨1, 0⟩ ⟨1, 0⟩ = ⟨1, 0⟩ ∧
      z5Step ⟨1, 0⟩ ⟨0, 1⟩ = ⟨0, 1⟩ ∧ z5Step ⟨1, 0⟩ ⟨1, 1⟩ = ⟨1, 1⟩) := by
  have hdesc : ∀ (u : Z5Int), z5Norm u = 1 → ∀ n z, z5Norm z ≤ n →
      ∃ k, z5Norm (z5Iter u k z) ≤ 6 := by
    intro u hu n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hzn
      by_cases h6 : z5Norm z ≤ 6
      · exact ⟨0, h6⟩
      · have hlt := z5Step_unit_norm_lt hu z (by omega)
        obtain ⟨k, hk⟩ := ih (z5Norm (z5Step u z)) (by omega) (z5Step u z) (le_refl _)
        exact ⟨k + 1, by unfold z5Iter at hk ⊢; rw [Function.iterate_succ_apply]; exact hk⟩
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨-1, 0⟩ rfl (z5Norm z) z (le_refl _)
    have h3 := of_decide_eq_true (List.all_eq_true.mp z5Disk6_minus1 _ (mem_z5Disk6_of_norm_le_six hk1))
    exact ⟨3 + k1, by unfold z5Iter at h3 ⊢; rw [Function.iterate_add_apply]; exact h3⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨1, 0⟩ rfl (z5Norm z) z (le_refl _)
    have h2 := of_decide_eq_true (List.all_eq_true.mp z5Disk6_plus1 _ (mem_z5Disk6_of_norm_le_six hk1))
    exact ⟨2 + k1, by unfold z5Iter at h2 ⊢; rw [Function.iterate_add_apply]; exact h2⟩

/-! ### 2B. Exact `2`-Adic Fixed-Point Norm Obstruction for `u = √-5` & Ideal-Toggle `257`-Cycle -/

/-- Powers `(√-5)^j` in `Z5Int`. -/
def z5ThetaPow : ℕ → Z5Int
  | 0 => z5One
  | j + 1 => z5Mul z5Theta (z5ThetaPow j)

theorem z5Norm_thetaPow (j : ℕ) : z5Norm (z5ThetaPow j) = 5 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold z5ThetaPow
    rw [z5Norm_mul, ih, show z5Norm z5Theta = 5 from rfl, pow_succ']

/-- Exact 1-step `2`-adic fixed-point recurrence around `z_* = (2 + √-5) / 9`:
whenever `9 * z = (2 + √-5) + 2^(m + 1) * w`, `z` lies in the `(0, 1) mod 2` coset and
`9 * T_{√-5}(z) = (2 + √-5) + 2^m * (√-5 * w)`! -/
theorem z5Step_theta_fixed_point_lift {z w : Z5Int} {m : ℕ}
    (h : z5Scale 9 z = z5Add ⟨2, 1⟩ (z5Scale ((2 : ℤ) ^ (m + 1)) w)) :
    z5Scale 9 (z5Step z5Theta z) = z5Add ⟨2, 1⟩ (z5Scale ((2 : ℤ) ^ m) (z5Mul z5Theta w)) := by
  set A : ℤ := (2 : ℤ) ^ m * w.a
  set B : ℤ := (2 : ℤ) ^ m * w.b
  have ha : 9 * z.a = 2 + 2 * A := by
    have h1 := congrArg Z5Int.a h
    dsimp only [z5Scale, z5Add] at h1
    rw [pow_succ'] at h1; linarith
  have hb : 9 * z.b = 1 + 2 * B := by
    have h1 := congrArg Z5Int.b h
    dsimp only [z5Scale, z5Add] at h1
    rw [pow_succ'] at h1; linarith
  have hz_a_even : z.a % 2 = 0 := by omega
  have hz_b_odd : z.b % 2 = 1 := by omega
  have hstep : z5Step z5Theta z = ⟨(-5 * z.b + 1) / 2, z.a / 2⟩ := by
    unfold z5Step z5Mul z5Theta
    have hnot : ¬ (z.a % 2 = 0 ∧ z.b % 2 = 0) := by omega
    simp only [hnot, ↓reduceIte]
    have h1 : 0 * z.a - 5 * 1 * z.b = -5 * z.b := by ring
    have h2 : 0 * z.b + 1 * z.a = z.a := by ring
    rw [h1, h2]
    have hmod1 : (-5 * z.b) % 2 = 1 := by omega
    rw [hmod1, hz_a_even, add_zero]
  rw [hstep]
  ext
  · simp only [z5Scale, z5Add, z5Mul, z5Theta]
    have hmul : (2 : ℤ) ^ m * (0 * w.a - 5 * 1 * w.b) = -5 * B := by dsimp only [B]; ring
    rw [hmul]; omega
  · simp only [z5Scale, z5Add, z5Mul, z5Theta]
    have hmul : (2 : ℤ) ^ m * (0 * w.b + 1 * w.a) = A := by dsimp only [A]; ring
    rw [hmul]; omega

/-- Exact `j`-step `2`-adic fixed-point orbit formula (`j ≤ k`):
`9 * T_{√-5}^[j](z₀) = (2 + √-5) + 2^(k - j) * (√-5)^j * w₀`. -/
theorem z5Iter_theta_fixed_point_orbit {z₀ w₀ : Z5Int} {k : ℕ}
    (h0 : z5Scale 9 z₀ = z5Add ⟨2, 1⟩ (z5Scale ((2 : ℤ) ^ k) w₀)) :
    ∀ j ≤ k, z5Scale 9 (z5Iter z5Theta j z₀) =
      z5Add ⟨2, 1⟩ (z5Scale ((2 : ℤ) ^ (k - j)) (z5Mul (z5ThetaPow j) w₀)) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa [z5Iter, z5ThetaPow, z5Mul, z5One] using h0
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    rw [hsub] at hprev
    have hstep := z5Step_theta_fixed_point_lift hprev
    have hmul_assoc : z5Mul z5Theta (z5Mul (z5ThetaPow j) w₀) =
        z5Mul (z5ThetaPow (j + 1)) w₀ := by
      ext <;> simp [z5Mul, z5Theta, z5ThetaPow] <;> ring
    rw [hmul_assoc] at hstep
    simpa [z5Iter, Function.iterate_succ_apply'] using hstep

/-- **Theorem 2.2 (`z5_theta_no_fixed_horizon_norm_lyapunov`)**:
For EVERY horizon `k ≥ 1` and EVERY box threshold `B : ℕ`, there exists `z₀ : Z5Int` with
`z5Norm z₀ ≥ B` whose norm grows **STRICTLY** for `k` consecutive steps under `T_{√-5}`
(`∀ j < k, z5Norm (z5Iter z5Theta j z₀) < z5Norm (z5Iter z5Theta (j + 1) z₀)`), unconditionally
ruling out ANY 1-step or fixed-`k`-step norm Lyapunov descent proof outside ANY finite box! -/
theorem z5_theta_no_fixed_horizon_norm_lyapunov (k : ℕ) (hk : 1 ≤ k) (B : ℕ) :
    ∃ z₀ : Z5Int, B ≤ z5Norm z₀ ∧
      ∀ j < k, z5Norm (z5Iter z5Theta j z₀) < z5Norm (z5Iter z5Theta (j + 1) z₀) := by
  -- Solve 9 * x - 2^k * y = 1 via Bezout (gcd(9, 2^k) = 1)
  have hcop : Nat.Coprime 9 (2 ^ k) :=
    ((by decide : Nat.Coprime 9 2).pow_right k)
  have hbez : (9 : ℤ) * Nat.gcdA 9 (2 ^ k) + ((2 ^ k : ℕ) : ℤ) * Nat.gcdB 9 (2 ^ k) = 1 := by
    have h := Nat.gcd_eq_gcd_ab 9 (2 ^ k)
    rw [hcop.gcd_eq_one] at h
    simpa using h.symm
  set x : ℤ := Nat.gcdA 9 (2 ^ k)
  set y : ℤ := -Nat.gcdB 9 (2 ^ k)
  have hxy : 9 * x = 1 + (2 : ℤ) ^ k * y := by
    push_cast at hbez; linarith
  -- Shift a-coordinate by 2^k * M so w₀ = ⟨2y + 9M, y⟩ has huge norm ≥ (10*B + 60)^2
  set M : ℤ := (2 * y).natAbs + 10 * (B : ℤ) + 60
  set z₀ : Z5Int := ⟨2 * x + (2 : ℤ) ^ k * M, x⟩
  set w₀ : Z5Int := ⟨2 * y + 9 * M, y⟩
  have h0 : z5Scale 9 z₀ = z5Add ⟨2, 1⟩ (z5Scale ((2 : ℤ) ^ k) w₀) := by
    ext <;> simp only [z5Scale, z5Add, z₀, w₀] <;> linarith
  have hwa : 10 * (B : ℤ) + 60 ≤ w₀.a := by
    dsimp only [w₀, M]
    have : -((2 * y).natAbs : ℤ) ≤ 2 * y := by omega
    linarith
  have hw0_norm : (10 * B + 60) ^ 2 ≤ z5Norm w₀ := by
    zify
    rw [z5Norm_cast]
    nlinarith [sq_nonneg w₀.b]
  have horb := z5Iter_theta_fixed_point_orbit h0
  -- Pure-Z sandwich: for any u with N(u) >= 3600, 9*N(u) + 90 <= 10*N(⟨2,1⟩ + u) <= 11*N(u) + 90
  have hsand : ∀ u : Z5Int, 3600 ≤ z5Norm u →
      9 * z5Norm u + 90 ≤ 10 * z5Norm (z5Add ⟨2, 1⟩ u) ∧
      10 * z5Norm (z5Add ⟨2, 1⟩ u) ≤ 11 * z5Norm u + 90 := by
    intro u hu
    have hcs := z5Norm_add_cauchy ⟨2, 1⟩ u
    have hc9 : z5Norm ⟨2, 1⟩ = 9 := rfl
    rw [hc9] at hcs
    have huZ : (3600 : ℤ) ≤ (z5Norm u : ℤ) := by exact_mod_cast hu
    have hbound : ((z5Norm (z5Add ⟨2, 1⟩ u) : ℤ) - 9 - (z5Norm u : ℤ)) ^ 2 ≤
        36 * (z5Norm u : ℤ) := by push_cast at hcs; linarith
    have h100 : (10 * ((z5Norm (z5Add ⟨2, 1⟩ u) : ℤ) - 9 - (z5Norm u : ℤ))) ^ 2 ≤
        (z5Norm u : ℤ) ^ 2 := by nlinarith
    have habs : -(z5Norm u : ℤ) ≤ 10 * ((z5Norm (z5Add ⟨2, 1⟩ u) : ℤ) - 9 - (z5Norm u : ℤ)) ∧
        10 * ((z5Norm (z5Add ⟨2, 1⟩ u) : ℤ) - 9 - (z5Norm u : ℤ)) ≤ (z5Norm u : ℤ) := by
      constructor <;> nlinarith
    omega
  -- Norm of u_j = 2^(k - j) * (√-5)^j * w₀ is 4^(k - j) * 5^j * N(w₀) >= 4 * 3600
  have hu_norm : ∀ j ≤ k,
      z5Norm (z5Scale ((2 : ℤ) ^ (k - j)) (z5Mul (z5ThetaPow j) w₀)) =
        4 ^ (k - j) * 5 ^ j * z5Norm w₀ := by
    intro j _
    rw [z5Norm_scale, z5Norm_mul, z5Norm_thetaPow]
    have h2nat : (((2 : ℤ) ^ (k - j)).natAbs) ^ 2 = 4 ^ (k - j) := by
      have : ((2 : ℤ) ^ (k - j)).natAbs = 2 ^ (k - j) := by
        rw [show (2 : ℤ) ^ (k - j) = ((2 ^ (k - j) : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
      rw [this, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h2nat]; ring
  refine ⟨z₀, ?_, ?_⟩
  · -- B ≤ z5Norm z₀
    have h0eq := horb 0 (Nat.zero_le k)
    have hu0 : z5Norm (z5Scale ((2 : ℤ) ^ k) w₀) = 4 ^ k * z5Norm w₀ := by
      have := hu_norm 0 (Nat.zero_le k)
      simpa [z5ThetaPow, z5Mul, z5One] using this
    have h4k : 4 ≤ 4 ^ k := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hge3600 : 3600 ≤ z5Norm (z5Scale ((2 : ℤ) ^ k) w₀) := by rw [hu0]; nlinarith
    have hs := (hsand _ hge3600).1
    have h81 : z5Norm (z5Scale 9 z₀) = 81 * z5Norm z₀ := by rw [z5Norm_scale]; norm_num
    rw [← h0, h81] at hs
    rw [hu0] at hs
    have hBsq : 100 * B + 3600 ≤ z5Norm w₀ := by nlinarith
    nlinarith
  · -- Strict norm growth at every step j < k
    intro j hj
    set uj := z5Scale ((2 : ℤ) ^ (k - j)) (z5Mul (z5ThetaPow j) w₀)
    set uj1 := z5Scale ((2 : ℤ) ^ (k - (j + 1))) (z5Mul (z5ThetaPow (j + 1)) w₀)
    have hNj : z5Norm uj = 4 ^ (k - j) * 5 ^ j * z5Norm w₀ := hu_norm j (le_of_lt hj)
    have hNj1 : z5Norm uj1 = 4 ^ (k - (j + 1)) * 5 ^ (j + 1) * z5Norm w₀ := hu_norm (j + 1) (by omega)
    have hratio : 4 * z5Norm uj1 = 5 * z5Norm uj := by
      rw [hNj, hNj1]
      have hpow4 : 4 ^ (k - j) = 4 * 4 ^ (k - (j + 1)) := by
        have : k - j = (k - (j + 1)) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hpow4, pow_succ']; ring
    have h5pos : 1 ≤ 5 ^ j := Nat.one_le_pow j 5 (by decide)
    have h4pos : 1 ≤ 4 ^ (k - (j + 1)) := Nat.one_le_pow _ 4 (by decide)
    have h4posj : 1 ≤ 4 ^ (k - j) := Nat.one_le_pow _ 4 (by decide)
    have h45j : 1 ≤ 4 ^ (k - j) * 5 ^ j := Nat.mul_pos h4posj h5pos
    have h45j1 : 1 ≤ 4 ^ (k - (j + 1)) * 5 ^ (j + 1) :=
      Nat.mul_pos h4pos (Nat.one_le_pow (j + 1) 5 (by decide))
    have hw_ge : 3600 ≤ z5Norm w₀ := by nlinarith
    have hNj_ge : 3600 ≤ z5Norm uj := by rw [hNj]; nlinarith
    have hNj1_ge : 3600 ≤ z5Norm uj1 := by rw [hNj1]; nlinarith
    have hhi := (hsand uj hNj_ge).2
    have hlo := (hsand uj1 hNj1_ge).1
    have heq_j := horb j (le_of_lt hj)
    have heq_j1 := horb (j + 1) (by omega)
    change z5Scale 9 (z5Iter z5Theta j z₀) = z5Add ⟨2, 1⟩ uj at heq_j
    change z5Scale 9 (z5Iter z5Theta (j + 1) z₀) = z5Add ⟨2, 1⟩ uj1 at heq_j1
    rw [← heq_j, z5Norm_scale 9] at hhi
    rw [← heq_j1, z5Norm_scale 9] at hlo
    have h81 : (9 : ℤ).natAbs ^ 2 = 81 := by decide
    rw [h81] at hhi hlo
    omega

/-- Pure-kernel checker verifying strict norm growth for `steps` consecutive steps under `z5Step z5Theta`. -/
def checkZ5StrictGrowth : ℕ → Z5Int → Bool
  | 0, _ => true
  | steps + 1, z =>
    let nxt := z5Step z5Theta z
    decide (z5Norm z < z5Norm nxt) && checkZ5StrictGrowth steps nxt

private theorem checkZ5StrictGrowth_sound :
    ∀ steps z₀, checkZ5StrictGrowth steps z₀ = true →
      ∀ j < steps, z5Norm (z5Iter z5Theta j z₀) < z5Norm (z5Iter z5Theta (j + 1) z₀) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ hj; omega
  | succ steps ih =>
    intro z₀ h j hj
    unfold checkZ5StrictGrowth at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa [z5Iter] using h.1
    | succ j =>
      have hrec := ih (z5Step z5Theta z₀) h.2 j (by omega)
      simpa [z5Iter, Function.iterate_succ_apply] using hrec

private theorem cert_z5_20step_growth :
    checkZ5StrictGrowth 20 ⟨1514610, 233017⟩ = true := rfl

private theorem cert_z5_20step_ratio :
    decide (8673 * z5Norm ⟨1514610, 233017⟩ < 100 * z5Norm (z5Iter z5Theta 20 ⟨1514610, 233017⟩)) = true := rfl

private theorem cert_z5_toggle_257 :
    checkMinPeriodChunks z5ToggleStep ⟨-8825, -1117⟩ 32 8 0 (z5ToggleStep ⟨-8825, -1117⟩) = true := rfl

private theorem cert_z5_std_14 :
    checkMinPeriod (z5Step z5Theta) 14 ⟨-7, -3⟩ = true := rfl

/-- **Theorem 2.3 (`z5_concrete_20step_growth_and_257_cycle`)**:
Concrete pure-kernel certificates in `ℤ[√-5]` (`h = 2`):
1. `z₀ = (1514610, 233017)` (`N(z₀) > 10^{12}`) grows strictly for ALL `20` consecutive steps under
   `T_{√-5}`, amplifying its norm by `> 86.73×` (`≈ (5/4)^{20} = 86.736×`);
2. Standard `T_{√-5}` has a certified minimal `14`-cycle starting at `(-7, -3)`;
3. Ideal-class toggle `z5ToggleStep` has a certified minimal **`257`-cycle** starting at `(-8825, -1117)`! -/
theorem z5_concrete_20step_growth_and_257_cycle :
    (∀ j < 20, z5Norm (z5Iter z5Theta j ⟨1514610, 233017⟩) <
      z5Norm (z5Iter z5Theta (j + 1) ⟨1514610, 233017⟩)) ∧
    (8673 * z5Norm ⟨1514610, 233017⟩ < 100 * z5Norm (z5Iter z5Theta 20 ⟨1514610, 233017⟩)) ∧
    (z5Iter z5Theta 14 ⟨-7, -3⟩ = ⟨-7, -3⟩ ∧
      ∀ k, 0 < k → k < 14 → z5Iter z5Theta k ⟨-7, -3⟩ ≠ ⟨-7, -3⟩) ∧
    (z5ToggleIter 257 ⟨-8825, -1117⟩ = ⟨-8825, -1117⟩ ∧
      ∀ k, 0 < k → k < 257 → z5ToggleIter k ⟨-8825, -1117⟩ ≠ ⟨-8825, -1117⟩) := by
  have h257 := checkMinPeriodChunks_sound z5ToggleStep ⟨-8825, -1117⟩ 32 8 0 1 (by simpa using cert_z5_toggle_257)
  refine ⟨checkZ5StrictGrowth_sound 20 ⟨1514610, 233017⟩ cert_z5_20step_growth,
    of_decide_eq_true cert_z5_20step_ratio,
    checkMinPeriod_sound (z5Step z5Theta) (by decide) cert_z5_std_14,
    ⟨h257.1, fun k hk1 hk2 => h257.2 k (by omega) (by omega)⟩⟩

end NonEuclideanZSqrtMinus5

/-!
## §3. Split-Complex `ℤ[j]/(j² - 1)`: Transverse Contraction & Exact `3x + 1` Diagonal Isomorphism
-/

section SplitComplexCollatz

/-- Element `a + b · j` of the split-complex ring `ℤ[j]/(j² - 1)` (`j² = 1`, zero divisors `1 ± j`). -/
@[ext]
structure SplitComplex where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def splitAdd (z w : SplitComplex) : SplitComplex := ⟨z.a + w.a, z.b + w.b⟩
def splitMul (z w : SplitComplex) : SplitComplex := ⟨z.a * w.a + z.b * w.b, z.a * w.b + z.b * w.a⟩

/-- Diagonal idempotent homomorphism `φ : ℤ[j]/(j² - 1) → ℤ × ℤ`, `φ(a + b j) = (a + b, a - b)`. -/
def splitDiag (z : SplitComplex) : ℤ × ℤ := (z.a + z.b, z.a - z.b)

theorem splitDiag_mul (z w : SplitComplex) :
    splitDiag (splitMul z w) =
      ((splitDiag z).1 * (splitDiag w).1, (splitDiag z).2 * (splitDiag w).2) := by
  unfold splitDiag splitMul; dsimp only; ext <;> ring

theorem splitDiag_two_add_j : splitDiag ⟨2, 1⟩ = (3, 1) := rfl

/-- Split-complex Collatz map for multiplier `u = 2 + j` (`φ(2 + j) = (3, 1)`):
`z / 2` if `2 ∣ z`, else `((2 + j) z + r) / 2` with minimal bit shift `r ∈ {0, 1, j, 1 + j}`. -/
def splitStep (z : SplitComplex) : SplitComplex :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨z.a / 2, z.b / 2⟩
  else
    let na := 2 * z.a + z.b
    let nb := z.a + 2 * z.b
    ⟨(na + na % 2) / 2, (nb + nb % 2) / 2⟩

def splitIter (k : ℕ) (z : SplitComplex) : SplitComplex :=
  splitStep^[k] z

/-- Transverse distance `v(a + b j) := |a - b|` from the zero-divisor diagonal `a = b`. -/
def splitGap (z : SplitComplex) : ℕ :=
  (z.a - z.b).natAbs

/-- **Theorem 3.1 (`splitGap_step_contraction`) — 3-Line Unconditional Transverse Contraction**:
For EVERY `z : SplitComplex`:
1. `splitGap (splitStep z) ≤ (splitGap z + 1) / 2`;
2. `2 ≤ splitGap z → splitGap (splitStep z) < splitGap z`;
3. `splitGap z ≤ 1 → splitGap (splitStep z) ≤ 1` (the band `|a - b| ≤ 1` is forward-invariant!). -/
theorem splitGap_step_contraction (z : SplitComplex) :
    splitGap (splitStep z) ≤ (splitGap z + 1) / 2 ∧
    (2 ≤ splitGap z → splitGap (splitStep z) < splitGap z) ∧
    (splitGap z ≤ 1 → splitGap (splitStep z) ≤ 1) := by
  have h1 : splitGap (splitStep z) ≤ (splitGap z + 1) / 2 := by
    unfold splitGap splitStep
    split_ifs with h2
    · dsimp only; omega
    · dsimp only; omega
  exact ⟨h1, fun h2 => by omega, fun hle => by omega⟩

/-- **Theorem 3.2 (`splitGap_iter_collapse_band`) — Logarithmic Band Collapse**:
For EVERY `z : SplitComplex`, within `k = Nat.clog 2 (splitGap z)` steps the orbit collapses into
the 3-line band `|a - b| ≤ 1`, and stays in `|a - b| ≤ 1` for all subsequent steps! -/
theorem splitGap_iter_collapse_band (z : SplitComplex) :
    ∀ t ≥ Nat.clog 2 (splitGap z), splitGap (splitIter t z) ≤ 1 := by
  have hpow : ∀ k w, splitGap w ≤ 2 ^ k → splitGap (splitIter k w) ≤ 1 := by
    intro k
    induction k with
    | zero => intro w hw; simpa [splitIter] using hw
    | succ k ih =>
      intro w hw
      have hstep := (splitGap_step_contraction w).1
      have hle : splitGap (splitStep w) ≤ 2 ^ k := by
        rw [pow_succ'] at hw; omega
      have hrec := ih (splitStep w) hle
      simpa [splitIter, Function.iterate_succ_apply] using hrec
  have hinv : ∀ d w, splitGap w ≤ 1 → splitGap (splitIter d w) ≤ 1 := by
    intro d
    induction d with
    | zero => intro w hw; exact hw
    | succ d ih =>
      intro w hw
      have h1 := (splitGap_step_contraction w).2.2 hw
      simpa [splitIter, Function.iterate_succ_apply] using ih (splitStep w) h1
  intro t ht
  set k := Nat.clog 2 (splitGap z)
  have hk_le : splitGap z ≤ 2 ^ k := Nat.le_pow_clog (by decide) (splitGap z)
  have hk_band : splitGap (splitIter k z) ≤ 1 := hpow k z hk_le
  have htsub : t = (t - k) + k := by omega
  rw [htsub]
  unfold splitIter at hk_band ⊢
  rw [Function.iterate_add_apply]
  exact hinv (t - k) ((splitStep^[k]) z) hk_band

/-- **Theorem 3.3 (`splitStep_diag_isomorphism`) — Exact Diagonal Isomorphism with Classical `3x + 1`**:
Along the zero-divisor axis `a = b`, `splitStep` is IDENTICALLY the classical compressed `3x + 1`
Collatz map `compStepInt` on `ℤ` (and `compStep` / `collatzIter` on `ℕ`), giving an exact
equivalence with `CollatzConjecture`! -/
theorem splitStep_diag_isomorphism :
    (∀ a : ℤ, splitStep ⟨a, a⟩ = ⟨compStepInt a, compStepInt a⟩) ∧
    (∀ k : ℕ, ∀ a : ℤ, splitIter k ⟨a, a⟩ = ⟨compIterInt k a, compIterInt k a⟩) ∧
    (∀ k n : ℕ, splitIter k ⟨(n : ℤ), (n : ℤ)⟩ =
      ⟨(collatzIter (k + compOddCount k n) n : ℤ), (collatzIter (k + compOddCount k n) n : ℤ)⟩) ∧
    (CollatzConjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, splitIter k ⟨(n : ℤ), (n : ℤ)⟩ = ⟨1, 1⟩) := by
  have hstep : ∀ a : ℤ, splitStep ⟨a, a⟩ = ⟨compStepInt a, compStepInt a⟩ := by
    intro a
    unfold splitStep compStepInt
    by_cases hev : a % 2 = 0
    · simp only [hev, and_self, ↓reduceIte]
    · simp only [hev, and_self, ↓reduceIte]
      have h3a : (2 * a + a) % 2 = 1 := by omega
      have h3a' : (a + 2 * a) % 2 = 1 := by omega
      rw [h3a, h3a']
      ext <;> dsimp only <;> omega
  have hiter : ∀ k : ℕ, ∀ a : ℤ, splitIter k ⟨a, a⟩ = ⟨compIterInt k a, compIterInt k a⟩ := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      unfold splitIter compIterInt at ih ⊢
      rw [Function.iterate_succ_apply, hstep, ih, ← Function.iterate_succ_apply]
  have hnat_step : ∀ n : ℕ, compStepInt (n : ℤ) = (compStep n : ℤ) := by
    intro n
    unfold compStepInt compStep
    split_ifs <;> omega
  have hnat_iter : ∀ k n : ℕ, compIterInt k (n : ℤ) = (compIter k n : ℤ) := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih =>
      intro n
      unfold compIterInt compIter at ih ⊢
      rw [Function.iterate_succ_apply, hnat_step, ih, ← Function.iterate_succ_apply]
  have hcol : ∀ k n : ℕ, splitIter k ⟨(n : ℤ), (n : ℤ)⟩ =
      ⟨(collatzIter (k + compOddCount k n) n : ℤ), (collatzIter (k + compOddCount k n) n : ℤ)⟩ := by
    intro k n
    rw [hiter, hnat_iter, collatzIter_compIter]
  refine ⟨hstep, hiter, hcol, ?_⟩
  rw [collatzConjecture_iff_compConjecture]
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    exact ⟨k, by rw [hiter, hnat_iter, hk]; rfl⟩
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    rw [hiter, hnat_iter] at hk
    have ha : (compIter k n : ℤ) = 1 := congrArg SplitComplex.a hk
    exact ⟨k, by omega⟩

/-- Exact set of the `7` canonical split-complex cycle representatives (`4` fixed + `3` diagonal `3x + 1` cycles). -/
def isSplitCycleRep (z : SplitComplex) : Bool :=
  (z == ⟨0, 0⟩) || (z == ⟨-1, -1⟩) || (z == ⟨-1, 0⟩) || (z == ⟨0, -1⟩) ||
  (z == ⟨1, 1⟩) || (z == ⟨-10, -10⟩) || (z == ⟨-136, -136⟩)

/-- Bounded early-exit checker verifying `z` reaches one of the `7` cycle reps within `fuel` steps. -/
def checkSplitReachesRep : ℕ → SplitComplex → Bool
  | 0, z => isSplitCycleRep z
  | fuel + 1, z => if isSplitCycleRep z then true else checkSplitReachesRep fuel (splitStep z)

private theorem checkSplitReachesRep_sound :
    ∀ fuel z, checkSplitReachesRep fuel z = true →
      ∃ k ≤ fuel, isSplitCycleRep (splitIter k z) = true := by
  intro fuel
  induction fuel with
  | zero => intro z h; exact ⟨0, le_refl _, h⟩
  | succ fuel ih =>
    intro z h
    unfold checkSplitReachesRep at h
    split_ifs at h with hrep
    · exact ⟨0, Nat.zero_le _, hrep⟩
    · obtain ⟨k, hk, hdone⟩ := ih (splitStep z) h
      exact ⟨k + 1, by omega, by simpa [splitIter, Function.iterate_succ_apply] using hdone⟩

/-- Pure-kernel box list over `[-15, 15]²` (`961` points) for `splitStep`. -/
def splitBox15 : List SplitComplex :=
  (List.range 31).flatMap (fun ia =>
    (List.range 31).map (fun ib => ⟨(ia : ℤ) - 15, (ib : ℤ) - 15⟩))

theorem splitBox15_length : splitBox15.length = 961 := by
  unfold splitBox15
  simp [List.length_flatMap, List.map_const']

private def checkSplitRows (aStart rows : ℕ) : Bool :=
  forallNat (fun d =>
    forallNat (fun ib =>
      checkSplitReachesRep 75 ⟨((aStart + d : ℕ) : ℤ) - 15, (ib : ℤ) - 15⟩) 31) rows

private theorem cert_split_box15_0 : checkSplitRows 0 4 = true := rfl
private theorem cert_split_box15_1 : checkSplitRows 4 4 = true := rfl
private theorem cert_split_box15_2 : checkSplitRows 8 4 = true := rfl
private theorem cert_split_box15_3 : checkSplitRows 12 4 = true := rfl
private theorem cert_split_box15_4 : checkSplitRows 16 4 = true := rfl
private theorem cert_split_box15_5 : checkSplitRows 20 4 = true := rfl
private theorem cert_split_box15_6 : checkSplitRows 24 4 = true := rfl
private theorem cert_split_box15_7 : checkSplitRows 28 3 = true := rfl

private theorem checkSplitRows_sound {aStart rows : ℕ} (h : checkSplitRows aStart rows = true)
    {a b : ℤ} (ha_lo : (aStart : ℤ) - 15 ≤ a) (ha_hi : a < ((aStart + rows : ℕ) : ℤ) - 15)
    (hb1 : -15 ≤ b) (hb2 : b ≤ 15) :
    checkSplitReachesRep 75 ⟨a, b⟩ = true := by
  have hd_cast : ((a + 15 - (aStart : ℤ)).toNat : ℤ) = a + 15 - (aStart : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have hb_cast : ((b + 15).toNat : ℤ) = b + 15 := Int.toNat_of_nonneg (by omega)
  have h1 := forallNat_sound rows h (a + 15 - (aStart : ℤ)).toNat (by omega)
  have h2 := forallNat_sound 31 h1 (b + 15).toNat (by omega)
  have heq : (⟨(((aStart + (a + 15 - (aStart : ℤ)).toNat : ℕ) : ℤ) - 15),
      (((b + 15).toNat : ℤ) - 15)⟩ : SplitComplex) = ⟨a, b⟩ := by
    ext <;> dsimp only <;> omega
  rw [heq] at h2
  exact h2

/-- **Theorem 3.4 (`split_complex_seven_cycles_and_box15`)**:
Exact certification of all `7` split-complex cycles (`4` fixed points + diagonal `3x + 1` cycles
of minimal periods `2`, `3`, `11`) and exhaustive verification that ALL `961` points in `[-15, 15]²`
reach these `7` cycles within `≤ 75` steps! -/
theorem split_complex_seven_cycles_and_box15 :
    (splitStep ⟨0, 0⟩ = ⟨0, 0⟩ ∧ splitStep ⟨-1, -1⟩ = ⟨-1, -1⟩ ∧
      splitStep ⟨-1, 0⟩ = ⟨-1, 0⟩ ∧ splitStep ⟨0, -1⟩ = ⟨0, -1⟩) ∧
    (splitIter 2 ⟨1, 1⟩ = ⟨1, 1⟩ ∧ ∀ k, 0 < k → k < 2 → splitIter k ⟨1, 1⟩ ≠ ⟨1, 1⟩) ∧
    (splitIter 3 ⟨-10, -10⟩ = ⟨-10, -10⟩ ∧ ∀ k, 0 < k → k < 3 → splitIter k ⟨-10, -10⟩ ≠ ⟨-10, -10⟩) ∧
    (splitIter 11 ⟨-136, -136⟩ = ⟨-136, -136⟩ ∧ ∀ k, 0 < k → k < 11 → splitIter k ⟨-136, -136⟩ ≠ ⟨-136, -136⟩) ∧
    (splitBox15.length = 961 ∧
      ∀ a b : ℤ, -15 ≤ a → a ≤ 15 → -15 ≤ b → b ≤ 15 →
        ∃ k ≤ 75, isSplitCycleRep (splitIter k ⟨a, b⟩) = true) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩,
    checkMinPeriod_sound splitStep (by decide) (by rfl),
    checkMinPeriod_sound splitStep (by decide) (by rfl),
    checkMinPeriod_sound splitStep (by decide) (by rfl),
    splitBox15_length, ?_⟩
  intro a b ha1 ha2 hb1 hb2
  have hok : checkSplitReachesRep 75 ⟨a, b⟩ = true := by
    by_cases h0 : a < -11
    · exact checkSplitRows_sound cert_split_box15_0 (by omega) (by omega) hb1 hb2
    · by_cases h1 : a < -7
      · exact checkSplitRows_sound cert_split_box15_1 (by omega) (by omega) hb1 hb2
      · by_cases h2 : a < -3
        · exact checkSplitRows_sound cert_split_box15_2 (by omega) (by omega) hb1 hb2
        · by_cases h3 : a < 1
          · exact checkSplitRows_sound cert_split_box15_3 (by omega) (by omega) hb1 hb2
          · by_cases h4 : a < 5
            · exact checkSplitRows_sound cert_split_box15_4 (by omega) (by omega) hb1 hb2
            · by_cases h5 : a < 9
              · exact checkSplitRows_sound cert_split_box15_5 (by omega) (by omega) hb1 hb2
              · by_cases h6 : a < 13
                · exact checkSplitRows_sound cert_split_box15_6 (by omega) (by omega) hb1 hb2
                · exact checkSplitRows_sound cert_split_box15_7 (by omega) (by omega) hb1 hb2
  exact checkSplitReachesRep_sound 75 ⟨a, b⟩ hok

end SplitComplexCollatz

/-!
## §4. Universal Finite-Field Polynomial Collatz HMYZ-Breakdown (`𝔽_{p^r}[t]` & Prime `𝔽_3[t]`)
-/

section FiniteFieldPolynomialCollatz

/-- Universal compressed HMYZ function-field Collatz map over ANY commutative ring `R`:
- if `t ∣ P` (`P.coeff 0 = 0`), return `P / t = P.divX`;
- otherwise return `((t + 1) * P - P(0)) / t = P + P.divX`. -/
noncomputable def polyCollatzStep {R : Type*} [CommRing R] [DecidableEq R]
    (P : Polynomial R) : Polynomial R :=
  if P.coeff 0 = 0 then P.divX else ((X + 1) * P - C (P.coeff 0)).divX

/-- Linear shift-add operator `(I + S)(P) = P + P.divX` on `Polynomial R`. -/
noncomputable def shiftAdd {R : Type*} [CommRing R] (P : Polynomial R) : Polynomial R :=
  P + P.divX

/-- Exact identity: whenever `P.coeff 0 ≠ 0`, `polyCollatzStep P = shiftAdd P = P + P.divX`. -/
theorem polyCollatzStep_eq_shiftAdd {R : Type*} [CommRing R] [DecidableEq R]
    {P : Polynomial R} (h0 : P.coeff 0 ≠ 0) :
    polyCollatzStep P = shiftAdd P := by
  unfold polyCollatzStep shiftAdd
  simp only [h0, ↓reduceIte]
  have hsplit : (X + 1) * P - C (P.coeff 0) = X * (P + P.divX) := by
    have hdiv := Polynomial.divX_mul_X_add P
    have hmul : X * P.divX = P - C (P.coeff 0) := by
      have : P.divX * X = P - C (P.coeff 0) := eq_sub_of_add_eq hdiv
      rw [mul_comm]; exact this
    calc (X + 1) * P - C (P.coeff 0)
        = X * P + (P - C (P.coeff 0)) := by ring
      _ = X * P + X * P.divX := by rw [hmul]
      _ = X * (P + P.divX) := by ring
  rw [hsplit]
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

/-- Exact match on `𝔽_2[t]`: `polyCollatzStep` coincides identically with committed
`FunctionFieldAndCyclotomicCollatz.f2CollatzStep`! -/
theorem polyCollatzStep_eq_f2CollatzStep (f : Polynomial (ZMod 2)) :
    polyCollatzStep f = FunctionFieldAndCyclotomicCollatz.f2CollatzStep f := by
  unfold polyCollatzStep FunctionFieldAndCyclotomicCollatz.f2CollatzStep
    FunctionFieldAndCyclotomicCollatz.f2CollatzStepM
  by_cases h0 : f.coeff 0 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have h1 : f.coeff 0 = 1 := by
      generalize hc : f.coeff 0 = c at h0 ⊢
      fin_cases c
      · exact absurd rfl h0
      · rfl
    rw [h1, map_one]
    have hneg : (-1 : Polynomial (ZMod 2)) = 1 := by
      ext n; cases n with
      | zero => simp
      | succ n => simp [Polynomial.coeff_one]
    rw [sub_eq_add_neg, hneg]

/-- **Exact Binomial Expansion of `(I + S)^n P`**:
for ANY commutative ring `R`, ANY `P : Polynomial R`, and ALL `n, j : ℕ`:
`((shiftAdd^[n]) P).coeff j = ∑ r ∈ range (n + 1), C(n, r) * P.coeff (j + r)`. -/
theorem shiftAdd_iter_coeff {R : Type*} [CommRing R] (P : Polynomial R) :
    ∀ n j : ℕ, ((shiftAdd^[n]) P).coeff j =
      ∑ r ∈ Finset.range (n + 1), (Nat.choose n r : R) * P.coeff (j + r) := by
  intro n
  induction n with
  | zero => intro j; simp
  | succ n ih =>
    intro j
    rw [Function.iterate_succ_apply']
    change ((shiftAdd^[n]) P + ((shiftAdd^[n]) P).divX).coeff j = _
    rw [Polynomial.coeff_add, Polynomial.coeff_divX, ih j, ih (j + 1)]
    rw [Finset.sum_range_succ' (fun r => (Nat.choose n r : R) * P.coeff (j + r)) n]
    rw [Finset.sum_range_succ (fun r => (Nat.choose n r : R) * P.coeff (j + 1 + r)) n]
    rw [Finset.sum_range_succ' (fun r => (Nat.choose (n + 1) r : R) * P.coeff (j + r)) (n + 1)]
    rw [Finset.sum_range_succ (fun r => (Nat.choose (n + 1) (r + 1) : R) * P.coeff (j + (r + 1))) n]
    have hmid :
        (∑ r ∈ Finset.range n, (Nat.choose n (r + 1) : R) * P.coeff (j + (r + 1))) +
        (∑ r ∈ Finset.range n, (Nat.choose n r : R) * P.coeff (j + 1 + r)) =
        ∑ r ∈ Finset.range n, (Nat.choose (n + 1) (r + 1) : R) * P.coeff (j + (r + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show j + 1 + r = j + (r + 1) by omega, Nat.choose_succ_succ]
      push_cast; ring
    have h0 : (Nat.choose n 0 : R) = (Nat.choose (n + 1) 0 : R) := by simp
    have hn : (Nat.choose n n : R) = (Nat.choose (n + 1) (n + 1) : R) := by simp
    have hidx : j + 1 + n = j + (n + 1) := by omega
    rw [hidx, h0, hn]
    linear_combination hmid

/-- Exact coefficients of `(I + S)^n (1 + ω X^d)` (`d ≥ 1`):
- at `j = 0`: `1 + C(n, d) * ω`;
- at `1 ≤ j ≤ d`: `C(n, d - j) * ω`;
- at `j > d`: `0`. -/
theorem shiftAdd_iter_binomial_poly {R : Type*} [CommRing R] (ω : R) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    let P : Polynomial R := 1 + C ω * X ^ d
    ((shiftAdd^[n]) P).coeff 0 = 1 + (Nat.choose n d : R) * ω ∧
    (∀ j, 1 ≤ j → j ≤ d → ((shiftAdd^[n]) P).coeff j = (Nat.choose n (d - j) : R) * ω) ∧
    (∀ j, d < j → ((shiftAdd^[n]) P).coeff j = 0) := by
  intro P
  have hPcoeff : ∀ k : ℕ, P.coeff k = (if k = 0 then (1 : R) else 0) + (if k = d then ω else 0) := by
    intro k
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [shiftAdd_iter_coeff]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        (Nat.choose n r : R) * P.coeff (0 + r) =
          (if r = 0 then (1 : R) else 0) + (if r = d then (Nat.choose n d : R) * ω else 0) := by
      intro r _
      rw [zero_add, hPcoeff r, mul_add]
      congr 1
      · split_ifs with hr <;> simp [hr]
      · split_ifs with hr <;> simp [hr]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hs1 : (∑ r ∈ Finset.range (n + 1), if r = 0 then (1 : R) else 0) = 1 := by
      rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0 (fun _ => (1 : R))]
      simp
    have hs2 : (∑ r ∈ Finset.range (n + 1), if r = d then (Nat.choose n d : R) * ω else 0) =
        (Nat.choose n d : R) * ω := by
      rw [Finset.sum_ite_eq' (Finset.range (n + 1)) d (fun _ => (Nat.choose n d : R) * ω)]
      by_cases hdn : d ∈ Finset.range (n + 1)
      · simp [hdn]
      · simp only [hdn, ↓reduceIte]
        have hlt : n < d := by rw [Finset.mem_range] at hdn; omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    rw [hs1, hs2]
  · intro j hj1 hjd
    rw [shiftAdd_iter_coeff]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        (Nat.choose n r : R) * P.coeff (j + r) =
          if r = d - j then (Nat.choose n (d - j) : R) * ω else 0 := by
      intro r _
      rw [hPcoeff (j + r)]
      have hne0 : j + r ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, zero_add]
      by_cases hrd : r = d - j
      · have hsum : j + r = d := by omega
        rw [hsum, hrd]; simp only [↓reduceIte]
      · have hsum : j + r ≠ d := by omega
        simp only [hsum, hrd, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hmem : d - j ∈ Finset.range (n + 1)
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      have hlt : n < d - j := by rw [Finset.mem_range] at hmem; omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  · intro j hjd
    rw [shiftAdd_iter_coeff]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hPcoeff (j + r)]
    have h1 : j + r ≠ 0 := by omega
    have h2 : j + r ≠ d := by omega
    simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]

private theorem coeff_one_add_C_mul_X_pow {R : Type*} [CommRing R] (ω : R) {d : ℕ} (hd : 1 ≤ d) :
    ((1 + C ω * X ^ d : Polynomial R).coeff 0 = 1) ∧
    ((1 + C ω * X ^ d : Polynomial R).coeff d = ω) ∧
    (∀ k, k ≠ 0 → k ≠ d → (1 + C ω * X ^ d : Polynomial R).coeff k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
      ↓reduceIte, show (0 : ℕ) ≠ d by omega, add_zero]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
      ↓reduceIte, show d ≠ 0 by omega, zero_add]
  · intro k hk0 hkd
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X_pow,
      hk0, hkd, ↓reduceIte, add_zero]

/-- If `((shiftAdd^[n]) P).coeff 0 ≠ 0` for every `n`, then `polyCollatzStep` never divides by `t`
and coincides with `shiftAdd` at every iterate `n : ℕ`. -/
theorem polyCollatzStep_iter_eq_shiftAdd {R : Type*} [CommRing R] [DecidableEq R]
    {P : Polynomial R} (hnever : ∀ n : ℕ, ((shiftAdd^[n]) P).coeff 0 ≠ 0) :
    ∀ n : ℕ, (polyCollatzStep^[n]) P = (shiftAdd^[n]) P := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' polyCollatzStep n P, ih,
        polyCollatzStep_eq_shiftAdd (hnever n), ← Function.iterate_succ_apply' shiftAdd n P]

/-! ### Lucas's Theorem Corollaries (Using `Mathlib.Data.Nat.Choose.Lucas`) -/

/-- **Iterated Lucas Theorem for `p^k`-Multiples**:
for every prime `p` and all `n, c, k : ℕ`, `C(n, c * p^k) ≡ C(n / p^k, c) [MOD p]`. -/
theorem choose_mul_prime_pow_modEq {p : ℕ} (hp : p.Prime) (c : ℕ) :
    ∀ k n : ℕ, Nat.choose n (c * p ^ k) ≡ Nat.choose (n / p ^ k) c [MOD p] := by
  intro k
  induction k with
  | zero => intro n; simp [Nat.ModEq]
  | succ k ih =>
    intro n
    have hmul : c * p ^ (k + 1) = p * (c * p ^ k) := by rw [pow_succ']; ring
    have hmod0 : (c * p ^ (k + 1)) % p = 0 := by rw [hmul, Nat.mul_mod_right]
    have hdiv : (c * p ^ (k + 1)) / p = c * p ^ k := by
      rw [hmul, Nat.mul_div_right _ hp.pos]
    have hluc := @Choose.choose_modEq_choose_mod_mul_choose_div_nat n (c * p ^ (k + 1)) p ⟨hp⟩
    rw [hmod0, hdiv, Nat.choose_zero_right, one_mul] at hluc
    have hrec := ih (n / p)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hrec
    exact hluc.trans hrec

/-- For prime `p` and `0 < r < p^k`, `p ∣ Nat.choose (p^k) r`. -/
theorem prime_dvd_choose_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ k r : ℕ, 0 < r → r < p ^ k → p ∣ Nat.choose (p ^ k) r := by
  intro k
  induction k with
  | zero => intro r hr1 hr2; simp at hr2; omega
  | succ k ih =>
    intro r hr1 hr2
    have hluc := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (p ^ (k + 1)) r p ⟨hp⟩
    have hp_mod : p ^ (k + 1) % p = 0 := by rw [pow_succ', Nat.mul_mod_right]
    have hp_div : p ^ (k + 1) / p = p ^ k := by rw [pow_succ', Nat.mul_div_right _ hp.pos]
    rw [hp_mod, hp_div] at hluc
    by_cases hrmod : r % p = 0
    · rw [hrmod, Nat.choose_zero_right, one_mul] at hluc
      have hrdiv_pos : 0 < r / p := by
        have := Nat.div_add_mod r p; have := hp.pos; nlinarith
      have hrdiv_lt : r / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hr2
      have hdvd := ih (r / p) hrdiv_pos hrdiv_lt
      exact Nat.dvd_of_mod_eq_zero (by change _ % p = _ % p at hluc; rw [hluc, Nat.mod_eq_zero_of_dvd hdvd])
    · have hch0 : Nat.choose 0 (r % p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, zero_mul] at hluc
      exact Nat.dvd_of_mod_eq_zero (by change _ % p = 0 % p at hluc; simpa using hluc)

/-- Elementary `p`-adic valuation factorization: every `n ≥ 1` writes as `n = q * p^e` with `¬ p ∣ q`. -/
private theorem exists_prime_pow_factor {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ e q : ℕ, n = q * p ^ e ∧ ¬ p ∣ q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hmlt : m < p * m := by have := hp.two_le; nlinarith
      obtain ⟨e, q, hmq, hq⟩ := ih m hmlt hm1
      refine ⟨e + 1, q, ?_, hq⟩
      rw [hmq, pow_succ']; ring
    · exact ⟨0, n, by simp, hdvd⟩

/-- **Theorem 4.1 (`polyCollatz_exact_period_of_nonprime_coeff`) — Universal Finite-Field Breakdown**:
For ANY prime `p`, ANY `[CommRing R] [DecidableEq R]` with `[CharP R p]`, ANY element `ω : R`
avoiding the prime subring (`∀ c : ℕ, 1 + (c : R) * ω ≠ 0` and `∀ c : ℕ, ¬ p ∣ c → (c : R) * ω ≠ 0`),
and EVERY degree `d ≥ 1`, the polynomial `P_d(t) = 1 + ω t^d`:
1. NEVER hits `t ∣ ·` along the entire orbit (`∀ n, (T^[n] P_d).coeff 0 ≠ 0`);
2. Forms an **exact pure cycle of minimal period `T = p ^ (Nat.log p d + 1)`**! -/
theorem polyCollatz_exact_period_of_nonprime_coeff {R : Type*} [CommRing R] [DecidableEq R]
    {p : ℕ} (hp : p.Prime) [CharP R p] {ω : R}
    (havoid : ∀ c : ℕ, 1 + (c : R) * ω ≠ 0)
    (hnt : ∀ c : ℕ, ¬ p ∣ c → (c : R) * ω ≠ 0)
    {d : ℕ} (hd : 1 ≤ d) :
    let P : Polynomial R := 1 + C ω * X ^ d
    let T : ℕ := p ^ (Nat.log p d + 1)
    (∀ n : ℕ, ((polyCollatzStep^[n]) P).coeff 0 ≠ 0) ∧
    (polyCollatzStep^[T]) P = P ∧
    (∀ n : ℕ, 0 < n → n < T → (polyCollatzStep^[n]) P ≠ P) := by
  intro P T
  have ⟨hP0, hPd, hPother⟩ := coeff_one_add_C_mul_X_pow ω hd
  have hnever : ∀ n : ℕ, ((shiftAdd^[n]) P).coeff 0 ≠ 0 := by
    intro n
    rw [(shiftAdd_iter_binomial_poly ω hd n).1]
    exact havoid (Nat.choose n d)
  have hiter := polyCollatzStep_iter_eq_shiftAdd hnever
  have hd_lt_T : d < T := Nat.lt_pow_succ_log_self hp.one_lt d
  have hlog_le_d : p ^ Nat.log p d ≤ d := Nat.pow_log_le_self p (by omega)
  have hchar_dvd : ∀ m : ℕ, p ∣ m → (m : R) = 0 := fun m hm =>
    (CharP.cast_eq_zero_iff R p m).mpr hm
  refine ⟨fun n => by rw [hiter n]; exact hnever n, ?_, ?_⟩
  · -- Period T = p^(log_p d + 1) closes cleanly
    rw [hiter T]
    ext j
    by_cases hj0 : j = 0
    · rw [hj0, (shiftAdd_iter_binomial_poly ω hd T).1, hP0]
      rw [hchar_dvd _ (prime_dvd_choose_prime_pow hp (Nat.log p d + 1) d (by omega) hd_lt_T),
          zero_mul, add_zero]
    · by_cases hjd : j = d
      · rw [hjd, (shiftAdd_iter_binomial_poly ω hd T).2.1 d hd (le_refl _), hPd, Nat.sub_self]
        simp
      · by_cases hjlt : j < d
        · rw [(shiftAdd_iter_binomial_poly ω hd T).2.1 j (by omega) (le_of_lt hjlt), hPother j hj0 hjd]
          rw [hchar_dvd _ (prime_dvd_choose_prime_pow hp (Nat.log p d + 1) (d - j) (by omega) (by omega)),
              zero_mul]
        · rw [(shiftAdd_iter_binomial_poly ω hd T).2.2 j (by omega), hPother j hj0 hjd]
  · -- Exact minimality of period T
    intro n hn1 hnT heq
    rw [hiter n] at heq
    obtain ⟨e, q, hnq, hq⟩ := exists_prime_pow_factor hp n (by omega)
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; simp at hnq; omega)
    have hpe_le_n : p ^ e ≤ n := by
      rw [hnq]; exact Nat.le_mul_of_pos_left _ hq_pos
    have hpe_lt_T : p ^ e < p ^ (Nat.log p d + 1) := lt_of_le_of_lt hpe_le_n hnT
    have he_le : e ≤ Nat.log p d := by
      by_contra hgt
      have hge : Nat.log p d + 1 ≤ e := by omega
      have := Nat.pow_le_pow_right hp.pos hge
      omega
    have hpe_le_d : p ^ e ≤ d := le_trans (Nat.pow_le_pow_right hp.pos he_le) hlog_le_d
    -- Lucas: C(n, p^e) ≡ q [MOD p], so p ∤ C(n, p^e)
    have hluc : Nat.choose n (p ^ e) ≡ q [MOD p] := by
      have h1 := choose_mul_prime_pow_modEq hp 1 e n
      rw [one_mul] at h1
      have hdiv : n / p ^ e = q := by
        rw [hnq, Nat.mul_div_left _ (Nat.pow_pos hp.pos)]
      rw [hdiv, Nat.choose_one_right] at h1
      exact h1
    have hndvd : ¬ p ∣ Nat.choose n (p ^ e) := by
      intro hdvd
      change _ % p = _ % p at hluc
      have hmod0 : q % p = 0 := by rw [← hluc, Nat.mod_eq_zero_of_dvd hdvd]
      exact hq (Nat.dvd_of_mod_eq_zero hmod0)
    have hcoeff_nz : (Nat.choose n (p ^ e) : R) * ω ≠ 0 := hnt _ hndvd
    by_cases hpe_eq : p ^ e = d
    · have hc0 := congrArg (fun f : Polynomial R => f.coeff 0) heq
      rw [(shiftAdd_iter_binomial_poly ω hd n).1, ← hpe_eq, hP0] at hc0
      exact hcoeff_nz (by linear_combination hc0)
    · set j := d - p ^ e
      have hj1 : 1 ≤ j := by omega
      have hjd : j < d := by have := Nat.pow_pos (n := e) hp.pos; omega
      have hdj : d - j = p ^ e := by omega
      have hcj := congrArg (fun f : Polynomial R => f.coeff j) heq
      rw [(shiftAdd_iter_binomial_poly ω hd n).2.1 j hj1 (le_of_lt hjd), hdj,
          hPother j (by omega) (by omega)] at hcj
      exact hcoeff_nz hcj

/-- Field specialization: in ANY field `K` of prime characteristic `p`, ANY element `ω ∉ 𝔽_p`
(`∀ c : ZMod p, ω ≠ c`) automatically satisfies the hypotheses of
`polyCollatz_exact_period_of_nonprime_coeff`, covering ALL non-prime finite fields `𝔽_{p^r}[t]` (`r ≥ 2`)! -/
theorem polyCollatz_exact_period_of_field_nonprime {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} (hp : p.Prime) [CharP K p] {ω : K}
    (hnotFp : ∀ c : ℕ, ω ≠ (c : K)) {d : ℕ} (hd : 1 ≤ d) :
    let P : Polynomial K := 1 + C ω * X ^ d
    let T : ℕ := p ^ (Nat.log p d + 1)
    (∀ n : ℕ, ((polyCollatzStep^[n]) P).coeff 0 ≠ 0) ∧
    (polyCollatzStep^[T]) P = P ∧
    (∀ n : ℕ, 0 < n → n < T → (polyCollatzStep^[n]) P ≠ P) := by
  have hω_ne0 : ω ≠ 0 := by simpa using hnotFp 0
  have hnt : ∀ c : ℕ, ¬ p ∣ c → (c : K) * ω ≠ 0 := by
    intro c hc
    have hc_ne0 : (c : K) ≠ 0 := fun h0 => hc ((CharP.cast_eq_zero_iff K p c).mp h0)
    exact mul_ne_zero hc_ne0 hω_ne0
  have havoid : ∀ c : ℕ, 1 + (c : K) * ω ≠ 0 := by
    intro c h0
    by_cases hdvd : p ∣ c
    · have hc0 : (c : K) = 0 := (CharP.cast_eq_zero_iff K p c).mpr hdvd
      rw [hc0, zero_mul, add_zero] at h0
      exact one_ne_zero h0
    · have hcop : Nat.Coprime c p := (hp.coprime_iff_not_dvd.mpr hdvd).symm
      -- Find m : ℕ with c * m ≡ p - 1 [MOD p], so (c : K) * (m : K) = -1, giving ω = (m : K)
      obtain ⟨u, hu⟩ : ∃ u : ℕ, c * u ≡ 1 [MOD p] := by
        refine ⟨(Nat.gcdA c p % (p : ℤ)).toNat, ?_⟩
        have hbez : (c : ℤ) * Nat.gcdA c p + (p : ℤ) * Nat.gcdB c p = 1 := by
          have h := Nat.gcd_eq_gcd_ab c p
          rw [hcop.gcd_eq_one] at h; simpa using h.symm
        have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        have hrem_nn : 0 ≤ Nat.gcdA c p % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
        have hcast : (((Nat.gcdA c p % (p : ℤ)).toNat : ℕ) : ℤ) = Nat.gcdA c p % (p : ℤ) :=
          Int.toNat_of_nonneg hrem_nn
        rw [Nat.ModEq, ← Int.natCast_inj]
        push_cast
        rw [hcast]
        have hmod : (c : ℤ) * (Nat.gcdA c p % (p : ℤ)) % (p : ℤ) = 1 % (p : ℤ) := by
          have h1 : (c : ℤ) * (Nat.gcdA c p % (p : ℤ)) ≡ (c : ℤ) * Nat.gcdA c p [ZMOD (p : ℤ)] :=
            Int.ModEq.mul_left _ (Int.mod_modEq _ _)
          have h2 : (c : ℤ) * Nat.gcdA c p ≡ 1 [ZMOD (p : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            exact ⟨Nat.gcdB c p, by linarith⟩
          exact h1.trans h2
        simpa using hmod
      set m := (p - 1) * u
      have hcm : (c : K) * (m : K) = -1 := by
        have hdvd1 : p ∣ c * m + 1 := by
          have h1 : c * ((p - 1) * u) = (p - 1) * (c * u) := by ring
          have h2 : (p - 1) * (c * u) + 1 ≡ (p - 1) * 1 + 1 [MOD p] :=
            (hu.mul_left (p - 1)).add_right 1
          have h3 : (p - 1) * 1 + 1 = p := by have := hp.one_lt; omega
          rw [h3] at h2
          rw [show c * m + 1 = (p - 1) * (c * u) + 1 by dsimp only [m]; rw [h1]]
          exact Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
        have hzero : ((c * m + 1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hdvd1
        push_cast at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      have hω_eq : ω = (m : K) := by
        have hc_ne0 : (c : K) ≠ 0 := fun hz => hdvd ((CharP.cast_eq_zero_iff K p c).mp hz)
        have hmul : (c : K) * ω = (c : K) * (m : K) := by
          rw [hcm]; exact eq_neg_of_add_eq_zero_right h0
        exact mul_left_cancel₀ hc_ne0 hmul
      exact hnotFp m hω_eq
  exact polyCollatz_exact_period_of_nonprime_coeff hp havoid hnt hd

/-! ### Concrete Non-Prime Finite Fields `𝔽_4` (`ω² = ω + 1`) & `𝔽_9` (`ι² = -1`) -/

/-- Explicit concrete field `𝔽_4 = 𝔽_2[ω]/(ω² + ω + 1)` represented as pairs `(a, b) : ZMod 2 × ZMod 2`. -/
@[ext]
structure F4 where
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq, Repr

namespace F4
def zero : F4 := ⟨0, 0⟩
def one : F4 := ⟨1, 0⟩
def omega : F4 := ⟨0, 1⟩
def add (x y : F4) : F4 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : F4) : F4 := ⟨-x.a, -x.b⟩
def sub (x y : F4) : F4 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : F4) : F4 := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

instance : Zero F4 := ⟨zero⟩
instance : One F4 := ⟨one⟩
instance : Add F4 := ⟨add⟩
instance : Neg F4 := ⟨neg⟩
instance : Sub F4 := ⟨sub⟩
instance : Mul F4 := ⟨mul⟩
instance : NatCast F4 := ⟨fun n => ⟨(n : ZMod 2), 0⟩⟩
instance : IntCast F4 := ⟨fun n => ⟨(n : ZMod 2), 0⟩⟩

@[simp] theorem zero_a : (0 : F4).a = 0 := rfl
@[simp] theorem zero_b : (0 : F4).b = 0 := rfl
@[simp] theorem one_a : (1 : F4).a = 1 := rfl
@[simp] theorem one_b : (1 : F4).b = 0 := rfl
@[simp] theorem omega_a : omega.a = 0 := rfl
@[simp] theorem omega_b : omega.b = 1 := rfl
@[simp] theorem add_a (x y : F4) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : F4) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : F4) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : F4) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : F4) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : F4) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : F4) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] theorem mul_b (x y : F4) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : F4).a = (n : ZMod 2) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : F4).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : F4).a = (n : ZMod 2) := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : F4).b = 0 := rfl

instance : CommRing F4 where
  zero := zero
  one := one
  add := add
  neg := neg
  sub := sub
  mul := mul
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨(n : ZMod 2), 0⟩
  intCast n := ⟨(n : ZMod 2), 0⟩
  add_assoc x y z := by ext <;> dsimp [add] <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> dsimp [add] <;> ring
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc x y z := by ext <;> dsimp [mul] <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> dsimp [mul, add] <;> ring
  right_distrib x y z := by ext <;> dsimp [mul, add] <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> dsimp [mul] <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [neg]

instance : CharP F4 2 :=
  (charP_iff F4 2).mpr fun n => by
    constructor
    · intro h
      have ha : (n : ZMod 2) = 0 := congrArg F4.a h
      exact (ZMod.natCast_eq_zero_iff n 2).mp ha
    · intro h
      ext
      · exact (ZMod.natCast_eq_zero_iff n 2).mpr h
      · rfl

theorem omega_sq : omega * omega = omega + 1 := by decide
theorem isField_inv : ∀ x : F4, x ≠ 0 → ∃ y : F4, x * y = 1 := by
  rintro ⟨a, b⟩ hne
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · exact ⟨⟨1, 1⟩, by decide⟩
  · exact ⟨⟨1, 0⟩, by decide⟩
  · exact ⟨⟨0, 1⟩, by decide⟩

end F4

/-- Explicit concrete field `𝔽_9 = 𝔽_3[ι]/(ι² + 1)` represented as pairs `(a, b) : ZMod 3 × ZMod 3`. -/
@[ext]
structure F9 where
  a : ZMod 3
  b : ZMod 3
  deriving DecidableEq, Repr

namespace F9
def zero : F9 := ⟨0, 0⟩
def one : F9 := ⟨1, 0⟩
def i : F9 := ⟨0, 1⟩
def add (x y : F9) : F9 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : F9) : F9 := ⟨-x.a, -x.b⟩
def sub (x y : F9) : F9 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : F9) : F9 := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Zero F9 := ⟨zero⟩
instance : One F9 := ⟨one⟩
instance : Add F9 := ⟨add⟩
instance : Neg F9 := ⟨neg⟩
instance : Sub F9 := ⟨sub⟩
instance : Mul F9 := ⟨mul⟩
instance : NatCast F9 := ⟨fun n => ⟨(n : ZMod 3), 0⟩⟩
instance : IntCast F9 := ⟨fun n => ⟨(n : ZMod 3), 0⟩⟩

@[simp] theorem zero_a : (0 : F9).a = 0 := rfl
@[simp] theorem zero_b : (0 : F9).b = 0 := rfl
@[simp] theorem one_a : (1 : F9).a = 1 := rfl
@[simp] theorem one_b : (1 : F9).b = 0 := rfl
@[simp] theorem i_a : i.a = 0 := rfl
@[simp] theorem i_b : i.b = 1 := rfl
@[simp] theorem add_a (x y : F9) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : F9) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : F9) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : F9) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : F9) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : F9) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : F9) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : F9) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : F9).a = (n : ZMod 3) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : F9).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : F9).a = (n : ZMod 3) := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : F9).b = 0 := rfl

instance : CommRing F9 where
  zero := zero
  one := one
  add := add
  neg := neg
  sub := sub
  mul := mul
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨(n : ZMod 3), 0⟩
  intCast n := ⟨(n : ZMod 3), 0⟩
  add_assoc x y z := by ext <;> dsimp [add] <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> dsimp [add] <;> ring
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc x y z := by ext <;> dsimp [mul] <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> dsimp [mul, add] <;> ring
  right_distrib x y z := by ext <;> dsimp [mul, add] <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> dsimp [mul] <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [neg]

instance : CharP F9 3 :=
  (charP_iff F9 3).mpr fun n => by
    constructor
    · intro h
      have ha : (n : ZMod 3) = 0 := congrArg F9.a h
      exact (ZMod.natCast_eq_zero_iff n 3).mp ha
    · intro h
      ext
      · exact (ZMod.natCast_eq_zero_iff n 3).mpr h
      · rfl

theorem i_sq : i * i = -1 := by decide
theorem isField_inv : ∀ x : F9, x ≠ 0 → ∃ y : F9, x * y = 1 := by
  rintro ⟨a, b⟩ hne
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · exact ⟨⟨0, 2⟩, by decide⟩
  · exact ⟨⟨0, 1⟩, by decide⟩
  · exact ⟨⟨1, 0⟩, by decide⟩
  · exact ⟨⟨2, 1⟩, by decide⟩
  · exact ⟨⟨2, 2⟩, by decide⟩
  · exact ⟨⟨2, 0⟩, by decide⟩
  · exact ⟨⟨1, 1⟩, by decide⟩
  · exact ⟨⟨1, 2⟩, by decide⟩

end F9

/-- **Theorem 4.2 (`f4_and_f9_polyCollatz_exact_period_every_degree`)**:
Concrete instantiations on `𝔽_4[t]` and `𝔽_9[t]`:
- On `𝔽_4[t]`, for EVERY degree `d ≥ 1`, `P_d(t) = 1 + ω t^d` avoids `t ∣ ·` forever and forms an
  exact pure cycle of minimal period `2 ^ (Nat.log 2 d + 1)`;
- On `𝔽_9[t]`, for EVERY degree `d ≥ 1`, `Q_d(t) = 1 + ι t^d` avoids `t ∣ ·` forever and forms an
  exact pure cycle of minimal period `3 ^ (Nat.log 3 d + 1)`. -/
theorem f4_and_f9_polyCollatz_exact_period_every_degree :
    (∀ d ≥ 1,
      let P : Polynomial F4 := 1 + C F4.omega * X ^ d
      let T := 2 ^ (Nat.log 2 d + 1)
      (∀ n, ((polyCollatzStep^[n]) P).coeff 0 ≠ 0) ∧
      (polyCollatzStep^[T]) P = P ∧
      (∀ n, 0 < n → n < T → (polyCollatzStep^[n]) P ≠ P)) ∧
    (∀ d ≥ 1,
      let Q : Polynomial F9 := 1 + C F9.i * X ^ d
      let T := 3 ^ (Nat.log 3 d + 1)
      (∀ n, ((polyCollatzStep^[n]) Q).coeff 0 ≠ 0) ∧
      (polyCollatzStep^[T]) Q = Q ∧
      (∀ n, 0 < n → n < T → (polyCollatzStep^[n]) Q ≠ Q)) := by
  constructor
  · intro d hd
    refine polyCollatz_exact_period_of_nonprime_coeff (R := F4) Nat.prime_two ?_ ?_ hd
    · intro c h0
      have ha : (1 : ZMod 2) = 0 := by simpa using congrArg F4.a h0
      exact absurd ha (by decide)
    · intro c hc h0
      have hb : (c : ZMod 2) = 0 := by simpa using congrArg F4.b h0
      exact hc ((ZMod.natCast_eq_zero_iff c 2).mp hb)
  · intro d hd
    refine polyCollatz_exact_period_of_nonprime_coeff (R := F9) Nat.prime_three ?_ ?_ hd
    · intro c h0
      have ha : (1 : ZMod 3) = 0 := by simpa using congrArg F9.a h0
      exact absurd ha (by decide)
    · intro c hc h0
      have hb : (c : ZMod 3) = 0 := by simpa using congrArg F9.b h0
      exact hc ((ZMod.natCast_eq_zero_iff c 3).mp hb)

/-! ### Prime Field `𝔽_3[t]` Lucas Breakdown (`P_k(t) = 1 + t^{2 · 3^k}`, Exact Period `3^{k + 1}`) -/

/-- **2-Line Lucas Lemma Mod 3**: for EVERY `m : ℕ`, `Nat.choose m 2 % 3 ≠ 2` (it lies in `{0, 1}`),
and hence for ALL `n, k : ℕ`, `(Nat.choose n (2 * 3^k) : ZMod 3) ≠ 2`! -/
theorem choose_two_mul_three_pow_mod_three_ne_two (n k : ℕ) :
    (Nat.choose n (2 * 3 ^ k) : ZMod 3) ≠ 2 := by
  have hmod2 : ∀ m : ℕ, Nat.choose m 2 % 3 ≠ 2 := by
    intro m
    have h2 := Nat.choose_two_right m
    -- 2 * C(m, 2) = m * (m - 1)
    have hmul : 2 * Nat.choose m 2 = m * (m - 1) := by
      have heven : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      rw [h2]; exact Nat.mul_div_cancel' heven
    have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases h3 with hm0 | hm1 | hm2
    · have : m * (m - 1) % 3 = 0 := by
        rw [Nat.mul_mod, hm0, zero_mul, Nat.zero_mod]
      omega
    · have : m * (m - 1) % 3 = 0 := by
        have hpred : (m - 1) % 3 = 0 := by omega
        rw [Nat.mul_mod, hpred, mul_zero, Nat.zero_mod]
      omega
    · have hpred : (m - 1) % 3 = 1 := by omega
      have : m * (m - 1) % 3 = 2 := by
        rw [Nat.mul_mod, hm2, hpred]
      omega
  have hluc := choose_mul_prime_pow_modEq Nat.prime_three 2 k n
  intro heq
  have hmod : Nat.choose n (2 * 3 ^ k) % 3 = 2 := by
    have h1 : (Nat.choose n (2 * 3 ^ k) : ZMod 3).val = (2 : ZMod 3).val := congrArg ZMod.val heq
    have h2v : (2 : ZMod 3).val = 2 := rfl
    rw [h2v] at h1
    simpa [ZMod.val_natCast] using h1
  change _ % 3 = _ % 3 at hluc
  exact hmod2 (n / 3 ^ k) (by omega)

/-- **Theorem 4.3 (`f3_prime_field_lucas_infinite_cycles`) — Even Prime `𝔽_3[t]` Breaks HMYZ!**:
For EVERY `k : ℕ`, let `P_k(t) := 1 + t^{2 · 3^k} ∈ Polynomial (ZMod 3)`. Then:
1. By Lucas's theorem mod 3, `((polyCollatzStep^[n]) P_k).coeff 0 = 1 + C(n, 2 · 3^k) ∈ {1, 2}`
   NEVER vanishes for ANY `n : ℕ`;
2. `P_k` forms an **exact pure cycle of minimal period `3 ^ (k + 1)`** in degree `2 · 3^k`
   (`(d, period) = (2, 3), (6, 9), (18, 27), …`), isolating `𝔽_2[t]` as the unique prime field
   where HMYZ global termination holds (because `|𝔽_2^×| = 1`)! -/
theorem f3_prime_field_lucas_infinite_cycles (k : ℕ) :
    let P : Polynomial (ZMod 3) := 1 + X ^ (2 * 3 ^ k)
    let T : ℕ := 3 ^ (k + 1)
    (∀ n : ℕ, ((polyCollatzStep^[n]) P).coeff 0 ≠ 0) ∧
    (polyCollatzStep^[T]) P = P ∧
    (∀ n : ℕ, 0 < n → n < T → (polyCollatzStep^[n]) P ≠ P) := by
  intro P T
  have hd : 1 ≤ 2 * 3 ^ k := by have := Nat.one_le_pow k 3 (by decide); omega
  have hPeq : P = 1 + C (1 : ZMod 3) * X ^ (2 * 3 ^ k) := by simp [P]
  have ⟨hP0, hPd, hPother⟩ := coeff_one_add_C_mul_X_pow (1 : ZMod 3) hd
  have hnever : ∀ n : ℕ, ((shiftAdd^[n]) P).coeff 0 ≠ 0 := by
    intro n
    rw [hPeq, (shiftAdd_iter_binomial_poly (1 : ZMod 3) hd n).1, mul_one]
    have hne2 := choose_two_mul_three_pow_mod_three_ne_two n k
    intro h0
    generalize hc : (Nat.choose n (2 * 3 ^ k) : ZMod 3) = c at h0 hne2
    fin_cases c
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact hne2 rfl
  have hiter := polyCollatzStep_iter_eq_shiftAdd hnever
  have hd_lt_T : 2 * 3 ^ k < T := by dsimp only [T]; rw [pow_succ']; omega
  have hchar_dvd : ∀ m : ℕ, 3 ∣ m → (m : ZMod 3) = 0 := fun m hm =>
    (ZMod.natCast_eq_zero_iff m 3).mpr hm
  refine ⟨fun n => by rw [hiter n]; exact hnever n, ?_, ?_⟩
  · -- Period 3^(k+1) closes cleanly
    rw [hiter T, hPeq]
    ext j
    by_cases hj0 : j = 0
    · rw [hj0, (shiftAdd_iter_binomial_poly (1 : ZMod 3) hd T).1, hP0, mul_one,
          hchar_dvd _ (prime_dvd_choose_prime_pow Nat.prime_three (k + 1) (2 * 3 ^ k) (by omega) hd_lt_T),
          add_zero]
    · by_cases hjd : j = 2 * 3 ^ k
      · rw [hjd, (shiftAdd_iter_binomial_poly (1 : ZMod 3) hd T).2.1 _ hd (le_refl _), hPd, Nat.sub_self]
        simp
      · by_cases hjlt : j < 2 * 3 ^ k
        · rw [(shiftAdd_iter_binomial_poly (1 : ZMod 3) hd T).2.1 j (by omega) (le_of_lt hjlt),
              hPother j hj0 hjd, mul_one,
              hchar_dvd _ (prime_dvd_choose_prime_pow Nat.prime_three (k + 1) (2 * 3 ^ k - j) (by omega) (by omega))]
        · rw [(shiftAdd_iter_binomial_poly (1 : ZMod 3) hd T).2.2 j (by omega), hPother j hj0 hjd]
  · -- Exact minimality of period 3^(k+1)
    intro n hn1 hnT heq
    rw [hiter n, hPeq] at heq
    obtain ⟨e, q, hnq, hq⟩ := exists_prime_pow_factor Nat.prime_three n (by omega)
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; simp at hnq; omega)
    have h3e_le_n : 3 ^ e ≤ n := by rw [hnq]; exact Nat.le_mul_of_pos_left _ hq_pos
    have h3e_lt_T : 3 ^ e < 3 ^ (k + 1) := lt_of_le_of_lt h3e_le_n hnT
    have he_le : e ≤ k := by
      by_contra hgt
      have hge : k + 1 ≤ e := by omega
      have := Nat.pow_le_pow_right (by decide : 0 < 3) hge
      omega
    have h3e_lt_d : 3 ^ e < 2 * 3 ^ k := by
      have hle : 3 ^ e ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) he_le
      have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
      omega
    have hluc : Nat.choose n (3 ^ e) ≡ q [MOD 3] := by
      have h1 := choose_mul_prime_pow_modEq Nat.prime_three 1 e n
      rw [one_mul] at h1
      have hdiv : n / 3 ^ e = q := by rw [hnq, Nat.mul_div_left _ (Nat.pow_pos (by decide))]
      rw [hdiv, Nat.choose_one_right] at h1
      exact h1
    have hndvd : ¬ 3 ∣ Nat.choose n (3 ^ e) := by
      intro hdvd
      change _ % 3 = _ % 3 at hluc
      exact hq (Nat.dvd_of_mod_eq_zero (by rw [← hluc, Nat.mod_eq_zero_of_dvd hdvd]))
    have hcoeff_nz : (Nat.choose n (3 ^ e) : ZMod 3) ≠ 0 :=
      fun h0 => hndvd ((ZMod.natCast_eq_zero_iff _ 3).mp h0)
    set j := 2 * 3 ^ k - 3 ^ e
    have hj1 : 1 ≤ j := by omega
    have hjd : j < 2 * 3 ^ k := by have := Nat.pow_pos (n := e) (by decide : 0 < 3); omega
    have hdj : 2 * 3 ^ k - j = 3 ^ e := by omega
    have hcj := congrArg (fun f : Polynomial (ZMod 3) => f.coeff j) heq
    rw [(shiftAdd_iter_binomial_poly (1 : ZMod 3) hd n).2.1 j hj1 (le_of_lt hjd), hdj, mul_one,
        hPother j (by omega) (by omega)] at hcj
    exact hcoeff_nz hcj

/-- **Sharp `𝔽_2[t]` Uniqueness Contrast**:
on `𝔽_2[t]`, every nonzero polynomial terminates at `1` in `≤ d(d + 3)/2` steps (bridged directly
to committed `FunctionFieldAndCyclotomicCollatz.f2Collatz_global_termination`), whereas BOTH
every non-prime field `𝔽_{p^r}[t]` (`r ≥ 2`, every degree `d ≥ 1`) AND prime `𝔽_3[t]`
(infinitely many degrees `d = 2 · 3^k`) possess exact pure cycles avoiding `t ∣ ·` forever! -/
theorem f2_uniqueness_vs_f3_and_nonprime_breakdown :
    (∀ f : Polynomial (ZMod 2), f ≠ 0 →
      ∃ k ≤ f.natDegree * (f.natDegree + 3) / 2, (polyCollatzStep^[k]) f = 1) ∧
    (∀ d ≥ 1,
      let P : Polynomial F4 := 1 + C F4.omega * X ^ d
      (polyCollatzStep^[2 ^ (Nat.log 2 d + 1)]) P = P ∧
      ∀ n, 0 < n → n < 2 ^ (Nat.log 2 d + 1) → (polyCollatzStep^[n]) P ≠ P) ∧
    (∀ k : ℕ,
      let P : Polynomial (ZMod 3) := 1 + X ^ (2 * 3 ^ k)
      (polyCollatzStep^[3 ^ (k + 1)]) P = P ∧
      ∀ n, 0 < n → n < 3 ^ (k + 1) → (polyCollatzStep^[n]) P ≠ P) := by
  have hfn : (polyCollatzStep : Polynomial (ZMod 2) → Polynomial (ZMod 2)) =
      FunctionFieldAndCyclotomicCollatz.f2CollatzStep :=
    funext polyCollatzStep_eq_f2CollatzStep
  refine ⟨fun f hf => by rw [hfn]; exact (FunctionFieldAndCyclotomicCollatz.f2Collatz_global_termination hf).1,
    fun d hd => ⟨(f4_and_f9_polyCollatz_exact_period_every_degree.1 d hd).2.1,
                 (f4_and_f9_polyCollatz_exact_period_every_degree.1 d hd).2.2⟩,
    fun k => ⟨(f3_prime_field_lucas_infinite_cycles k).2.1,
              (f3_prime_field_lucas_infinite_cycles k).2.2⟩⟩

end FiniteFieldPolynomialCollatz

/-!
## §5. Master Capstone
-/

section MasterCapstone

/-- **Master Capstone (`fifth_euclidean_split_complex_and_prime_field_collatz_master`)**:
Unconditional pure-algebraic capstone unifying all four pillars with **ZERO floats, ZERO
real square roots or logarithms, and default Lean heartbeats**:
1. **5th & Final Norm-Euclidean Ring `ℤ[(1 + √-11)/2]`**: Model A units `u = ±1` unique `(0, 0)` +
   certified `2, 5, 10`-cycles; Model B ALL FOUR norm-`3` non-unit champions `u ∈ {ω, -ω, 1 - ω, ω - 1}`
   globally terminating at the UNIQUE fixed point `(0, 0)` in `≤ 16 · Nat.log 2 (N(z) + 1) + 45`
   steps via the `75`-pt disk `{N ≤ 41}` + Model B unit classifications;
2. **Non-Euclidean `ℤ[√-5]` (`h = 2`)**: non-principality `∀ z, N(z) ≠ 2`, units `u = ±1` global
   contraction via `{N ≤ 6}`, **unconditional arbitrary-`k` strict norm-growth no-go outside EVERY
   finite box for `u = √-5`**, concrete `20`-step witness `(1514610, 233017)` (`> 86.73×`), and
   exact **`257`-cycle** at `(-8825, -1117)` under the ideal-class toggle;
3. **Split-Complex `ℤ[j]/(j² - 1)` (`u = 2 + j`)**: unconditional transverse contraction into
   `|a - b| ≤ 1` in `≤ Nat.clog 2 |a - b|` steps, exact zero-divisor diagonal isomorphism with
   classical `3x + 1` (`CollatzConjecture ↔ ∀ n > 0, ∃ k, splitIter k ⟨n, n⟩ = ⟨1, 1⟩`), and all
   `7` certified cycles + exhaustive `[-15, 15]²` (`961` points) convergence;
4. **Universal Finite-Field Polynomial Collatz Breakdown**: exact `𝔽_2[t]` global termination vs
   exact pure cycles of minimal period `p ^ (Nat.log p d + 1)` in EVERY degree `d ≥ 1` on `𝔽_4[t]`,
   `𝔽_9[t]`, and ALL non-prime fields `K` of char `p` (`ω ∉ 𝔽_p`), AND exact pure cycles of minimal
   period `3 ^ (k + 1)` in EVERY degree `2 · 3^k` on **prime `𝔽_3[t]`** via Lucas's theorem! -/
theorem fifth_euclidean_split_complex_and_prime_field_collatz_master :
    -- 1. 5th norm-Euclidean ring Z[(1+sqrt(-11))/2]
    ((∀ u, (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) →
        (∀ z : Z11Int, ∃ k ≤ 16 * Nat.log 2 (z11Norm z + 1) + 2, z11IterA u k z = z11Zero) ∧
        (∀ z : Z11Int, ∀ p ≥ 1, z11IterA u p z = z → z = z11Zero)) ∧
      (z11Disk41.length = 75 ∧
        ∀ u, (u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, -1⟩ ∨ u = ⟨-1, 1⟩) →
          (∀ z : Z11Int, ∃ k ≤ 16 * Nat.log 2 (z11Norm z + 1) + 45, z11IterB u k z = z11Zero) ∧
          (∀ z : Z11Int, ∀ p ≥ 1, z11IterB u p z = z → z = z11Zero)) ∧
      (∀ z : Z11Int, ∃ k, z11IterB ⟨-1, 0⟩ k z = z11Zero) ∧
      (z11IterA ⟨-2, 0⟩ 10 ⟨-3, 1⟩ = ⟨-3, 1⟩ ∧
        ∀ k, 0 < k → k < 10 → z11IterA ⟨-2, 0⟩ k ⟨-3, 1⟩ ≠ ⟨-3, 1⟩)) ∧
    -- 2. Non-Euclidean Z[sqrt(-5)] (h = 2) obstruction + 257-cycle
    ((∀ z : Z5Int, z5Norm z ≠ 2) ∧
      (∀ z : Z5Int, ∃ k, z5Iter ⟨-1, 0⟩ k z = z5Zero) ∧
      (∀ k ≥ 1, ∀ B : ℕ, ∃ z₀ : Z5Int, B ≤ z5Norm z₀ ∧
        ∀ j < k, z5Norm (z5Iter z5Theta j z₀) < z5Norm (z5Iter z5Theta (j + 1) z₀)) ∧
      (∀ j < 20, z5Norm (z5Iter z5Theta j ⟨1514610, 233017⟩) <
        z5Norm (z5Iter z5Theta (j + 1) ⟨1514610, 233017⟩)) ∧
      (z5ToggleIter 257 ⟨-8825, -1117⟩ = ⟨-8825, -1117⟩ ∧
        ∀ k, 0 < k → k < 257 → z5ToggleIter k ⟨-8825, -1117⟩ ≠ ⟨-8825, -1117⟩)) ∧
    -- 3. Split-complex Z[j]/(j^2 - 1) transverse contraction & exact 3x + 1 diagonal isomorphism
    ((∀ z : SplitComplex, ∀ t ≥ Nat.clog 2 (splitGap z), splitGap (splitIter t z) ≤ 1) ∧
      (CollatzConjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, splitIter k ⟨(n : ℤ), (n : ℤ)⟩ = ⟨1, 1⟩) ∧
      (splitIter 11 ⟨-136, -136⟩ = ⟨-136, -136⟩ ∧
        ∀ k, 0 < k → k < 11 → splitIter k ⟨-136, -136⟩ ≠ ⟨-136, -136⟩)) ∧
    -- 4. Universal finite-field polynomial Collatz breakdown (F_2 vs F_4, F_9, & prime F_3)
    ((∀ f : Polynomial (ZMod 2), f ≠ 0 →
        ∃ k ≤ f.natDegree * (f.natDegree + 3) / 2, (polyCollatzStep^[k]) f = 1) ∧
      (∀ d ≥ 1,
        let P : Polynomial F4 := 1 + C F4.omega * X ^ d
        (polyCollatzStep^[2 ^ (Nat.log 2 d + 1)]) P = P ∧
        ∀ n, 0 < n → n < 2 ^ (Nat.log 2 d + 1) → (polyCollatzStep^[n]) P ≠ P) ∧
      (∀ d ≥ 1,
        let Q : Polynomial F9 := 1 + C F9.i * X ^ d
        (polyCollatzStep^[3 ^ (Nat.log 3 d + 1)]) Q = Q ∧
        ∀ n, 0 < n → n < 3 ^ (Nat.log 3 d + 1) → (polyCollatzStep^[n]) Q ≠ Q) ∧
      (∀ k : ℕ,
        let P : Polynomial (ZMod 3) := 1 + X ^ (2 * 3 ^ k)
        (polyCollatzStep^[3 ^ (k + 1)]) P = P ∧
        ∀ n, 0 < n → n < 3 ^ (k + 1) → (polyCollatzStep^[n]) P ≠ P)) :=
  ⟨⟨z11_modelA_unit_global_unique_fixed,
    ⟨z11Disk41_length, z11_modelB_four_norm3_champions_global_unique_fixed⟩,
    z11_modelB_units_global_classification.1,
    z11_modelA_nonunit_cycles.2.2.2.1⟩,
   ⟨z5Norm_ne_two,
    z5_units_global_classification.1,
    fun k hk B => z5_theta_no_fixed_horizon_norm_lyapunov k hk B,
    z5_concrete_20step_growth_and_257_cycle.1,
    z5_concrete_20step_growth_and_257_cycle.2.2.2⟩,
   ⟨splitGap_iter_collapse_band,
    splitStep_diag_isomorphism.2.2.2,
    split_complex_seven_cycles_and_box15.2.2.2.1⟩,
   ⟨f2_uniqueness_vs_f3_and_nonprime_breakdown.1,
    f2_uniqueness_vs_f3_and_nonprime_breakdown.2.1,
    fun d hd => ⟨(f4_and_f9_polyCollatz_exact_period_every_degree.2 d hd).2.1,
                 (f4_and_f9_polyCollatz_exact_period_every_degree.2 d hd).2.2⟩,
    f2_uniqueness_vs_f3_and_nonprime_breakdown.2.2⟩⟩

end MasterCapstone

end FifthEuclideanSplitComplexAndPrimeFieldCollatz

end
