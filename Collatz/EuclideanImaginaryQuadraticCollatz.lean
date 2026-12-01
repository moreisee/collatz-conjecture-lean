module

public import Collatz.QuadraticIntegerCollatz
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Complete Class-Number-1 Euclidean Imaginary Quadratic Collatz Atlas
(`ℤ[ω]` Models A & B, `ℤ[√-2]`, and `ℤ[(1 + √-7)/2]`)

This standalone module complements `Collatz/QuadraticIntegerCollatz.lean` (which covers `ℤ[i]`
and single-multiplier regimes on `ℤ[ω]` and `ℤ[√-2]`) by formalizing the complete parametric
Collatz atlas across all three non-Gaussian Euclidean imaginary quadratic rings with a small
prime divisor `π` (`N(π) ∈ {2, 3, 4}`), with **ZERO floats**, **ZERO `Real.log` / `Real.sqrt`**,
and **100% pure-`ℤ` quadratic Cauchy–Schwarz + pure-kernel `rfl` certification**:

1. **§0. Shared `O(L)` Depth-Safe Chunked Primitive-Cycle & Orbit-Disjointness Verifiers**:
   - `IsPrimitiveCycle f x₀ L`: `1 ≤ L`, `f^[L] x₀ = x₀`, `∀ 1 ≤ k < L, f^[k] x₀ ≠ x₀`, AND
     pairwise distinctness `∀ i j : Fin L, f^[i] x₀ = f^[j] x₀ → i = j`.
   - `AreDisjointOrbits f x₁ x₂`: `∀ i j : ℕ, f^[i] x₁ ≠ f^[j] x₂`.
   - Depth-safe chunked `checkExactPeriodChunked` and `checkAvoidChunked` (recursion depth
     `≤ 70` even for `L = 226`, `O(L)` single forward pass!).
   - Abstract `reaches_ball_of_strict_descent`: universal pure-`ℕ` 1-step Lyapunov descent lemma
     reducing global termination on ALL of a ring `R` to a finite norm ball `{z : N(z) ≤ B}`.

2. **§1. Hexagonal Eisenstein Integers `ℤ[ω]` (`ω² + ω + 1 = 0`, `N(a + bω) = a² - ab + b²`)**:
   - **Model A (`π = 1 - ω`, `N(π) = 3`, `𝔽_3` residues, minimal shift `r ∈ {0, ±1}`)**:
     * Exact divisibility `π ∣ z ↔ (z.a + z.b) % 3 = 0` and `π * T_A(u, z) = z` (or `u*z + r`).
     * Universal unit 1-step strict norm contraction `N(T_A(u, z)) < N(z)` for ALL `N(z) ≥ 2` and
       ALL `6` units `N(u) = 1`.
     * Complete global attractor classification across ALL of `ℤ[ω]` via the exact `7`-point disk
       `{N(z) ≤ 1}` for all `6` units (`u = 1 → {0, 1+ω, -1-ω}`, `u = -1 → {0}` + `2`-cycle,
       `u = ω → {0}` + `2`-cycle `{1, -1}`, `u = -ω → {0, 1, -1}`, `u = ±(1+ω) → {0}` + `4`-cycle).
     * Certified long cycles: **TWO disjoint primitive `36`-cycles** at `(-9, -7)` and `(-5, 4)`
       for BOTH `u = 2` and `u = -2`, plus certified primitive `18`-cycle at `(-2, -2)` for `u = 2 - ω`.
   - **Model B (`π = 2`, `N(π) = 4`, `𝔽_4` residues, minimal shift `r ∈ {0, 1, ω, ω² = -1-ω}`)**:
     * Universal unit 1-step strict contraction for ALL `N(z) ≥ 2` and complete global classification
       on the `7`-point disk `{N(z) ≤ 1}`: `u ∈ {-1, -ω, 1+ω}` have **`{0}` as UNIQUE GLOBAL FIXED
       POINT in ALL of `ℤ[ω]`**; `u = 1 → {0, 1, ω, ω²}`; `u ∈ {ω, -1-ω} → {0}` + hexagonal `3`-cycle
       `{1, ω, ω²}`.
     * **NON-UNIT Global Contraction Champion (`u = 1 - ω` AND `u = 2 + ω`, `N(u) = 3 < 4`)**:
       exact 1-step strict norm contraction for ALL `N(z) ≥ 14`, exponential decay `16 N(T z) ≤ 15 N(z)`
       for ALL `N(z) ≥ 24`, exact `55`-point disk `{N(z) ≤ 13}` certification proving EVERY `z ∈ ℤ[ω]`
       reaches the exact `4` global fixed points `{0, -1, -ω, 1+ω}` in `O(log(N(z) + 1))` steps
       (ZERO divergent orbits, complete cycle classification!).
     * Supercritical `u = 2 - ω` (`N(u) = 7`): certified primitive **`105`-cycle** at `(-7, -5)`!

3. **§2. `ℤ[√-2]` (`π = √-2`, `π² = -2`, `N(a + bπ) = a² + 2b²`, `N(π) = 2`)**:
   - Exact well-definedness characterization (`π ∣ u*z + 1` for odd `z` iff `π ∤ u ⇔ u.a % 2 ≠ 0`)
     and explicit **`[CC3]` Pitfall Obstruction (`u = 2 + π` is ILL-DEFINED because `2 + π = π(1 - π)`)**.
   - **Unit Multiplier `N(u) = 1` Global `N ≤ 5` Classification Theorem**: pure-`ℤ` Cauchy–Schwarz
     1-step strict contraction for ALL `N(z) ≥ 6` + exact `11`-point ball `{N(z) ≤ 5}` proving:
     `u = 1` has **`{0}` as UNIQUE GLOBAL FIXED POINT in ALL of `ℤ[√-2]`**; `u = -1` globally
     terminates at `{0}` or the unique `2`-cycle `{-1, -π}`.
   - **Chiral Conjugate Asymmetry (`N(u) = 3`)**: conjugation `z ↦ \bar{z}` flips `π ↦ -π` and
     breaks equivariance (`conj(T_{1+π}(1)) ≠ T_{1-π}(conj(1))`); `u = 1 + π` has fixed points
     `{0}, {-1}`, certified primitive `5`-cycle at `(1, 0)`, AND **certified primitive `13`-cycle**
     at `(7, -4)` (disjoint from the `5`-cycle), whereas `u = 1 - π` has **certified primitive
     `3`-cycle** `(1, 0) → (-1, -1) → (0, 1) → (1, 0)`.
   - Supercritical `u = 3` (`N = 9`): certified `4`-cycle at `(1, 0)` + **TWO disjoint primitive
     `16`-cycles** at `(3, -2)` and `(9, -2)`.

4. **§3. `ℤ[(1 + √-7)/2]` (`π² = π - 2`, `N(a + bπ) = a² + ab + 2b²`, `N(π) = 2`)**:
   - Full lightweight ring `Z7Int` with exact norm multiplicativity, splitting `2 = π · (1 - π)`,
     well-definedness characterization (`π ∤ u ⇔ u.a % 2 ≠ 0`), and explicit **`[CC3]` Pitfall
     Obstruction (`u = 2 + π = π(2 - π)` is ILL-DEFINED)**.
   - **Unit Multiplier `N(u) = 1` Global `N ≤ 5` Classification Theorem**: pure-`ℤ` 1-step strict
     contraction for ALL `N(z) ≥ 6` + exact `13`-point ball `{N(z) ≤ 5}` proving BOTH `u = 1` AND
     `u = -1` have **`{0}` as UNIQUE GLOBAL FIXED POINT in ALL of `ℤ[(1 + √-7)/2]`**!
   - Subcritical conjugate-prime multipliers `N(u) = 2`: `u = 1 - π` (`3`-cycle at `(-1, 0)`) and
     `u = -1 + π` (`2`-cycle at `(-1, 0)` and `3`-cycle at `(1, -2)`).
   - **EXACT `N(u) = 4` ZERO-DRIFT CRITICALITY (Algebraically Impossible Over `ℤ`!)**:
     proves `∀ u : ℤ, u % 2 ≠ 0 → u ^ 2 ≠ 4`, whereas in `ℤ[(1 + √-7)/2]` BOTH `u = 1 + π` and
     `u = -1 - π` satisfy `π ∤ u` and `N(u) = 4 = N(π)²`, realizing **TWO disjoint certified
     primitive `126`-cycles** at `(11, -26)` and `(7, 24)` for `u = 1 + π`, and mutually disjoint
     certified primitive **`3`-cycle** at `(-1, 0)`, **`52`-cycle** at `(5, 0)`, and **`226`-cycle**
     at `(1, 12)` for `u = -1 - π`!
   - Supercritical `u = 3` (`N = 9`): certified primitive `5`-cycle at `(-1, 0)`.

5. **§4. Master Atlas Capstone (`euclidean_imaginary_quadratic_collatz_atlas_master`)**.
-/

@[expose] public section

namespace EuclideanImaginaryQuadraticCollatz

/-!
## §0. Shared `O(L)` Depth-Safe Cycle Verifiers & Universal 1-Step Lyapunov Descent
-/

section SharedDynamics

/-- `x₀` generates a primitive cycle of exact minimal period `L` under `f`:
`1 ≤ L`, `f^[L] x₀ = x₀`, `f^[k] x₀ ≠ x₀` for all `1 ≤ k < L`, and all `L` orbit points
`f^[i] x₀` (`i : Fin L`) are pairwise distinct. -/
def IsPrimitiveCycle {α : Type*} (f : α → α) (x₀ : α) (L : ℕ) : Prop :=
  1 ≤ L ∧
  f^[L] x₀ = x₀ ∧
  (∀ k : ℕ, 1 ≤ k → k < L → f^[k] x₀ ≠ x₀) ∧
  (∀ i j : Fin L, f^[i.1] x₀ = f^[j.1] x₀ → i = j)

/-- Two periodic orbits `f^[i] x₁` and `f^[j] x₂` are completely disjoint. -/
def AreDisjointOrbits {α : Type*} (f : α → α) (x₁ x₂ : α) : Prop :=
  ∀ i j : ℕ, f^[i] x₁ ≠ f^[j] x₂

/-- Periodicity implies `f^[n] x₀ = f^[n % L] x₀` for all `n`. -/
theorem iterate_mod_eq {α : Type*} (f : α → α) {x₀ : α} {L : ℕ}
    (_hL : 1 ≤ L) (hper : f^[L] x₀ = x₀) :
    ∀ n : ℕ, f^[n] x₀ = f^[n % L] x₀ := by
  intro n
  have hmul : ∀ q : ℕ, f^[q * L] x₀ = x₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * L = L + q * L by ring, Function.iterate_add_apply, ih, hper]
  have hdiv : n = n % L + (n / L) * L := by
    have := Nat.div_add_mod n L
    linarith [Nat.mul_comm L (n / L)]
  conv_lhs => rw [hdiv]
  rw [Function.iterate_add_apply, hmul]

/-- Exact minimal period (`f^[L] x₀ = x₀` and `∀ 1 ≤ k < L, f^[k] x₀ ≠ x₀`) automatically implies
all `L` points `f^[i] x₀` (`i : Fin L`) are pairwise distinct! -/
theorem isPrimitiveCycle_of_min_period {α : Type*} (f : α → α) {x₀ : α} {L : ℕ}
    (hL : 1 ≤ L) (hper : f^[L] x₀ = x₀)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < L → f^[k] x₀ ≠ x₀) :
    IsPrimitiveCycle f x₀ L := by
  refine ⟨hL, hper, hmin, ?_⟩
  intro i j hij
  by_contra hne
  have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · have hstep : f^[L - j.1 + i.1] x₀ = x₀ := by
      rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
          show L - j.1 + j.1 = L by omega, hper]
    exact hmin (L - j.1 + i.1) (by omega) (by omega) hstep
  · have hstep : f^[L - i.1 + j.1] x₀ = x₀ := by
      rw [Function.iterate_add_apply, ← hij, ← Function.iterate_add_apply,
          show L - i.1 + i.1 = L by omega, hper]
    exact hmin (L - i.1 + j.1) (by omega) (by omega) hstep

/-- Two periodic orbits `x₁` (period `L₁`) and `x₂` (period `L₂`) are completely disjoint
whenever `x₂` does not appear among `f^[k] x₁` (`k < L₁`). -/
theorem areDisjointOrbits_of_not_mem {α : Type*} (f : α → α) {x₁ x₂ : α} {L₁ L₂ : ℕ}
    (hL₁ : 1 ≤ L₁) (hper₁ : f^[L₁] x₁ = x₁)
    (hL₂ : 1 ≤ L₂) (hper₂ : f^[L₂] x₂ = x₂)
    (hnot : ∀ k : ℕ, k < L₁ → f^[k] x₁ ≠ x₂) :
    AreDisjointOrbits f x₁ x₂ := by
  intro i j hij
  have hj_mod : f^[j] x₂ = f^[j % L₂] x₂ := iterate_mod_eq f hL₂ hper₂ j
  have hlt₂ : j % L₂ < L₂ := Nat.mod_lt j (by omega)
  have hback : f^[L₂ - j % L₂ + i] x₁ = x₂ := by
    rw [Function.iterate_add_apply, hij, hj_mod, ← Function.iterate_add_apply,
        show L₂ - j % L₂ + j % L₂ = L₂ by omega, hper₂]
  have hmod₁ : f^[(L₂ - j % L₂ + i) % L₁] x₁ = x₂ := by
    rw [← iterate_mod_eq f hL₁ hper₁ (L₂ - j % L₂ + i), hback]
  exact hnot ((L₂ - j % L₂ + i) % L₁) (Nat.mod_lt _ (by omega)) hmod₁

/-- One depth-safe block of `steps` iterations checking `cur ≠ target` at each step, returning
`some (f^[steps] cur)` on success. -/
def checkAvoidBlock {α : Type} [DecidableEq α] (f : α → α) (target : α) : ℕ → α → Option α
  | 0, cur => some cur
  | steps + 1, cur =>
    if cur = target then none
    else checkAvoidBlock f target steps (f cur)

theorem checkAvoidBlock_sound {α : Type} [DecidableEq α] (f : α → α) (target : α) :
    ∀ steps cur nxt,
      checkAvoidBlock f target steps cur = some nxt →
      nxt = f^[steps] cur ∧ ∀ k < steps, f^[k] cur ≠ target := by
  intro steps
  induction steps with
  | zero =>
    intro cur nxt h
    simp only [checkAvoidBlock, Option.some.injEq] at h
    exact ⟨h.symm, fun k hk => by omega⟩
  | succ steps ih =>
    intro cur nxt h
    unfold checkAvoidBlock at h
    by_cases heq : cur = target
    · simp only [heq, ↓reduceIte, reduceCtorEq] at h
    · simp only [heq, ↓reduceIte] at h
      obtain ⟨hnxt, havoid⟩ := ih (f cur) nxt h
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply]; exact hnxt
      · intro k hk
        cases k with
        | zero => exact heq
        | succ k' =>
          rw [Function.iterate_succ_apply]
          exact havoid k' (by omega)

/-- Depth-safe chunked `O(L)` exact-period verifier: checks `nBlocks` blocks of `blockSize` plus
`rem` trailing steps starting at `cur = f x₀`, verifying `f^[k] x₀ ≠ x₀` for `1 ≤ k < L` and
`f^[L] x₀ = x₀` where `L = nBlocks * blockSize + rem + 1`. -/
def checkExactPeriodChunked {α : Type} [DecidableEq α] (f : α → α) (x₀ : α)
    (blockSize : ℕ) : ℕ → ℕ → α → Bool
  | 0, rem, cur =>
    match checkAvoidBlock f x₀ rem cur with
    | some fin => decide (fin = x₀)
    | none => false
  | nBlocks + 1, rem, cur =>
    match checkAvoidBlock f x₀ blockSize cur with
    | some nxt => checkExactPeriodChunked f x₀ blockSize nBlocks rem nxt
    | none => false

private theorem checkExactPeriodChunked_aux {α : Type} [DecidableEq α] (f : α → α) (x₀ : α)
    (blockSize : ℕ) :
    ∀ nBlocks rem cur,
      checkExactPeriodChunked f x₀ blockSize nBlocks rem cur = true →
      f^[nBlocks * blockSize + rem] cur = x₀ ∧
      ∀ k < nBlocks * blockSize + rem, f^[k] cur ≠ x₀ := by
  intro nBlocks
  induction nBlocks with
  | zero =>
    intro rem cur h
    unfold checkExactPeriodChunked at h
    cases hb : checkAvoidBlock f x₀ rem cur with
    | none => rw [hb] at h; exact Bool.noConfusion h
    | some fin =>
      rw [hb] at h
      obtain ⟨hfin, havoid⟩ := checkAvoidBlock_sound f x₀ rem cur fin hb
      simp only [decide_eq_true_eq] at h
      simp only [Nat.zero_mul, Nat.zero_add]
      exact ⟨hfin.symm.trans h, havoid⟩
  | succ nBlocks ih =>
    intro rem cur h
    unfold checkExactPeriodChunked at h
    cases hb : checkAvoidBlock f x₀ blockSize cur with
    | none => rw [hb] at h; exact Bool.noConfusion h
    | some nxt =>
      rw [hb] at h
      obtain ⟨hnxt, havoid1⟩ := checkAvoidBlock_sound f x₀ blockSize cur nxt hb
      obtain ⟨hfin2, havoid2⟩ := ih rem nxt h
      have hlen : (nBlocks + 1) * blockSize + rem = (nBlocks * blockSize + rem) + blockSize := by ring
      refine ⟨?_, ?_⟩
      · rw [hlen, Function.iterate_add_apply, ← hnxt]; exact hfin2
      · intro k hk
        by_cases hkb : k < blockSize
        · exact havoid1 k hkb
        · have hk' : k = (k - blockSize) + blockSize := by omega
          rw [hk', Function.iterate_add_apply, ← hnxt]
          exact havoid2 (k - blockSize) (by omega)

/-- Soundness of `checkExactPeriodChunked`: a single `rfl` check certifies `IsPrimitiveCycle f x₀ L`! -/
theorem isPrimitiveCycle_of_checkExactPeriodChunked {α : Type} [DecidableEq α]
    (f : α → α) (x₀ : α) (blockSize nBlocks rem : ℕ)
    (hcert : checkExactPeriodChunked f x₀ blockSize nBlocks rem (f x₀) = true) :
    IsPrimitiveCycle f x₀ (nBlocks * blockSize + rem + 1) := by
  obtain ⟨hper0, havoid0⟩ := checkExactPeriodChunked_aux f x₀ blockSize nBlocks rem (f x₀) hcert
  refine isPrimitiveCycle_of_min_period f (by omega) ?_ ?_
  · rw [Function.iterate_succ_apply]; exact hper0
  · intro k hk1 hkL
    cases k with
    | zero => omega
    | succ k' =>
      rw [Function.iterate_succ_apply]
      exact havoid0 k' (by omega)

/-- Depth-safe chunked orbit-avoidance checker: verifies `f^[k] cur ≠ target` for all
`k < nBlocks * blockSize + rem`. -/
def checkAvoidChunked {α : Type} [DecidableEq α] (f : α → α) (target : α)
    (blockSize : ℕ) : ℕ → ℕ → α → Bool
  | 0, rem, cur =>
    match checkAvoidBlock f target rem cur with
    | some _ => true
    | none => false
  | nBlocks + 1, rem, cur =>
    match checkAvoidBlock f target blockSize cur with
    | some nxt => checkAvoidChunked f target blockSize nBlocks rem nxt
    | none => false

theorem checkAvoidChunked_sound {α : Type} [DecidableEq α] (f : α → α) (target : α)
    (blockSize : ℕ) :
    ∀ nBlocks rem cur,
      checkAvoidChunked f target blockSize nBlocks rem cur = true →
      ∀ k < nBlocks * blockSize + rem, f^[k] cur ≠ target := by
  intro nBlocks
  induction nBlocks with
  | zero =>
    intro rem cur h
    unfold checkAvoidChunked at h
    cases hb : checkAvoidBlock f target rem cur with
    | none => rw [hb] at h; exact Bool.noConfusion h
    | some fin =>
      obtain ⟨_, havoid⟩ := checkAvoidBlock_sound f target rem cur fin hb
      simpa using havoid
  | succ nBlocks ih =>
    intro rem cur h
    unfold checkAvoidChunked at h
    cases hb : checkAvoidBlock f target blockSize cur with
    | none => rw [hb] at h; exact Bool.noConfusion h
    | some nxt =>
      rw [hb] at h
      obtain ⟨hnxt, havoid1⟩ := checkAvoidBlock_sound f target blockSize cur nxt hb
      have havoid2 := ih rem nxt h
      have hlen : (nBlocks + 1) * blockSize + rem = (nBlocks * blockSize + rem) + blockSize := by ring
      intro k hk
      by_cases hkb : k < blockSize
      · exact havoid1 k hkb
      · have hk' : k = (k - blockSize) + blockSize := by omega
        rw [hk', Function.iterate_add_apply, ← hnxt]
        exact havoid2 (k - blockSize) (by omega)

/-- Soundness of `checkAvoidChunked` for proving complete disjointness of two periodic orbits. -/
theorem areDisjointOrbits_of_checkAvoidChunked {α : Type} [DecidableEq α]
    (f : α → α) {x₁ x₂ : α} {L₁ L₂ : ℕ}
    (h1 : IsPrimitiveCycle f x₁ L₁) (h2 : IsPrimitiveCycle f x₂ L₂)
    (blockSize nBlocks rem : ℕ) (hlen : L₁ = nBlocks * blockSize + rem)
    (hcert : checkAvoidChunked f x₂ blockSize nBlocks rem x₁ = true) :
    AreDisjointOrbits f x₁ x₂ :=
  areDisjointOrbits_of_not_mem f h1.1 h1.2.1 h2.1 h2.2.1 fun k hk =>
    checkAvoidChunked_sound f x₂ blockSize nBlocks rem x₁ hcert k (by omega)

/-- **Universal 1-Step Strict Norm Descent to a Finite Ball**:
if `N (f z) < N z` whenever `B < N z`, then EVERY `z` reaches `{w : N w ≤ B}` in at most
`N z - B` steps! -/
theorem reaches_ball_of_strict_descent {α : Type*} (f : α → α) (N : α → ℕ) (B : ℕ)
    (hdesc : ∀ z : α, B < N z → N (f z) < N z) :
    ∀ z : α, ∃ k : ℕ, k ≤ N z - B ∧ N (f^[k] z) ≤ B := by
  suffices h : ∀ n : ℕ, ∀ z : α, N z = n → ∃ k : ℕ, k ≤ n - B ∧ N (f^[k] z) ≤ B by
    intro z; exact h (N z) z rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hnz
    by_cases hle : n ≤ B
    · exact ⟨0, Nat.zero_le _, by rw [Function.iterate_zero_apply, hnz]; exact hle⟩
    · have hlt := hdesc z (by omega)
      obtain ⟨k, hk, hB⟩ := ih (N (f z)) (by omega) (f z) rfl
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hB

end SharedDynamics

/-!
## §1. Hexagonal Eisenstein Integers `ℤ[ω]` (`ω² + ω + 1 = 0`): Models A (`π = 1 - ω`) & B (`π = 2`)
-/

section EisensteinAtlas

/-- Prime element `π_E = 1 - ω ∈ ℤ[ω]` of norm `3` (`π_E · (2 + ω) = 3`). -/
def eisenPi : EisenInt := ⟨1, -1⟩

/-- Conjugate-prime partner `2 + ω ∈ ℤ[ω]` of norm `3` satisfying `(1 - ω) · (2 + ω) = 3`. -/
def eisenPiDual : EisenInt := ⟨2, 1⟩

theorem eisenNorm_pi : eisenNorm eisenPi = 3 := rfl
theorem eisenNorm_piDual : eisenNorm eisenPiDual = 3 := rfl

theorem eisenPi_mul_dual : eisenMul eisenPi eisenPiDual = ⟨3, 0⟩ := rfl

/-- Exact Cauchy–Schwarz quadratic norm inequality on `ℤ[ω]` (pure `ℤ`, zero `Real.sqrt`!):
`(N(u + v) - N(u) - N(v))² ≤ 4 · N(u) · N(v)`. -/
theorem eisenNorm_add_sq_le (u v : EisenInt) :
    ((eisenNorm (eisenAdd u v) : ℤ) - (eisenNorm u : ℤ) - (eisenNorm v : ℤ)) ^ 2 ≤
      4 * (eisenNorm u : ℤ) * (eisenNorm v : ℤ) := by
  rw [eisenNorm_cast, eisenNorm_cast, eisenNorm_cast]
  unfold eisenAdd
  dsimp only
  have hsq : 0 ≤ 3 * (u.a * v.b - u.b * v.a) ^ 2 := by positivity
  linarith only [hsq,
    show 4 * (u.a ^ 2 - u.a * u.b + u.b ^ 2) * (v.a ^ 2 - v.a * v.b + v.b ^ 2) -
        ((u.a + v.a) ^ 2 - (u.a + v.a) * (u.b + v.b) + (u.b + v.b) ^ 2 -
          (u.a ^ 2 - u.a * u.b + u.b ^ 2) - (v.a ^ 2 - v.a * v.b + v.b ^ 2)) ^ 2 =
        3 * (u.a * v.b - u.b * v.a) ^ 2 by ring]

/-- Coordinate bounds from `eisenNorm z ≤ B`: `3 * z.a² ≤ 4 * B` and `3 * z.b² ≤ 4 * B`. -/
theorem eisen_coord_sq_le (z : EisenInt) :
    3 * z.a ^ 2 ≤ 4 * (eisenNorm z : ℤ) ∧ 3 * z.b ^ 2 ≤ 4 * (eisenNorm z : ℤ) := by
  have hc := eisenNorm_cast z
  constructor
  · have h1 : 3 * z.a ^ 2 + (2 * z.b - z.a) ^ 2 = 4 * (z.a ^ 2 - z.a * z.b + z.b ^ 2) := by ring
    nlinarith [sq_nonneg (2 * z.b - z.a), hc, h1]
  · have h2 : 3 * z.b ^ 2 + (2 * z.a - z.b) ^ 2 = 4 * (z.a ^ 2 - z.a * z.b + z.b ^ 2) := by ring
    nlinarith [sq_nonneg (2 * z.a - z.b), hc, h2]

/-- Exact characterization of the `6` Eisenstein units (`eisenNorm u = 1`). -/
theorem eisenNorm_eq_one_iff (u : EisenInt) :
    eisenNorm u = 1 ↔
      u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩ := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := eisen_coord_sq_le u
    have hc := eisenNorm_cast u
    rw [h] at ha hb hc
    push_cast at ha hb hc
    have ha_bd : -1 ≤ u.a ∧ u.a ≤ 1 := by constructor <;> nlinarith
    have hb_bd : -1 ≤ u.b ∧ u.b ≤ 1 := by constructor <;> nlinarith
    have ha_cases : u.a = -1 ∨ u.a = 0 ∨ u.a = 1 := by omega
    have hb_cases : u.b = -1 ∨ u.b = 0 ∨ u.b = 1 := by omega
    rcases ha_cases with ha' | ha' | ha' <;> rcases hb_cases with hb' | hb' | hb' <;>
      (rw [ha', hb'] at hc; norm_num at hc)
    · right; right; right; right; right; exact EisenInt.ext ha' hb'
    · right; left; exact EisenInt.ext ha' hb'
    · right; right; right; left; exact EisenInt.ext ha' hb'
    · right; right; left; exact EisenInt.ext ha' hb'
    · left; exact EisenInt.ext ha' hb'
    · right; right; right; right; left; exact EisenInt.ext ha' hb'
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- Exact cardinality `7` of the closed unit Eisenstein disk `{z : eisenNorm z ≤ 1}`. -/
def eisenDisk1List : List EisenInt :=
  (List.range 3).flatMap fun i =>
    (List.range 3).filterMap fun j =>
      let z : EisenInt := ⟨(i : ℤ) - 1, (j : ℤ) - 1⟩
      if eisenNorm z ≤ 1 then some z else none

theorem eisenDisk1_card : eisenDisk1List.length = 7 := rfl

/-- Exact cardinality `55` of the Eisenstein disk `{z : eisenNorm z ≤ 13}` (`|a|, |b| ≤ 4`). -/
def eisenDisk13List : List EisenInt :=
  (List.range 9).flatMap fun i =>
    (List.range 9).filterMap fun j =>
      let z : EisenInt := ⟨(i : ℤ) - 4, (j : ℤ) - 4⟩
      if eisenNorm z ≤ 13 then some z else none

theorem eisenDisk13_card : eisenDisk13List.length = 55 := rfl

/-! ### §1A. Eisenstein Model A (`π = 1 - ω`, `N(π) = 3`, `𝔽_3` Residues) -/

/-- Exact division by `π = 1 - ω` in `ℤ[ω]`: `z / (1 - ω) = z · (2 + ω) / 3`. -/
def eisenDivPi (z : EisenInt) : EisenInt :=
  let p := eisenMul z eisenPiDual
  ⟨p.a / 3, p.b / 3⟩

/-- Exact divisibility criterion by `π = 1 - ω`: `π ∣ z ↔ (z.a + z.b) % 3 = 0`. -/
theorem eisenPi_dvd_iff (z : EisenInt) :
    (∃ q : EisenInt, eisenMul eisenPi q = z) ↔ (z.a + z.b) % 3 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    unfold eisenMul eisenPi
    dsimp only
    have : (1 * q.a - -1 * q.b) + (1 * q.b + -1 * q.a - -1 * q.b) = 3 * q.b := by ring
    omega
  · intro hmod
    refine ⟨eisenDivPi z, ?_⟩
    unfold eisenDivPi eisenMul eisenPi eisenPiDual
    dsimp only
    have h1 : (z.a * 2 - z.b * 1) % 3 = 0 := by omega
    have h2 : (z.a * 1 + z.b * 2 - z.b * 1) % 3 = 0 := by omega
    ext <;> dsimp only <;> omega

/-- Exact multiplication recovery: `(1 - ω) · eisenDivPi z = z` whenever `(z.a + z.b) % 3 = 0`. -/
theorem eisenPi_mul_divPi {z : EisenInt} (hz : (z.a + z.b) % 3 = 0) :
    eisenMul eisenPi (eisenDivPi z) = z := by
  unfold eisenDivPi eisenMul eisenPi eisenPiDual
  dsimp only
  have h1 : (z.a * 2 - z.b * 1) % 3 = 0 := by omega
  have h2 : (z.a * 1 + z.b * 2 - z.b * 1) % 3 = 0 := by omega
  ext <;> dsimp only <;> omega

/-- Minimal-norm `𝔽_3` residue shift `r ∈ {0, -1, +1}` making `w + r` divisible by `π = 1 - ω`. -/
def eisenModelAShift (w : EisenInt) : EisenInt :=
  let r := (w.a + w.b) % 3
  if r = 1 then ⟨-1, 0⟩
  else if r = 2 then ⟨1, 0⟩
  else ⟨0, 0⟩

theorem eisenNorm_modelAShift_le_one (w : EisenInt) : eisenNorm (eisenModelAShift w) ≤ 1 := by
  unfold eisenModelAShift; dsimp only
  split_ifs <;> decide

theorem eisenModelAShift_makes_div (w : EisenInt) :
    ((eisenAdd w (eisenModelAShift w)).a + (eisenAdd w (eisenModelAShift w)).b) % 3 = 0 := by
  unfold eisenAdd eisenModelAShift
  dsimp only
  have h0 : 0 ≤ (w.a + w.b) % 3 := Int.emod_nonneg _ (by decide)
  have h3 : (w.a + w.b) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  split_ifs <;> dsimp only <;> omega

/-- **Eisenstein Model A (`π = 1 - ω`, `𝔽_3`) Parametric Collatz Map**:
`z / (1 - ω)` if `(1 - ω) ∣ z`, else `(u · z + r) / (1 - ω)` with minimal shift `r ∈ {0, ±1}`. -/
def eisenModelAStep (u z : EisenInt) : EisenInt :=
  if (z.a + z.b) % 3 = 0 then eisenDivPi z
  else
    let ux := eisenMul u z
    eisenDivPi (eisenAdd ux (eisenModelAShift ux))

/-- Exact divisibility equation for Model A:
`π · T_A(u, z) = z` if `π ∣ z`, else `u · z + r` with `N(r) ≤ 1`. -/
theorem eisenPi_mul_modelAStep (u z : EisenInt) :
    eisenMul eisenPi (eisenModelAStep u z) =
      if (z.a + z.b) % 3 = 0 then z
      else eisenAdd (eisenMul u z) (eisenModelAShift (eisenMul u z)) := by
  unfold eisenModelAStep
  by_cases h : (z.a + z.b) % 3 = 0
  · simp only [h, ↓reduceIte]
    exact eisenPi_mul_divPi h
  · simp only [h, ↓reduceIte]
    exact eisenPi_mul_divPi (eisenModelAShift_makes_div (eisenMul u z))

/-- **Universal 1-Step Strict Norm Contraction for ALL `6` Units in Eisenstein Model A (`N(z) ≥ 2`)**:
for ANY unit `u` (`N(u) = 1`) and ANY `z ∈ ℤ[ω]` with `2 ≤ eisenNorm z`,
`eisenNorm (eisenModelAStep u z) < eisenNorm z`! -/
theorem eisenModelAStep_unit_norm_lt {u z : EisenInt} (hu : eisenNorm u = 1)
    (hz : 2 ≤ eisenNorm z) :
    eisenNorm (eisenModelAStep u z) < eisenNorm z := by
  have hmul := congrArg eisenNorm (eisenPi_mul_modelAStep u z)
  rw [eisenNorm_mul, eisenNorm_pi] at hmul
  by_cases hdiv : (z.a + z.b) % 3 = 0
  · simp only [hdiv, ↓reduceIte] at hmul; omega
  · simp only [hdiv, ↓reduceIte] at hmul
    set r := eisenModelAShift (eisenMul u z)
    have hr : eisenNorm r ≤ 1 := eisenNorm_modelAShift_le_one (eisenMul u z)
    have hcs := eisenNorm_add_sq_le (eisenMul u z) r
    rw [← hmul, eisenNorm_mul, hu, one_mul] at hcs
    push_cast at hcs
    have hrz : (eisenNorm r : ℤ) = 0 ∨ (eisenNorm r : ℤ) = 1 := by omega
    by_contra hge
    have hgeZ : (eisenNorm z : ℤ) ≤ (eisenNorm (eisenModelAStep u z) : ℤ) := by omega
    have hzZ : (2 : ℤ) ≤ (eisenNorm z : ℤ) := by omega
    rcases hrz with hr0 | hr1
    · rw [hr0] at hcs
      nlinarith only [hcs, hgeZ, hzZ]
    · rw [hr1] at hcs
      have hdiff : 2 * (eisenNorm z : ℤ) - 1 ≤
          3 * (eisenNorm (eisenModelAStep u z) : ℤ) - (eisenNorm z : ℤ) - 1 := by omega
      have hsq : (2 * (eisenNorm z : ℤ) - 1) ^ 2 ≤
          (3 * (eisenNorm (eisenModelAStep u z) : ℤ) - (eisenNorm z : ℤ) - 1) ^ 2 := by
        nlinarith only [hdiff, hzZ]
      nlinarith only [hsq, hcs, hzZ]

/-- Pure-kernel checker on the `7`-point Eisenstein disk `{N(z) ≤ 1}` (`|a|, |b| ≤ 1`). -/
private def checkEisenDisk1 (f : EisenInt → EisenInt) (steps : ℕ) (pred : EisenInt → Bool) : Bool :=
  (List.range 3).all fun i =>
    (List.range 3).all fun j =>
      let z : EisenInt := ⟨(i : ℤ) - 1, (j : ℤ) - 1⟩
      if eisenNorm z ≤ 1 then pred (f^[steps] z) else true

private theorem checkEisenDisk1_sound (f : EisenInt → EisenInt) (steps : ℕ)
    (pred : EisenInt → Bool) (hcert : checkEisenDisk1 f steps pred = true)
    {z : EisenInt} (hz : eisenNorm z ≤ 1) :
    pred (f^[steps] z) = true := by
  obtain ⟨ha, hb⟩ := eisen_coord_sq_le z
  have ha_bd : -1 ≤ z.a ∧ z.a ≤ 1 := by constructor <;> nlinarith
  have hb_bd : -1 ≤ z.b ∧ z.b ≤ 1 := by constructor <;> nlinarith
  let i : ℕ := (z.a + 1).toNat
  let j : ℕ := (z.b + 1).toNat
  have hi : i < 3 := by dsimp only [i]; omega
  have hj : j < 3 := by dsimp only [j]; omega
  have hz_eq : (⟨(i : ℤ) - 1, (j : ℤ) - 1⟩ : EisenInt) = z := by
    ext <;> dsimp only [i, j] <;> omega
  have hall := List.all_eq_true.mp hcert i (List.mem_range.mpr hi)
  have hcell := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  dsimp only at hcell
  rw [hz_eq] at hcell
  simp only [hz, ↓reduceIte] at hcell
  exact hcell

-- Attractor predicates for Model A units
private def predModelA_1 (z : EisenInt) : Bool :=
  decide (z = ⟨0, 0⟩ ∨ z = ⟨1, 1⟩ ∨ z = ⟨-1, -1⟩)
private def predModelA_negW (z : EisenInt) : Bool :=
  decide (z = ⟨0, 0⟩ ∨ z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩)
private def predModelA_4cyc (z : EisenInt) : Bool :=
  decide (z = ⟨0, 0⟩ ∨ z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨1, 1⟩ ∨ z = ⟨-1, -1⟩)

private theorem cert_modelA_u1 : checkEisenDisk1 (eisenModelAStep ⟨1, 0⟩) 2 predModelA_1 = true := rfl
private theorem cert_modelA_um1 : checkEisenDisk1 (eisenModelAStep ⟨-1, 0⟩) 2 predModelA_1 = true := rfl
private theorem cert_modelA_uw : checkEisenDisk1 (eisenModelAStep ⟨0, 1⟩) 2 predModelA_negW = true := rfl
private theorem cert_modelA_umw : checkEisenDisk1 (eisenModelAStep ⟨0, -1⟩) 2 predModelA_negW = true := rfl
private theorem cert_modelA_u1w : checkEisenDisk1 (eisenModelAStep ⟨1, 1⟩) 1 predModelA_4cyc = true := rfl
private theorem cert_modelA_um1w : checkEisenDisk1 (eisenModelAStep ⟨-1, -1⟩) 1 predModelA_4cyc = true := rfl

/-- **Complete Global Classification of ALL `6` Units in Eisenstein Model A (`π = 1 - ω`)**:
every `z ∈ ℤ[ω]` enters the exact finite global attractor in `≤ eisenNorm z + 1` steps! -/
theorem eisenModelA_all_six_units_global_classification :
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 2 ∧
      let w := (eisenModelAStep ⟨1, 0⟩)^[k] z
      (w = ⟨0, 0⟩ ∨ w = ⟨1, 1⟩ ∨ w = ⟨-1, -1⟩) ∧ eisenModelAStep ⟨1, 0⟩ w = w) ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 2 ∧
      let w := (eisenModelAStep ⟨-1, 0⟩)^[k] z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 1⟩ ∨ w = ⟨-1, -1⟩) ∧
    IsPrimitiveCycle (eisenModelAStep ⟨-1, 0⟩) ⟨1, 1⟩ 2 ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 2 ∧
      let w := (eisenModelAStep ⟨0, 1⟩)^[k] z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨-1, 0⟩) ∧
    IsPrimitiveCycle (eisenModelAStep ⟨0, 1⟩) ⟨1, 0⟩ 2 ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 2 ∧
      let w := (eisenModelAStep ⟨0, -1⟩)^[k] z
      (w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨-1, 0⟩) ∧ eisenModelAStep ⟨0, -1⟩ w = w) ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 1 ∧
      let w := (eisenModelAStep ⟨1, 1⟩)^[k] z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨-1, 0⟩ ∨ w = ⟨1, 1⟩ ∨ w = ⟨-1, -1⟩) ∧
    IsPrimitiveCycle (eisenModelAStep ⟨1, 1⟩) ⟨1, 0⟩ 4 ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 1 ∧
      let w := (eisenModelAStep ⟨-1, -1⟩)^[k] z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨-1, 0⟩ ∨ w = ⟨1, 1⟩ ∨ w = ⟨-1, -1⟩) ∧
    IsPrimitiveCycle (eisenModelAStep ⟨-1, -1⟩) ⟨1, 0⟩ 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelAStep ⟨1, 0⟩) eisenNorm 1
      (fun w hw => eisenModelAStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 2 predModelA_1 cert_modelA_u1 h1
    unfold predModelA_1 at hc; simp only [decide_eq_true_eq] at hc
    refine ⟨2 + k, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    refine ⟨hc, ?_⟩
    rcases hc with h | h | h <;> rw [h] <;> rfl
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelAStep ⟨-1, 0⟩) eisenNorm 1
      (fun w hw => eisenModelAStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 2 predModelA_1 cert_modelA_um1 h1
    unfold predModelA_1 at hc; simp only [decide_eq_true_eq] at hc
    refine ⟨2 + k, by omega, ?_⟩
    rw [Function.iterate_add_apply]; exact hc
  · exact isPrimitiveCycle_of_checkExactPeriodChunked (eisenModelAStep ⟨-1, 0⟩) ⟨1, 1⟩ 2 0 1 rfl
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelAStep ⟨0, 1⟩) eisenNorm 1
      (fun w hw => eisenModelAStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 2 predModelA_negW cert_modelA_uw h1
    unfold predModelA_negW at hc; simp only [decide_eq_true_eq] at hc
    refine ⟨2 + k, by omega, ?_⟩
    rw [Function.iterate_add_apply]; exact hc
  · exact isPrimitiveCycle_of_checkExactPeriodChunked (eisenModelAStep ⟨0, 1⟩) ⟨1, 0⟩ 2 0 1 rfl
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelAStep ⟨0, -1⟩) eisenNorm 1
      (fun w hw => eisenModelAStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 2 predModelA_negW cert_modelA_umw h1
    unfold predModelA_negW at hc; simp only [decide_eq_true_eq] at hc
    refine ⟨2 + k, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    refine ⟨hc, ?_⟩
    rcases hc with h | h | h <;> rw [h] <;> rfl
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelAStep ⟨1, 1⟩) eisenNorm 1
      (fun w hw => eisenModelAStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 1 predModelA_4cyc cert_modelA_u1w h1
    unfold predModelA_4cyc at hc; simp only [decide_eq_true_eq] at hc
    refine ⟨1 + k, by omega, ?_⟩
    rw [Function.iterate_add_apply]; exact hc
  · exact isPrimitiveCycle_of_checkExactPeriodChunked (eisenModelAStep ⟨1, 1⟩) ⟨1, 0⟩ 4 0 3 rfl
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelAStep ⟨-1, -1⟩) eisenNorm 1
      (fun w hw => eisenModelAStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 1 predModelA_4cyc cert_modelA_um1w h1
    unfold predModelA_4cyc at hc; simp only [decide_eq_true_eq] at hc
    refine ⟨1 + k, by omega, ?_⟩
    rw [Function.iterate_add_apply]; exact hc
  · exact isPrimitiveCycle_of_checkExactPeriodChunked (eisenModelAStep ⟨-1, -1⟩) ⟨1, 0⟩ 4 0 3 rfl

-- Pure-kernel certificates for Eisenstein Model A long cycles (`36`-cycles & `18`-cycle)
private theorem cert_modelA_u2_36a :
    checkExactPeriodChunked (eisenModelAStep ⟨2, 0⟩) ⟨-9, -7⟩ 40 0 35
      (eisenModelAStep ⟨2, 0⟩ ⟨-9, -7⟩) = true := rfl
private theorem cert_modelA_u2_36b :
    checkExactPeriodChunked (eisenModelAStep ⟨2, 0⟩) ⟨-5, 4⟩ 40 0 35
      (eisenModelAStep ⟨2, 0⟩ ⟨-5, 4⟩) = true := rfl
private theorem cert_modelA_u2_disj :
    checkAvoidChunked (eisenModelAStep ⟨2, 0⟩) ⟨-5, 4⟩ 40 0 36 ⟨-9, -7⟩ = true := rfl

private theorem cert_modelA_um2_36a :
    checkExactPeriodChunked (eisenModelAStep ⟨-2, 0⟩) ⟨-9, -7⟩ 40 0 35
      (eisenModelAStep ⟨-2, 0⟩ ⟨-9, -7⟩) = true := rfl
private theorem cert_modelA_um2_36b :
    checkExactPeriodChunked (eisenModelAStep ⟨-2, 0⟩) ⟨-5, 4⟩ 40 0 35
      (eisenModelAStep ⟨-2, 0⟩ ⟨-5, 4⟩) = true := rfl
private theorem cert_modelA_um2_disj :
    checkAvoidChunked (eisenModelAStep ⟨-2, 0⟩) ⟨-5, 4⟩ 40 0 36 ⟨-9, -7⟩ = true := rfl

private theorem cert_modelA_u2mw_18 :
    checkExactPeriodChunked (eisenModelAStep ⟨2, -1⟩) ⟨-2, -2⟩ 20 0 17
      (eisenModelAStep ⟨2, -1⟩ ⟨-2, -2⟩) = true := rfl

/-- **Certified Long Cycles in Eisenstein Model A**:
- `u = 2` (`N = 4`, contractive average drift): TWO disjoint primitive `36`-cycles at `(-9, -7)` and `(-5, 4)`!
- `u = -2` (`N = 4`): TWO disjoint primitive `36`-cycles at `(-9, -7)` and `(-5, 4)`!
- `u = 2 - ω` (`N = 7`, supercritical): primitive `18`-cycle at `(-2, -2)`! -/
theorem eisenModelA_certified_long_cycles :
    IsPrimitiveCycle (eisenModelAStep ⟨2, 0⟩) ⟨-9, -7⟩ 36 ∧
    IsPrimitiveCycle (eisenModelAStep ⟨2, 0⟩) ⟨-5, 4⟩ 36 ∧
    AreDisjointOrbits (eisenModelAStep ⟨2, 0⟩) ⟨-9, -7⟩ ⟨-5, 4⟩ ∧
    IsPrimitiveCycle (eisenModelAStep ⟨-2, 0⟩) ⟨-9, -7⟩ 36 ∧
    IsPrimitiveCycle (eisenModelAStep ⟨-2, 0⟩) ⟨-5, 4⟩ 36 ∧
    AreDisjointOrbits (eisenModelAStep ⟨-2, 0⟩) ⟨-9, -7⟩ ⟨-5, 4⟩ ∧
    IsPrimitiveCycle (eisenModelAStep ⟨2, -1⟩) ⟨-2, -2⟩ 18 := by
  have h1 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 40 0 35 cert_modelA_u2_36a
  have h2 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 40 0 35 cert_modelA_u2_36b
  have h3 := areDisjointOrbits_of_checkAvoidChunked _ h1 h2 40 0 36 rfl cert_modelA_u2_disj
  have h4 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 40 0 35 cert_modelA_um2_36a
  have h5 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 40 0 35 cert_modelA_um2_36b
  have h6 := areDisjointOrbits_of_checkAvoidChunked _ h4 h5 40 0 36 rfl cert_modelA_um2_disj
  have h7 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 20 0 17 cert_modelA_u2mw_18
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ### §1B. Eisenstein Model B (`π = 2`, `N(π) = 4`, `𝔽_4` Residues) -/

/-- Minimal-norm `𝔽_4` residue shift `s ∈ {0, 1, ω, ω² = -1 - ω}` (each of norm `≤ 1`) making
`w + s` divisible by `2` in `ℤ[ω]`. -/
def eisenModelBShift (w : EisenInt) : EisenInt :=
  let ra := w.a % 2
  let rb := w.b % 2
  if ra = 1 ∧ rb = 0 then ⟨1, 0⟩
  else if ra = 0 ∧ rb = 1 then ⟨0, 1⟩
  else if ra = 1 ∧ rb = 1 then ⟨-1, -1⟩
  else ⟨0, 0⟩

theorem eisenNorm_modelBShift_le_one (w : EisenInt) : eisenNorm (eisenModelBShift w) ≤ 1 := by
  unfold eisenModelBShift; dsimp only
  split_ifs <;> decide

/-- **Eisenstein Model B (`π = 2`, `𝔽_4`) Parametric Collatz Map**:
`z / 2` if `2 ∣ z`, else `(u · z + s) / 2` with minimal shift `s ∈ {0, 1, ω, -1 - ω}`. -/
def eisenModelBStep (u z : EisenInt) : EisenInt :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨z.a / 2, z.b / 2⟩
  else
    let ux := eisenMul u z
    let v := eisenAdd ux (eisenModelBShift ux)
    ⟨v.a / 2, v.b / 2⟩

private theorem two_mul_half_add_modelBShift (w : EisenInt) :
    let v := eisenAdd w (eisenModelBShift w)
    eisenMul ⟨2, 0⟩ ⟨v.a / 2, v.b / 2⟩ = v := by
  rcases w with ⟨p, q⟩
  dsimp only [eisenAdd, eisenModelBShift, eisenMul]
  have hp0 : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq0 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hp0 with hp | hp <;> rcases hq0 with hq | hq <;>
    (simp only [hp, hq]; norm_num; omega)

/-- Exact divisibility identity for Model B:
`2 · T_B(u, z) = z` if `2 ∣ z`, else `u · z + s` with `N(s) ≤ 1`. -/
theorem two_mul_eisenModelBStep (u z : EisenInt) :
    eisenMul ⟨2, 0⟩ (eisenModelBStep u z) =
      if z.a % 2 = 0 ∧ z.b % 2 = 0 then z
      else eisenAdd (eisenMul u z) (eisenModelBShift (eisenMul u z)) := by
  unfold eisenModelBStep
  by_cases he : z.a % 2 = 0 ∧ z.b % 2 = 0
  · simp only [he.1, he.2, and_self, ↓reduceIte]
    unfold eisenMul; ext <;> dsimp only <;> omega
  · simp only [he, ↓reduceIte]
    exact two_mul_half_add_modelBShift (eisenMul u z)

/-- Universal quadratic norm inequality for Model B:
either `4 · N(T_B(u, z)) = N(z)` (even case) or
`(4 · N(T_B(u, z)) - N(u) · N(z) - N(s))² ≤ 4 · N(u) · N(z) · N(s)` with `N(s) ≤ 1`. -/
theorem eisenModelBStep_norm_quad (u z : EisenInt) :
    4 * eisenNorm (eisenModelBStep u z) = eisenNorm z ∨
    ∃ r : ℕ, r ≤ 1 ∧
      (4 * (eisenNorm (eisenModelBStep u z) : ℤ) -
          (eisenNorm u : ℤ) * (eisenNorm z : ℤ) - (r : ℤ)) ^ 2 ≤
        4 * (eisenNorm u : ℤ) * (eisenNorm z : ℤ) * (r : ℤ) := by
  have hmul := congrArg eisenNorm (two_mul_eisenModelBStep u z)
  rw [eisenNorm_mul, eisenNorm_two] at hmul
  by_cases he : z.a % 2 = 0 ∧ z.b % 2 = 0
  · simp only [he] at hmul; exact Or.inl hmul
  · simp only [he, ↓reduceIte] at hmul
    right
    set s := eisenModelBShift (eisenMul u z)
    refine ⟨eisenNorm s, eisenNorm_modelBShift_le_one _, ?_⟩
    have hcs := eisenNorm_add_sq_le (eisenMul u z) s
    rw [← hmul, eisenNorm_mul] at hcs
    push_cast at hcs
    linarith only [hcs]

/-- **Universal 1-Step Strict Contraction for ALL `6` Units in Eisenstein Model B (`N(z) ≥ 2`)**. -/
theorem eisenModelBStep_unit_norm_lt {u z : EisenInt} (hu : eisenNorm u = 1)
    (hz : 2 ≤ eisenNorm z) :
    eisenNorm (eisenModelBStep u z) < eisenNorm z := by
  rcases eisenModelBStep_norm_quad u z with hev | ⟨r, hr, hcs⟩
  · omega
  · rw [hu] at hcs
    by_contra hge
    have hgeZ : (eisenNorm z : ℤ) ≤ (eisenNorm (eisenModelBStep u z) : ℤ) := by omega
    have hzZ : (2 : ℤ) ≤ (eisenNorm z : ℤ) := by omega
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with rfl | rfl
    · simp only [Nat.cast_zero, sub_zero, mul_zero, Nat.cast_one, one_mul] at hcs
      nlinarith only [hcs, hgeZ, hzZ]
    · simp only [Nat.cast_one, one_mul, mul_one] at hcs
      have hdiff : 3 * (eisenNorm z : ℤ) - 1 ≤
          4 * (eisenNorm (eisenModelBStep u z) : ℤ) - (eisenNorm z : ℤ) - 1 := by omega
      have hsq : (3 * (eisenNorm z : ℤ) - 1) ^ 2 ≤
          (4 * (eisenNorm (eisenModelBStep u z) : ℤ) - (eisenNorm z : ℤ) - 1) ^ 2 := by
        nlinarith only [hdiff, hzZ]
      nlinarith only [hsq, hcs, hzZ]

private def predZero (z : EisenInt) : Bool := decide (z = ⟨0, 0⟩)
private def predModelB_u1 (z : EisenInt) : Bool :=
  decide (z = ⟨0, 0⟩ ∨ z = ⟨1, 0⟩ ∨ z = ⟨0, 1⟩ ∨ z = ⟨-1, -1⟩)

private theorem cert_modelB_um1 : checkEisenDisk1 (eisenModelBStep ⟨-1, 0⟩) 2 predZero = true := rfl
private theorem cert_modelB_umw : checkEisenDisk1 (eisenModelBStep ⟨0, -1⟩) 2 predZero = true := rfl
private theorem cert_modelB_u1w : checkEisenDisk1 (eisenModelBStep ⟨1, 1⟩) 2 predZero = true := rfl
private theorem cert_modelB_u1 : checkEisenDisk1 (eisenModelBStep ⟨1, 0⟩) 1 predModelB_u1 = true := rfl
private theorem cert_modelB_uw : checkEisenDisk1 (eisenModelBStep ⟨0, 1⟩) 1 predModelB_u1 = true := rfl
private theorem cert_modelB_um1w : checkEisenDisk1 (eisenModelBStep ⟨-1, -1⟩) 1 predModelB_u1 = true := rfl

/-- **Complete Global Classification of ALL `6` Units in Eisenstein Model B (`π = 2`)**:
- `u = -1`, `u = -ω`, AND `u = 1 + ω` (`= -ω²`): **`{0}` is the UNIQUE GLOBAL FIXED POINT in ALL of `ℤ[ω]`**!
- `u = 1`: exact `4` global fixed points `{0, 1, ω, ω²}`!
- `u = ω` AND `u = -1 - ω` (`= ω²`): `{0}` + unique hexagonal `3`-cycle `{1, ω, ω²}`! -/
theorem eisenModelB_all_six_units_global_classification :
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 2 ∧ (eisenModelBStep ⟨-1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 2 ∧ (eisenModelBStep ⟨0, -1⟩)^[k] z = ⟨0, 0⟩) ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 2 ∧ (eisenModelBStep ⟨1, 1⟩)^[k] z = ⟨0, 0⟩) ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 1 ∧
      let w := (eisenModelBStep ⟨1, 0⟩)^[k] z
      (w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨-1, -1⟩) ∧ eisenModelBStep ⟨1, 0⟩ w = w) ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 1 ∧
      let w := (eisenModelBStep ⟨0, 1⟩)^[k] z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨-1, -1⟩) ∧
    IsPrimitiveCycle (eisenModelBStep ⟨0, 1⟩) ⟨1, 0⟩ 3 ∧
    (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 1 ∧
      let w := (eisenModelBStep ⟨-1, -1⟩)^[k] z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨-1, -1⟩) ∧
    IsPrimitiveCycle (eisenModelBStep ⟨-1, -1⟩) ⟨1, 0⟩ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelBStep ⟨-1, 0⟩) eisenNorm 1
      (fun w hw => eisenModelBStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 2 predZero cert_modelB_um1 h1
    unfold predZero at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨2 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelBStep ⟨0, -1⟩) eisenNorm 1
      (fun w hw => eisenModelBStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 2 predZero cert_modelB_umw h1
    unfold predZero at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨2 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelBStep ⟨1, 1⟩) eisenNorm 1
      (fun w hw => eisenModelBStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 2 predZero cert_modelB_u1w h1
    unfold predZero at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨2 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelBStep ⟨1, 0⟩) eisenNorm 1
      (fun w hw => eisenModelBStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 1 predModelB_u1 cert_modelB_u1 h1
    unfold predModelB_u1 at hc; simp only [decide_eq_true_eq] at hc
    refine ⟨1 + k, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    refine ⟨hc, ?_⟩
    rcases hc with h | h | h | h <;> rw [h] <;> rfl
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelBStep ⟨0, 1⟩) eisenNorm 1
      (fun w hw => eisenModelBStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 1 predModelB_u1 cert_modelB_uw h1
    unfold predModelB_u1 at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨1 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · exact isPrimitiveCycle_of_checkExactPeriodChunked (eisenModelBStep ⟨0, 1⟩) ⟨1, 0⟩ 3 0 2 rfl
  · intro z
    obtain ⟨k, hk, h1⟩ := reaches_ball_of_strict_descent (eisenModelBStep ⟨-1, -1⟩) eisenNorm 1
      (fun w hw => eisenModelBStep_unit_norm_lt rfl (by omega)) z
    have hc := checkEisenDisk1_sound _ 1 predModelB_u1 cert_modelB_um1w h1
    unfold predModelB_u1 at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨1 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · exact isPrimitiveCycle_of_checkExactPeriodChunked (eisenModelBStep ⟨-1, -1⟩) ⟨1, 0⟩ 3 0 2 rfl

/-- **NON-UNIT 1-Step Strict Norm Contraction (`N(u) = 3 < 4`, `N(z) ≥ 14`)**:
for ANY Eisenstein multiplier `u` with `eisenNorm u = 3` (including `1 - ω` and `2 + ω`) and
ANY `z ∈ ℤ[ω]` with `14 ≤ eisenNorm z`, `eisenNorm (eisenModelBStep u z) < eisenNorm z`! -/
theorem eisenModelBStep_norm3_lt {u z : EisenInt} (hu : eisenNorm u = 3)
    (hz : 14 ≤ eisenNorm z) :
    eisenNorm (eisenModelBStep u z) < eisenNorm z := by
  rcases eisenModelBStep_norm_quad u z with hev | ⟨r, hr, hcs⟩
  · omega
  · rw [hu] at hcs
    push_cast at hcs
    by_contra hge
    have hgeZ : (eisenNorm z : ℤ) ≤ (eisenNorm (eisenModelBStep u z) : ℤ) := by omega
    have hzZ : (14 : ℤ) ≤ (eisenNorm z : ℤ) := by omega
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with rfl | rfl
    · simp only [Nat.cast_zero, sub_zero, mul_zero] at hcs
      nlinarith only [hcs, hgeZ, hzZ]
    · simp only [Nat.cast_one, mul_one] at hcs
      have hdiff : (eisenNorm z : ℤ) - 1 ≤
          4 * (eisenNorm (eisenModelBStep u z) : ℤ) - 3 * (eisenNorm z : ℤ) - 1 := by omega
      have hsq : ((eisenNorm z : ℤ) - 1) ^ 2 ≤
          (4 * (eisenNorm (eisenModelBStep u z) : ℤ) - 3 * (eisenNorm z : ℤ) - 1) ^ 2 := by
        nlinarith only [hdiff, hzZ]
      nlinarith only [hsq, hcs, hzZ]

/-- **NON-UNIT Exponential Norm Contraction (`N(u) = 3`, `N(z) ≥ 24`)**:
`16 · N(T_B(u, z)) ≤ 15 · N(z)` for ALL `N(z) ≥ 24`. -/
theorem eisenModelBStep_norm3_exp_le {u z : EisenInt} (hu : eisenNorm u = 3)
    (hz : 24 ≤ eisenNorm z) :
    16 * eisenNorm (eisenModelBStep u z) ≤ 15 * eisenNorm z := by
  rcases eisenModelBStep_norm_quad u z with hev | ⟨r, hr, hcs⟩
  · omega
  · rw [hu] at hcs
    push_cast at hcs
    by_contra hgt
    have hgtZ : 15 * (eisenNorm z : ℤ) + 1 ≤ 16 * (eisenNorm (eisenModelBStep u z) : ℤ) := by omega
    have hzZ : (24 : ℤ) ≤ (eisenNorm z : ℤ) := by omega
    have hr_cases : r = 0 ∨ r = 1 := by omega
    rcases hr_cases with rfl | rfl
    · simp only [Nat.cast_zero, sub_zero, mul_zero] at hcs
      nlinarith only [hcs, hgtZ, hzZ]
    · simp only [Nat.cast_one, mul_one] at hcs
      have hdiff : 3 * (eisenNorm z : ℤ) - 3 ≤
          4 * (4 * (eisenNorm (eisenModelBStep u z) : ℤ) - 3 * (eisenNorm z : ℤ) - 1) := by omega
      have hsq : (3 * (eisenNorm z : ℤ) - 3) ^ 2 ≤
          16 * (4 * (eisenNorm (eisenModelBStep u z) : ℤ) - 3 * (eisenNorm z : ℤ) - 1) ^ 2 := by
        nlinarith only [hdiff, hzZ]
      nlinarith only [hsq, hcs, hzZ]

/-- The exact four global fixed points of Model B for `u = 1 - ω` and `u = 2 + ω`:
`0 = (0, 0)`, `-1 = (-1, 0)`, `-ω = (0, -1)`, and `-ω² = 1 + ω = (1, 1)`. -/
def IsEisenModelBNorm3Fixed (z : EisenInt) : Prop :=
  z = ⟨0, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, 1⟩

private def predNorm3Fixed (z : EisenInt) : Bool :=
  decide (z = ⟨0, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, 1⟩)

/-- Pure-kernel checker on the exact `55`-point Eisenstein disk `{z : eisenNorm z ≤ 13}` (`|a|, |b| ≤ 4`). -/
private def checkEisenDisk13 (u : EisenInt) : Bool :=
  (List.range 9).all fun i =>
    (List.range 9).all fun j =>
      let z : EisenInt := ⟨(i : ℤ) - 4, (j : ℤ) - 4⟩
      if eisenNorm z ≤ 13 then predNorm3Fixed ((eisenModelBStep u)^[7] z) else true

private theorem cert_modelB_1mw_disk13 : checkEisenDisk13 ⟨1, -1⟩ = true := rfl
private theorem cert_modelB_2pw_disk13 : checkEisenDisk13 ⟨2, 1⟩ = true := rfl

private theorem eisenModelB_disk13_reaches_fixed (u : EisenInt)
    (hcert : checkEisenDisk13 u = true) {z : EisenInt} (hz : eisenNorm z ≤ 13) :
    IsEisenModelBNorm3Fixed ((eisenModelBStep u)^[7] z) := by
  obtain ⟨ha, hb⟩ := eisen_coord_sq_le z
  have ha_bd : -4 ≤ z.a ∧ z.a ≤ 4 := by constructor <;> nlinarith
  have hb_bd : -4 ≤ z.b ∧ z.b ≤ 4 := by constructor <;> nlinarith
  let i : ℕ := (z.a + 4).toNat
  let j : ℕ := (z.b + 4).toNat
  have hi : i < 9 := by dsimp only [i]; omega
  have hj : j < 9 := by dsimp only [j]; omega
  have hz_eq : (⟨(i : ℤ) - 4, (j : ℤ) - 4⟩ : EisenInt) = z := by
    ext <;> dsimp only [i, j] <;> omega
  have hall := List.all_eq_true.mp hcert i (List.mem_range.mpr hi)
  have hcell := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  dsimp only at hcell
  rw [hz_eq] at hcell
  simp only [hz, ↓reduceIte] at hcell
  unfold predNorm3Fixed at hcell
  unfold IsEisenModelBNorm3Fixed
  simpa only [decide_eq_true_eq] using hcell

/-- Helper: logarithmic descent to `{eisenNorm ≤ 23}` for ANY `N(u) = 3` multiplier in Model B. -/
private theorem eisenModelB_norm3_reaches_le_23 {u : EisenInt} (hu : eisenNorm u = 3)
    (z : EisenInt) :
    ∃ k : ℕ, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) ∧
      eisenNorm ((eisenModelBStep u)^[k] z) ≤ 23 := by
  have hstep16 : ∀ w : EisenInt, 24 ≤ eisenNorm w →
      (∃ m : ℕ, m ≤ 16 ∧ eisenNorm ((eisenModelBStep u)^[m] w) ≤ 23) ∨
      2 * eisenNorm ((eisenModelBStep u)^[16] w) ≤ eisenNorm w := by
    intro w _
    by_cases hhit : ∃ m : ℕ, m ≤ 16 ∧ eisenNorm ((eisenModelBStep u)^[m] w) ≤ 23
    · exact Or.inl hhit
    · right
      have hall : ∀ m : ℕ, m ≤ 16 → 24 ≤ eisenNorm ((eisenModelBStep u)^[m] w) := by
        intro m hm; by_contra hlt; exact hhit ⟨m, hm, by omega⟩
      have hmul : ∀ m : ℕ, m ≤ 16 →
          16 ^ m * eisenNorm ((eisenModelBStep u)^[m] w) ≤ 15 ^ m * eisenNorm w := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hm16 : m ≤ 16 := by omega
          have h1 := eisenModelBStep_norm3_exp_le hu (hall m hm16)
          have h2 := ih hm16
          rw [Function.iterate_succ_apply', pow_succ, pow_succ]
          calc 16 ^ m * 16 * eisenNorm (eisenModelBStep u ((eisenModelBStep u)^[m] w))
              = 16 ^ m * (16 * eisenNorm (eisenModelBStep u ((eisenModelBStep u)^[m] w))) := by ring
            _ ≤ 16 ^ m * (15 * eisenNorm ((eisenModelBStep u)^[m] w)) := Nat.mul_le_mul_left _ h1
            _ = 15 * (16 ^ m * eisenNorm ((eisenModelBStep u)^[m] w)) := by ring
            _ ≤ 15 * (15 ^ m * eisenNorm w) := Nat.mul_le_mul_left 15 h2
            _ = 15 ^ m * 15 * eisenNorm w := by ring
      have h16 := hmul 16 le_rfl
      have hpow : 2 * 15 ^ 16 ≤ 16 ^ 16 := by norm_num
      have h3 : 2 * (16 ^ 16 * eisenNorm ((eisenModelBStep u)^[16] w)) ≤ 16 ^ 16 * eisenNorm w :=
        le_trans (Nat.mul_le_mul_left 2 h16) (by
          calc 2 * (15 ^ 16 * eisenNorm w) = 2 * 15 ^ 16 * eisenNorm w := by ring
            _ ≤ 16 ^ 16 * eisenNorm w := Nat.mul_le_mul_right _ hpow)
      have hrew : 16 ^ 16 * (2 * eisenNorm ((eisenModelBStep u)^[16] w)) ≤ 16 ^ 16 * eisenNorm w := by
        linarith only [h3]
      exact Nat.le_of_mul_le_mul_left hrew (by positivity)
  suffices h : ∀ n : ℕ, ∀ w : EisenInt, eisenNorm w = n →
      ∃ k : ℕ, k ≤ 16 * Nat.log 2 n ∧ eisenNorm ((eisenModelBStep u)^[k] w) ≤ 23 by
    obtain ⟨k, hk, h23⟩ := h (eisenNorm z) z rfl
    have hmono : Nat.log 2 (eisenNorm z) ≤ Nat.log 2 (eisenNorm z + 1) := Nat.log_mono_right (by omega)
    exact ⟨k, by omega, h23⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hnw
    by_cases hle : n ≤ 23
    · exact ⟨0, Nat.zero_le _, by rw [Function.iterate_zero_apply, hnw]; exact hle⟩
    · rcases hstep16 w (by omega) with ⟨m, hm16, hm23⟩ | hhalf
      · have hlog1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
        exact ⟨m, by omega, hm23⟩
      · set y := (eisenModelBStep u)^[16] w
        by_cases hy0 : eisenNorm y = 0
        · have hlog1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
          exact ⟨16, by omega, by change eisenNorm y ≤ 23; omega⟩
        · obtain ⟨k', hk', hky⟩ := ih (eisenNorm y) (by omega) y rfl
          have hlog_step : Nat.log 2 (eisenNorm y) + 1 ≤ Nat.log 2 n := by
            have hpow_le : 2 ^ (Nat.log 2 (eisenNorm y) + 1) ≤ n := by
              rw [pow_succ']
              have h1 := Nat.pow_log_le_self 2 hy0
              omega
            exact Nat.le_log_of_pow_le (by decide) hpow_le
          refine ⟨k' + 16, by omega, ?_⟩
          rw [Function.iterate_add_apply]
          exact hky

/-- **NON-UNIT Global Contraction Champion (`u = 1 - ω` AND `u = 2 + ω`, `|u| = √3 < 2`)**:
EVERY `z ∈ ℤ[ω]` reaches the exact `4` global fixed points `{0, -1, -ω, 1 + ω}` in at most
`16 * Nat.log 2 (eisenNorm z + 1) + 17` steps via the certified `55`-point disk `{N ≤ 13}`!
Consequently BOTH `u = 1 - ω` and `u = 2 + ω` have **ZERO divergent orbits** and **NO cycles
other than `{0, -1, -ω, 1 + ω}`** in ALL of `ℤ[ω]`! -/
theorem eisenModelB_nonunit_global_contraction_55disk :
    eisenDisk13List.length = 55 ∧
    (∀ z : EisenInt, ∃ k : ℕ, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) + 17 ∧
      IsEisenModelBNorm3Fixed ((eisenModelBStep ⟨1, -1⟩)^[k] z) ∧
      eisenModelBStep ⟨1, -1⟩ ((eisenModelBStep ⟨1, -1⟩)^[k] z) = (eisenModelBStep ⟨1, -1⟩)^[k] z) ∧
    (∀ z : EisenInt, ∃ k : ℕ, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) + 17 ∧
      IsEisenModelBNorm3Fixed ((eisenModelBStep ⟨2, 1⟩)^[k] z) ∧
      eisenModelBStep ⟨2, 1⟩ ((eisenModelBStep ⟨2, 1⟩)^[k] z) = (eisenModelBStep ⟨2, 1⟩)^[k] z) := by
  refine ⟨eisenDisk13_card, ?_, ?_⟩
  · intro z
    obtain ⟨k₁, hk₁, h23⟩ := eisenModelB_norm3_reaches_le_23 (u := ⟨1, -1⟩) rfl z
    obtain ⟨k₂, hk₂, h13⟩ := reaches_ball_of_strict_descent (eisenModelBStep ⟨1, -1⟩) eisenNorm 13
      (fun w hw => eisenModelBStep_norm3_lt rfl (by omega)) ((eisenModelBStep ⟨1, -1⟩)^[k₁] z)
    have hfix := eisenModelB_disk13_reaches_fixed ⟨1, -1⟩ cert_modelB_1mw_disk13 h13
    refine ⟨7 + k₂ + k₁, by omega, ?_, ?_⟩
    · rw [Function.iterate_add_apply, Function.iterate_add_apply]; exact hfix
    · rw [Function.iterate_add_apply, Function.iterate_add_apply]
      rcases hfix with h | h | h | h <;> rw [h] <;> rfl
  · intro z
    obtain ⟨k₁, hk₁, h23⟩ := eisenModelB_norm3_reaches_le_23 (u := ⟨2, 1⟩) rfl z
    obtain ⟨k₂, hk₂, h13⟩ := reaches_ball_of_strict_descent (eisenModelBStep ⟨2, 1⟩) eisenNorm 13
      (fun w hw => eisenModelBStep_norm3_lt rfl (by omega)) ((eisenModelBStep ⟨2, 1⟩)^[k₁] z)
    have hfix := eisenModelB_disk13_reaches_fixed ⟨2, 1⟩ cert_modelB_2pw_disk13 h13
    refine ⟨7 + k₂ + k₁, by omega, ?_, ?_⟩
    · rw [Function.iterate_add_apply, Function.iterate_add_apply]; exact hfix
    · rw [Function.iterate_add_apply, Function.iterate_add_apply]
      rcases hfix with h | h | h | h <;> rw [h] <;> rfl

-- Pure-kernel certificate for Eisenstein Model B supercritical `105`-cycle (`u = 2 - ω`, `N = 7`)
private theorem cert_modelB_u2mw_105 :
    checkExactPeriodChunked (eisenModelBStep ⟨2, -1⟩) ⟨-7, -5⟩ 52 2 0
      (eisenModelBStep ⟨2, -1⟩ ⟨-7, -5⟩) = true := rfl

/-- **Certified `105`-Cycle in Eisenstein Model B (`u = 2 - ω`, `N = 7`)**:
`(-7, -5)` generates a primitive cycle of exact minimal period `105`! -/
theorem eisenModelB_u2mw_certified_105_cycle :
    IsPrimitiveCycle (eisenModelBStep ⟨2, -1⟩) ⟨-7, -5⟩ 105 :=
  isPrimitiveCycle_of_checkExactPeriodChunked _ _ 52 2 0 cert_modelB_u2mw_105

end EisensteinAtlas

/-!
## §2. `ℤ[√-2]` (`π = √-2`, `π² = -2`, `N(π) = 2`): Pitfall Guard, Unit Global `N ≤ 5` Classification, & Chiral Asymmetry
-/

section SqrtNeg2Atlas

/-- Exact Cauchy–Schwarz quadratic norm inequality on `ℤ[√-2]` (pure `ℤ`, zero `Real.sqrt`!):
`(N(u + v) - N(u) - N(v))² ≤ 4 · N(u) · N(v)`. -/
theorem sn2Norm_add_sq_le (u v : SqrtNeg2Int) :
    ((sn2Norm (sn2Add u v) : ℤ) - (sn2Norm u : ℤ) - (sn2Norm v : ℤ)) ^ 2 ≤
      4 * (sn2Norm u : ℤ) * (sn2Norm v : ℤ) := by
  rw [sn2Norm_cast, sn2Norm_cast, sn2Norm_cast]
  unfold sn2Add
  dsimp only
  have hsq : 0 ≤ 8 * (u.a * v.b - u.b * v.a) ^ 2 := by positivity
  linarith only [hsq,
    show 4 * (u.a ^ 2 + 2 * u.b ^ 2) * (v.a ^ 2 + 2 * v.b ^ 2) -
        ((u.a + v.a) ^ 2 + 2 * (u.b + v.b) ^ 2 -
          (u.a ^ 2 + 2 * u.b ^ 2) - (v.a ^ 2 + 2 * v.b ^ 2)) ^ 2 =
        8 * (u.a * v.b - u.b * v.a) ^ 2 by ring]

/-- Ring conjugation `a + b√-2 ↦ a - b√-2` on `ℤ[√-2]`. -/
def sn2Conj (z : SqrtNeg2Int) : SqrtNeg2Int := ⟨z.a, -z.b⟩

theorem sn2Conj_mul (z w : SqrtNeg2Int) :
    sn2Conj (sn2Mul z w) = sn2Mul (sn2Conj z) (sn2Conj w) := by
  ext <;> dsimp [sn2Conj, sn2Mul] <;> ring

theorem sn2Conj_norm (z : SqrtNeg2Int) : sn2Norm (sn2Conj z) = sn2Norm z := by
  zify; rw [sn2Norm_cast, sn2Norm_cast]; dsimp [sn2Conj]; ring

/-- Exact divisibility criterion by `π = √-2`: `π ∣ z ↔ z.a % 2 = 0`. -/
theorem sn2Pi_dvd_iff (z : SqrtNeg2Int) :
    (∃ q : SqrtNeg2Int, sn2Mul sn2Pi q = z) ↔ z.a % 2 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    unfold sn2Mul sn2Pi; dsimp only; omega
  · intro h
    refine ⟨⟨z.b, -(z.a / 2)⟩, ?_⟩
    unfold sn2Mul sn2Pi
    ext <;> dsimp only <;> omega

/-- Exact characterization of the `2` units of `ℤ[√-2]`: `sn2Norm u = 1 ↔ u = 1 ∨ u = -1`. -/
theorem sn2Norm_eq_one_iff (u : SqrtNeg2Int) :
    sn2Norm u = 1 ↔ u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ := by
  constructor
  · intro h
    have hc := sn2Norm_cast u
    rw [h] at hc
    push_cast at hc
    have hb0 : u.b = 0 := by nlinarith [sq_nonneg u.a, sq_nonneg u.b]
    have ha2 : u.a ^ 2 = 1 := by nlinarith
    have ha : u.a = 1 ∨ u.a = -1 := by
      have : (u.a - 1) * (u.a + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> omega
    rcases ha with ha' | ha'
    · left; exact SqrtNeg2Int.ext ha' hb0
    · right; exact SqrtNeg2Int.ext ha' hb0
  · rintro (rfl | rfl) <;> rfl

/-- Exact parametric Collatz map on `ℤ[√-2]` (`π = √-2`):
`z / π` if `π ∣ z` (`2 ∣ z.a`), else `(u · z + 1) / π`. -/
def sn2Step (u z : SqrtNeg2Int) : SqrtNeg2Int :=
  if z.a % 2 = 0 then ⟨z.b, -(z.a / 2)⟩
  else
    let w := sn2Add (sn2Mul u z) sn2One
    ⟨w.b, -(w.a / 2)⟩

/-- **Exact Well-Definedness Characterization in `ℤ[√-2]`**:
`u · z + 1` is divisible by `π = √-2` for every odd `z` (`π ∤ z`) **IFF** `π ∤ u` (`u.a % 2 ≠ 0`),
in which case `π · sn2Step u z = z` (`π ∣ z`) or `u · z + 1` (`π ∤ z`). -/
theorem sn2Step_mul_pi {u : SqrtNeg2Int} (hu : u.a % 2 ≠ 0) (z : SqrtNeg2Int) :
    sn2Mul sn2Pi (sn2Step u z) =
      if z.a % 2 = 0 then z else sn2Add (sn2Mul u z) sn2One := by
  unfold sn2Step sn2Mul sn2Pi sn2Add sn2One
  by_cases hz : z.a % 2 = 0
  · simp only [hz, ↓reduceIte]
    ext <;> dsimp only <;> omega
  · simp only [hz, ↓reduceIte]
    have hprod : (u.a * z.a - 2 * u.b * z.b + 1) % 2 = 0 := by
      have hu1 : u.a % 2 = 1 := by omega
      have hz1 : z.a % 2 = 1 := by omega
      have hmul : (u.a * z.a) % 2 = 1 := by rw [Int.mul_emod, hu1, hz1]; rfl
      have h2 : 2 * u.b * z.b = 2 * (u.b * z.b) := by ring
      omega
    ext <;> dsimp only <;> omega

/-- **`[CC3]` Critical Pitfall Guard for `ℤ[√-2]`**:
`u = 2 + π = ⟨2, 1⟩` is **ILL-DEFINED** as a `ℤ[√-2]` Collatz multiplier because
`2 = -π²`, so `2 + π = π · (1 - π)` is divisible by `π`, and hence for EVERY odd `z` (`π ∤ z`),
`(2 + π) · z + 1` is NEVER divisible by `π`! -/
theorem sn2_two_add_pi_ill_defined :
    sn2Mul sn2Pi ⟨1, -1⟩ = ⟨2, 1⟩ ∧
    ∀ z : SqrtNeg2Int, z.a % 2 ≠ 0 →
      ¬ ∃ q : SqrtNeg2Int, sn2Mul sn2Pi q = sn2Add (sn2Mul ⟨2, 1⟩ z) sn2One := by
  refine ⟨rfl, fun z _ h => ?_⟩
  have hmod := (sn2Pi_dvd_iff _).mp h
  unfold sn2Add sn2Mul sn2One at hmod
  dsimp only at hmod
  omega

/-- **3-Line Pure-`ℤ` Global-Descent Theorem for `N(u) = 1` in `ℤ[√-2]` (`N(z) ≥ 6`)**:
for EVERY unit `u ∈ {±1}` and EVERY `z ∈ ℤ[√-2]` with `6 ≤ sn2Norm z`,
`sn2Norm (sn2Step u z) < sn2Norm z`! -/
theorem sn2Step_unit_norm_lt {u z : SqrtNeg2Int} (hu : sn2Norm u = 1)
    (hz : 6 ≤ sn2Norm z) :
    sn2Norm (sn2Step u z) < sn2Norm z := by
  have hu_odd : u.a % 2 ≠ 0 := by
    rcases (sn2Norm_eq_one_iff u).mp hu with rfl | rfl <;> decide
  have hmul := congrArg sn2Norm (sn2Step_mul_pi hu_odd z)
  rw [sn2Norm_mul, sn2Norm_pi] at hmul
  by_cases hdiv : z.a % 2 = 0
  · simp only [hdiv, ↓reduceIte] at hmul; omega
  · simp only [hdiv, ↓reduceIte] at hmul
    have hcs := sn2Norm_add_sq_le (sn2Mul u z) sn2One
    rw [← hmul, sn2Norm_mul, hu, one_mul, sn2Norm_one] at hcs
    push_cast at hcs
    by_contra hge
    have hgeZ : (sn2Norm z : ℤ) ≤ (sn2Norm (sn2Step u z) : ℤ) := by omega
    have hzZ : (6 : ℤ) ≤ (sn2Norm z : ℤ) := by omega
    have hdiff : (sn2Norm z : ℤ) - 1 ≤
        2 * (sn2Norm (sn2Step u z) : ℤ) - (sn2Norm z : ℤ) - 1 := by omega
    have hsq : ((sn2Norm z : ℤ) - 1) ^ 2 ≤
        (2 * (sn2Norm (sn2Step u z) : ℤ) - (sn2Norm z : ℤ) - 1) ^ 2 := by
      nlinarith only [hdiff, hzZ]
    nlinarith only [hsq, hcs, hzZ]

/-- Exact cardinality `11` of the `ℤ[√-2]` ball `{z : sn2Norm z ≤ 5}` (`|a| ≤ 2, |b| ≤ 1`). -/
def sn2Ball5List : List SqrtNeg2Int :=
  (List.range 5).flatMap fun i =>
    (List.range 3).filterMap fun j =>
      let z : SqrtNeg2Int := ⟨(i : ℤ) - 2, (j : ℤ) - 1⟩
      if sn2Norm z ≤ 5 then some z else none

theorem sn2Ball5_card : sn2Ball5List.length = 11 := rfl

private def checkSn2Ball5 (u : SqrtNeg2Int) (steps : ℕ) (pred : SqrtNeg2Int → Bool) : Bool :=
  (List.range 5).all fun i =>
    (List.range 3).all fun j =>
      let z : SqrtNeg2Int := ⟨(i : ℤ) - 2, (j : ℤ) - 1⟩
      if sn2Norm z ≤ 5 then pred ((sn2Step u)^[steps] z) else true

private theorem checkSn2Ball5_sound (u : SqrtNeg2Int) (steps : ℕ) (pred : SqrtNeg2Int → Bool)
    (hcert : checkSn2Ball5 u steps pred = true) {z : SqrtNeg2Int} (hz : sn2Norm z ≤ 5) :
    pred ((sn2Step u)^[steps] z) = true := by
  have hc := sn2Norm_cast z
  have ha_bd : -2 ≤ z.a ∧ z.a ≤ 2 := by constructor <;> nlinarith [sq_nonneg z.b]
  have hb_bd : -1 ≤ z.b ∧ z.b ≤ 1 := by constructor <;> nlinarith [sq_nonneg z.a]
  let i : ℕ := (z.a + 2).toNat
  let j : ℕ := (z.b + 1).toNat
  have hi : i < 5 := by dsimp only [i]; omega
  have hj : j < 3 := by dsimp only [j]; omega
  have hz_eq : (⟨(i : ℤ) - 2, (j : ℤ) - 1⟩ : SqrtNeg2Int) = z := by
    ext <;> dsimp only [i, j] <;> omega
  have hall := List.all_eq_true.mp hcert i (List.mem_range.mpr hi)
  have hcell := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  dsimp only at hcell
  rw [hz_eq] at hcell
  simp only [hz, ↓reduceIte] at hcell
  exact hcell

private def predSn2Zero (z : SqrtNeg2Int) : Bool := decide (z = ⟨0, 0⟩)
private def predSn2Um1 (z : SqrtNeg2Int) : Bool :=
  decide (z = ⟨0, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨0, -1⟩)

private theorem cert_sn2_u1_ball5 : checkSn2Ball5 ⟨1, 0⟩ 5 predSn2Zero = true := rfl
private theorem cert_sn2_um1_ball5 : checkSn2Ball5 ⟨-1, 0⟩ 4 predSn2Um1 = true := rfl

/-- **Global `N ≤ 5` Classification Theorem for Unit Multipliers `N(u) = 1` in `ℤ[√-2]`**:
- `u = 1`: **EVERY `z ∈ ℤ[√-2]` reaches `0`** (unique global fixed point, ZERO nontrivial cycles)!
- `u = -1`: **EVERY `z ∈ ℤ[√-2]` reaches `{0}` or the unique `2`-cycle `{-1, -π}`**! -/
theorem sn2_unit_global_classification :
    sn2Ball5List.length = 11 ∧
    (∀ z : SqrtNeg2Int, ∃ k : ℕ, k ≤ sn2Norm z + 5 ∧ (sn2Step ⟨1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
    (∀ z : SqrtNeg2Int, ∃ k : ℕ, k ≤ sn2Norm z + 4 ∧
      let w := (sn2Step ⟨-1, 0⟩)^[k] z
      w = ⟨0, 0⟩ ∨ w = ⟨-1, 0⟩ ∨ w = ⟨0, -1⟩) ∧
    IsPrimitiveCycle (sn2Step ⟨-1, 0⟩) ⟨-1, 0⟩ 2 := by
  refine ⟨sn2Ball5_card, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨k, hk, h5⟩ := reaches_ball_of_strict_descent (sn2Step ⟨1, 0⟩) sn2Norm 5
      (fun w hw => sn2Step_unit_norm_lt rfl (by omega)) z
    have hc := checkSn2Ball5_sound ⟨1, 0⟩ 5 predSn2Zero cert_sn2_u1_ball5 h5
    unfold predSn2Zero at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨5 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · intro z
    obtain ⟨k, hk, h5⟩ := reaches_ball_of_strict_descent (sn2Step ⟨-1, 0⟩) sn2Norm 5
      (fun w hw => sn2Step_unit_norm_lt rfl (by omega)) z
    have hc := checkSn2Ball5_sound ⟨-1, 0⟩ 4 predSn2Um1 cert_sn2_um1_ball5 h5
    unfold predSn2Um1 at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨4 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · exact isPrimitiveCycle_of_checkExactPeriodChunked (sn2Step ⟨-1, 0⟩) ⟨-1, 0⟩ 2 0 1 rfl

-- Pure-kernel certificates for `ℤ[√-2]` chiral (`N = 3`) and supercritical (`u = 3`) cycles
private theorem cert_sn2_1ppi_5 :
    checkExactPeriodChunked (sn2Step ⟨1, 1⟩) ⟨1, 0⟩ 10 0 4 (sn2Step ⟨1, 1⟩ ⟨1, 0⟩) = true := rfl
private theorem cert_sn2_1ppi_13 :
    checkExactPeriodChunked (sn2Step ⟨1, 1⟩) ⟨7, -4⟩ 15 0 12 (sn2Step ⟨1, 1⟩ ⟨7, -4⟩) = true := rfl
private theorem cert_sn2_1ppi_disj :
    checkAvoidChunked (sn2Step ⟨1, 1⟩) ⟨7, -4⟩ 10 0 5 ⟨1, 0⟩ = true := rfl
private theorem cert_sn2_1mpi_3 :
    checkExactPeriodChunked (sn2Step ⟨1, -1⟩) ⟨1, 0⟩ 5 0 2 (sn2Step ⟨1, -1⟩ ⟨1, 0⟩) = true := rfl

private theorem cert_sn2_u3_4 :
    checkExactPeriodChunked (sn2Step ⟨3, 0⟩) ⟨1, 0⟩ 5 0 3 (sn2Step ⟨3, 0⟩ ⟨1, 0⟩) = true := rfl
private theorem cert_sn2_u3_16a :
    checkExactPeriodChunked (sn2Step ⟨3, 0⟩) ⟨3, -2⟩ 20 0 15 (sn2Step ⟨3, 0⟩ ⟨3, -2⟩) = true := rfl
private theorem cert_sn2_u3_16b :
    checkExactPeriodChunked (sn2Step ⟨3, 0⟩) ⟨9, -2⟩ 20 0 15 (sn2Step ⟨3, 0⟩ ⟨9, -2⟩) = true := rfl
private theorem cert_sn2_u3_16_disj :
    checkAvoidChunked (sn2Step ⟨3, 0⟩) ⟨9, -2⟩ 20 0 16 ⟨3, -2⟩ = true := rfl

/-- **Chiral Conjugate Asymmetry in `ℤ[√-2]` (`u = 1 + π` vs `u = 1 - π`, both `N(u) = 3`)**:
although `1 - π = \overline{1 + π}` have identical norm `3`, conjugation flips `π ↦ -π`,
breaking equivariance (`conj(T_{1+π}(1)) = 1 + π ≠ -1 - π = T_{1-π}(conj(1))`):
- `u = 1 + π` has fixed points `{0}`, `{-1}`, a certified primitive `5`-cycle at `(1, 0)`, AND a
  disjoint **certified primitive `13`-cycle** at `(7, -4)`!
- `u = 1 - π` has fixed point `{0}` and a **certified primitive `3`-cycle** `(1, 0) → (-1, -1) → (0, 1)`! -/
theorem sn2_chiral_conjugate_asymmetry :
    sn2Conj ⟨1, 1⟩ = ⟨1, -1⟩ ∧
    sn2Norm ⟨1, 1⟩ = 3 ∧
    sn2Norm ⟨1, -1⟩ = 3 ∧
    sn2Conj (sn2Step ⟨1, 1⟩ ⟨1, 0⟩) ≠ sn2Step ⟨1, -1⟩ (sn2Conj ⟨1, 0⟩) ∧
    sn2Step ⟨1, 1⟩ ⟨-1, 0⟩ = ⟨-1, 0⟩ ∧
    IsPrimitiveCycle (sn2Step ⟨1, 1⟩) ⟨1, 0⟩ 5 ∧
    IsPrimitiveCycle (sn2Step ⟨1, 1⟩) ⟨7, -4⟩ 13 ∧
    AreDisjointOrbits (sn2Step ⟨1, 1⟩) ⟨1, 0⟩ ⟨7, -4⟩ ∧
    IsPrimitiveCycle (sn2Step ⟨1, -1⟩) ⟨1, 0⟩ 3 := by
  have h5 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 10 0 4 cert_sn2_1ppi_5
  have h13 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 15 0 12 cert_sn2_1ppi_13
  have hdisj := areDisjointOrbits_of_checkAvoidChunked _ h5 h13 10 0 5 rfl cert_sn2_1ppi_disj
  have h3 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 5 0 2 cert_sn2_1mpi_3
  exact ⟨rfl, rfl, rfl, by decide, rfl, h5, h13, hdisj, h3⟩

/-- **Certified Supercritical Cycles in `ℤ[√-2]` (`u = 3`, `N = 9`)**:
embedded `4`-cycle at `(1, 0)` plus TWO disjoint primitive `16`-cycles at `(3, -2)` and `(9, -2)`! -/
theorem sn2_supercritical_u3_cycles :
    IsPrimitiveCycle (sn2Step ⟨3, 0⟩) ⟨1, 0⟩ 4 ∧
    IsPrimitiveCycle (sn2Step ⟨3, 0⟩) ⟨3, -2⟩ 16 ∧
    IsPrimitiveCycle (sn2Step ⟨3, 0⟩) ⟨9, -2⟩ 16 ∧
    AreDisjointOrbits (sn2Step ⟨3, 0⟩) ⟨3, -2⟩ ⟨9, -2⟩ := by
  have h4 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 5 0 3 cert_sn2_u3_4
  have h16a := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 20 0 15 cert_sn2_u3_16a
  have h16b := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 20 0 15 cert_sn2_u3_16b
  have hdisj := areDisjointOrbits_of_checkAvoidChunked _ h16a h16b 20 0 16 rfl cert_sn2_u3_16_disj
  exact ⟨h4, h16a, h16b, hdisj⟩

end SqrtNeg2Atlas

/-!
## §3. `ℤ[(1 + √-7)/2]` (`π² = π - 2`, `N(π) = 2`): Exact `N(u) = 4` Zero-Drift Criticality & Giant Cycles
-/

section SqrtNeg7Atlas

/-- Ring of integers `ℤ[(1 + √-7)/2]`: `⟨a, b⟩` represents `a + b · π` where `π = (1 + √-7)/2`
satisfies `π² = π - 2`. -/
@[ext]
structure Z7Int where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def z7Zero : Z7Int := ⟨0, 0⟩
def z7One : Z7Int := ⟨1, 0⟩
/-- Prime element `π = (1 + √-7)/2` of norm `2` (`π · (1 - π) = 2`). -/
def z7Pi : Z7Int := ⟨0, 1⟩
def z7Add (z w : Z7Int) : Z7Int := ⟨z.a + w.a, z.b + w.b⟩
def z7Sub (z w : Z7Int) : Z7Int := ⟨z.a - w.a, z.b - w.b⟩
def z7Neg (z : Z7Int) : Z7Int := ⟨-z.a, -z.b⟩
def z7Mul (z w : Z7Int) : Z7Int :=
  ⟨z.a * w.a - 2 * z.b * w.b, z.a * w.b + z.b * w.a + z.b * w.b⟩
/-- Ring conjugation `a + b π ↦ (a + b) - b π` (since `\bar{π} = 1 - π`). -/
def z7Conj (z : Z7Int) : Z7Int := ⟨z.a + z.b, -z.b⟩

/-- Field norm `N(a + b π) = a² + a b + 2 b²` in `ℕ`. -/
def z7Norm (z : Z7Int) : ℕ :=
  (z.a ^ 2 + z.a * z.b + 2 * z.b ^ 2).natAbs

theorem z7Norm_int_nonneg (z : Z7Int) : 0 ≤ z.a ^ 2 + z.a * z.b + 2 * z.b ^ 2 := by
  nlinarith [sq_nonneg (2 * z.a + z.b), sq_nonneg z.b]

theorem z7Norm_cast (z : Z7Int) : (z7Norm z : ℤ) = z.a ^ 2 + z.a * z.b + 2 * z.b ^ 2 :=
  Int.natAbs_of_nonneg (z7Norm_int_nonneg z)

theorem z7Norm_zero : z7Norm z7Zero = 0 := rfl
theorem z7Norm_one : z7Norm z7One = 1 := rfl
theorem z7Norm_pi : z7Norm z7Pi = 2 := rfl

theorem z7Norm_eq_zero_iff (z : Z7Int) : z7Norm z = 0 ↔ z = z7Zero := by
  constructor
  · intro h
    have hc := z7Norm_cast z
    rw [h] at hc
    push_cast at hc
    have h4 : (2 * z.a + z.b) ^ 2 + 7 * z.b ^ 2 = 0 := by linarith only [hc]
    have hb0 : z.b = 0 := by nlinarith [sq_nonneg (2 * z.a + z.b), sq_nonneg z.b]
    have ha0 : z.a = 0 := by nlinarith [sq_nonneg (2 * z.a + z.b)]
    exact Z7Int.ext ha0 hb0
  · rintro rfl; rfl

/-- Exact multiplicativity of the `ℤ[(1 + √-7)/2]` norm: `N(z · w) = N(z) · N(w)`. -/
theorem z7Norm_mul (z w : Z7Int) : z7Norm (z7Mul z w) = z7Norm z * z7Norm w := by
  zify
  rw [z7Norm_cast, z7Norm_cast, z7Norm_cast]
  unfold z7Mul; dsimp only; ring

/-- Exact splitting of `2` in `ℤ[(1 + √-7)/2]`: `π · (1 - π) = 2`! -/
theorem z7_two_splits : z7Mul z7Pi ⟨1, -1⟩ = ⟨2, 0⟩ := rfl

/-- Exact Cauchy–Schwarz quadratic norm inequality on `ℤ[(1 + √-7)/2]` (pure `ℤ`, zero `Real.sqrt`!):
`(N(u + v) - N(u) - N(v))² ≤ 4 · N(u) · N(v)`. -/
theorem z7Norm_add_sq_le (u v : Z7Int) :
    ((z7Norm (z7Add u v) : ℤ) - (z7Norm u : ℤ) - (z7Norm v : ℤ)) ^ 2 ≤
      4 * (z7Norm u : ℤ) * (z7Norm v : ℤ) := by
  rw [z7Norm_cast, z7Norm_cast, z7Norm_cast]
  unfold z7Add; dsimp only
  have hsq : 0 ≤ 7 * (u.a * v.b - u.b * v.a) ^ 2 := by positivity
  linarith only [hsq,
    show 4 * (u.a ^ 2 + u.a * u.b + 2 * u.b ^ 2) * (v.a ^ 2 + v.a * v.b + 2 * v.b ^ 2) -
        ((u.a + v.a) ^ 2 + (u.a + v.a) * (u.b + v.b) + 2 * (u.b + v.b) ^ 2 -
          (u.a ^ 2 + u.a * u.b + 2 * u.b ^ 2) - (v.a ^ 2 + v.a * v.b + 2 * v.b ^ 2)) ^ 2 =
        7 * (u.a * v.b - u.b * v.a) ^ 2 by ring]

/-- Coordinate bounds from `z7Norm z ≤ B`: `7 * z.b² ≤ 4 * B` and `7 * z.a² ≤ 8 * B`. -/
theorem z7_coord_sq_le (z : Z7Int) :
    7 * z.b ^ 2 ≤ 4 * (z7Norm z : ℤ) ∧ 7 * z.a ^ 2 ≤ 8 * (z7Norm z : ℤ) := by
  have hc := z7Norm_cast z
  constructor
  · have h1 : (2 * z.a + z.b) ^ 2 + 7 * z.b ^ 2 = 4 * (z.a ^ 2 + z.a * z.b + 2 * z.b ^ 2) := by ring
    nlinarith [sq_nonneg (2 * z.a + z.b), hc, h1]
  · have h2 : (4 * z.b + z.a) ^ 2 + 7 * z.a ^ 2 = 8 * (z.a ^ 2 + z.a * z.b + 2 * z.b ^ 2) := by ring
    nlinarith [sq_nonneg (4 * z.b + z.a), hc, h2]

/-- Exact characterization of the `2` units of `ℤ[(1 + √-7)/2]`: `z7Norm u = 1 ↔ u = 1 ∨ u = -1`. -/
theorem z7Norm_eq_one_iff (u : Z7Int) :
    z7Norm u = 1 ↔ u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ := by
  constructor
  · intro h
    obtain ⟨hb, _⟩ := z7_coord_sq_le u
    have hc := z7Norm_cast u
    rw [h] at hb hc
    push_cast at hb hc
    have hb0 : u.b = 0 := by nlinarith [sq_nonneg u.b]
    have ha2 : u.a ^ 2 = 1 := by nlinarith
    have ha : u.a = 1 ∨ u.a = -1 := by
      have : (u.a - 1) * (u.a + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> omega
    rcases ha with ha' | ha'
    · left; exact Z7Int.ext ha' hb0
    · right; exact Z7Int.ext ha' hb0
  · rintro (rfl | rfl) <;> rfl

/-- Exact divisibility criterion by `π = (1 + √-7)/2`: `π ∣ z ↔ z.a % 2 = 0`. -/
theorem z7Pi_dvd_iff (z : Z7Int) :
    (∃ q : Z7Int, z7Mul z7Pi q = z) ↔ z.a % 2 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    unfold z7Mul z7Pi; dsimp only; omega
  · intro h
    refine ⟨⟨z.a / 2 + z.b, -(z.a / 2)⟩, ?_⟩
    unfold z7Mul z7Pi
    ext <;> dsimp only <;> omega

/-- Exact parametric Collatz map on `ℤ[(1 + √-7)/2]` (`π = (1 + √-7)/2`):
`z / π` if `π ∣ z` (`2 ∣ z.a`), else `(u · z + 1) / π`. -/
def z7Step (u z : Z7Int) : Z7Int :=
  if z.a % 2 = 0 then ⟨z.a / 2 + z.b, -(z.a / 2)⟩
  else
    let w := z7Add (z7Mul u z) z7One
    ⟨w.a / 2 + w.b, -(w.a / 2)⟩

/-- **Exact Well-Definedness Characterization in `ℤ[(1 + √-7)/2]`**:
if `π ∤ u` (`u.a % 2 ≠ 0`), then `π · z7Step u z = z` (`π ∣ z`) or `u · z + 1` (`π ∤ z`). -/
theorem z7Step_mul_pi {u : Z7Int} (hu : u.a % 2 ≠ 0) (z : Z7Int) :
    z7Mul z7Pi (z7Step u z) =
      if z.a % 2 = 0 then z else z7Add (z7Mul u z) z7One := by
  unfold z7Step z7Mul z7Pi z7Add z7One
  by_cases hz : z.a % 2 = 0
  · simp only [hz, ↓reduceIte]
    ext <;> dsimp only <;> omega
  · simp only [hz, ↓reduceIte]
    have hprod : (u.a * z.a - 2 * u.b * z.b + 1) % 2 = 0 := by
      have hu1 : u.a % 2 = 1 := by omega
      have hz1 : z.a % 2 = 1 := by omega
      have hmul : (u.a * z.a) % 2 = 1 := by rw [Int.mul_emod, hu1, hz1]; rfl
      have h2 : 2 * u.b * z.b = 2 * (u.b * z.b) := by ring
      omega
    ext <;> dsimp only <;> omega

/-- **`[CC3]` Critical Pitfall Guard for `ℤ[(1 + √-7)/2]`**:
`u = 2 + π = ⟨2, 1⟩` is **ILL-DEFINED** as a `ℤ[(1 + √-7)/2]` Collatz multiplier because
`2 = π · (1 - π)`, so `2 + π = π · (2 - π)` is divisible by `π`, and hence for EVERY odd `z`,
`(2 + π) · z + 1` is NEVER divisible by `π`! -/
theorem z7_two_add_pi_ill_defined :
    z7Mul z7Pi ⟨2, -1⟩ = ⟨2, 1⟩ ∧
    ∀ z : Z7Int, z.a % 2 ≠ 0 →
      ¬ ∃ q : Z7Int, z7Mul z7Pi q = z7Add (z7Mul ⟨2, 1⟩ z) z7One := by
  refine ⟨rfl, fun z _ h => ?_⟩
  have hmod := (z7Pi_dvd_iff _).mp h
  unfold z7Add z7Mul z7One at hmod
  dsimp only at hmod
  omega

/-- **3-Line Pure-`ℤ` Global-Descent Theorem for `N(u) = 1` in `ℤ[(1 + √-7)/2]` (`N(z) ≥ 6`)**:
for EVERY unit `u ∈ {±1}` and EVERY `z ∈ ℤ[(1 + √-7)/2]` with `6 ≤ z7Norm z`,
`z7Norm (z7Step u z) < z7Norm z`! -/
theorem z7Step_unit_norm_lt {u z : Z7Int} (hu : z7Norm u = 1)
    (hz : 6 ≤ z7Norm z) :
    z7Norm (z7Step u z) < z7Norm z := by
  have hu_odd : u.a % 2 ≠ 0 := by
    rcases (z7Norm_eq_one_iff u).mp hu with rfl | rfl <;> decide
  have hmul := congrArg z7Norm (z7Step_mul_pi hu_odd z)
  rw [z7Norm_mul, z7Norm_pi] at hmul
  by_cases hdiv : z.a % 2 = 0
  · simp only [hdiv, ↓reduceIte] at hmul; omega
  · simp only [hdiv, ↓reduceIte] at hmul
    have hcs := z7Norm_add_sq_le (z7Mul u z) z7One
    rw [← hmul, z7Norm_mul, hu, one_mul, z7Norm_one] at hcs
    push_cast at hcs
    by_contra hge
    have hgeZ : (z7Norm z : ℤ) ≤ (z7Norm (z7Step u z) : ℤ) := by omega
    have hzZ : (6 : ℤ) ≤ (z7Norm z : ℤ) := by omega
    have hdiff : (z7Norm z : ℤ) - 1 ≤
        2 * (z7Norm (z7Step u z) : ℤ) - (z7Norm z : ℤ) - 1 := by omega
    have hsq : ((z7Norm z : ℤ) - 1) ^ 2 ≤
        (2 * (z7Norm (z7Step u z) : ℤ) - (z7Norm z : ℤ) - 1) ^ 2 := by
      nlinarith only [hdiff, hzZ]
    nlinarith only [hsq, hcs, hzZ]

/-- Exact cardinality `13` of the `ℤ[(1 + √-7)/2]` ball `{z : z7Norm z ≤ 5}` (`|a| ≤ 2, |b| ≤ 1`). -/
def z7Ball5List : List Z7Int :=
  (List.range 5).flatMap fun i =>
    (List.range 3).filterMap fun j =>
      let z : Z7Int := ⟨(i : ℤ) - 2, (j : ℤ) - 1⟩
      if z7Norm z ≤ 5 then some z else none

theorem z7Ball5_card : z7Ball5List.length = 13 := rfl

private def checkZ7Ball5 (u : Z7Int) (steps : ℕ) (pred : Z7Int → Bool) : Bool :=
  (List.range 5).all fun i =>
    (List.range 3).all fun j =>
      let z : Z7Int := ⟨(i : ℤ) - 2, (j : ℤ) - 1⟩
      if z7Norm z ≤ 5 then pred ((z7Step u)^[steps] z) else true

private theorem checkZ7Ball5_sound (u : Z7Int) (steps : ℕ) (pred : Z7Int → Bool)
    (hcert : checkZ7Ball5 u steps pred = true) {z : Z7Int} (hz : z7Norm z ≤ 5) :
    pred ((z7Step u)^[steps] z) = true := by
  obtain ⟨hb, ha⟩ := z7_coord_sq_le z
  have ha_bd : -2 ≤ z.a ∧ z.a ≤ 2 := by constructor <;> nlinarith
  have hb_bd : -1 ≤ z.b ∧ z.b ≤ 1 := by constructor <;> nlinarith
  let i : ℕ := (z.a + 2).toNat
  let j : ℕ := (z.b + 1).toNat
  have hi : i < 5 := by dsimp only [i]; omega
  have hj : j < 3 := by dsimp only [j]; omega
  have hz_eq : (⟨(i : ℤ) - 2, (j : ℤ) - 1⟩ : Z7Int) = z := by
    ext <;> dsimp only [i, j] <;> omega
  have hall := List.all_eq_true.mp hcert i (List.mem_range.mpr hi)
  have hcell := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  dsimp only at hcell
  rw [hz_eq] at hcell
  simp only [hz, ↓reduceIte] at hcell
  exact hcell

private def predZ7Zero (z : Z7Int) : Bool := decide (z = ⟨0, 0⟩)

private theorem cert_z7_u1_ball5 : checkZ7Ball5 ⟨1, 0⟩ 6 predZ7Zero = true := rfl
private theorem cert_z7_um1_ball5 : checkZ7Ball5 ⟨-1, 0⟩ 6 predZ7Zero = true := rfl

/-- **Global `N ≤ 5` Classification Theorem for Unit Multipliers `N(u) = 1` in `ℤ[(1 + √-7)/2]`**:
BOTH `u = 1` AND `u = -1` have **`{0}` as the UNIQUE GLOBAL FIXED POINT in ALL of `ℤ[(1 + √-7)/2]`**
(every orbit terminates at `0` in `≤ z7Norm z + 6` steps — ZERO nontrivial cycles!!)! -/
theorem z7_unit_global_classification :
    z7Ball5List.length = 13 ∧
    (∀ z : Z7Int, ∃ k : ℕ, k ≤ z7Norm z + 6 ∧ (z7Step ⟨1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
    (∀ z : Z7Int, ∃ k : ℕ, k ≤ z7Norm z + 6 ∧ (z7Step ⟨-1, 0⟩)^[k] z = ⟨0, 0⟩) := by
  refine ⟨z7Ball5_card, ?_, ?_⟩
  · intro z
    obtain ⟨k, hk, h5⟩ := reaches_ball_of_strict_descent (z7Step ⟨1, 0⟩) z7Norm 5
      (fun w hw => z7Step_unit_norm_lt rfl (by omega)) z
    have hc := checkZ7Ball5_sound ⟨1, 0⟩ 6 predZ7Zero cert_z7_u1_ball5 h5
    unfold predZ7Zero at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨6 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · intro z
    obtain ⟨k, hk, h5⟩ := reaches_ball_of_strict_descent (z7Step ⟨-1, 0⟩) z7Norm 5
      (fun w hw => z7Step_unit_norm_lt rfl (by omega)) z
    have hc := checkZ7Ball5_sound ⟨-1, 0⟩ 6 predZ7Zero cert_z7_um1_ball5 h5
    unfold predZ7Zero at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨6 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩

/-- **Exact `N(u) = 4` Zero-Drift Criticality vs Algebraic Impossibility Over `ℤ`**:
1. Over `ℤ`, NO odd multiplier `u` satisfies `u² = 4` (`N(u) = N(2)²` is algebraically impossible!).
2. In `ℤ[(1 + √-7)/2]`, because `(2) = (π)(1 - π)` splits, BOTH `u = 1 + π` and `u = -1 - π` are
   **coprime to `π`** (`π ∤ u`, hence well-defined Collatz multipliers!) AND have **EXACT CRITICAL
   NORM `N(u) = 4 = N(π)²`** (zero expected logarithmic norm drift `log(N(u)/N(π)²) = 0`)! -/
theorem z7_exact_zero_drift_criticality_vs_int :
    (∀ u : ℤ, u % 2 ≠ 0 → u ^ 2 ≠ 4) ∧
    (¬ ∃ q : Z7Int, z7Mul z7Pi q = ⟨1, 1⟩) ∧
    z7Norm ⟨1, 1⟩ = z7Norm z7Pi ^ 2 ∧
    (¬ ∃ q : Z7Int, z7Mul z7Pi q = ⟨-1, -1⟩) ∧
    z7Norm ⟨-1, -1⟩ = z7Norm z7Pi ^ 2 := by
  refine ⟨?_, ?_, rfl, ?_, rfl⟩
  · intro u hu h4
    have : (u - 2) * (u + 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2 <;> omega
  · intro h; have hm := (z7Pi_dvd_iff _).mp h; dsimp at hm; omega
  · intro h; have hm := (z7Pi_dvd_iff _).mp h; dsimp at hm; omega

-- Pure-kernel certificates for `ℤ[(1 + √-7)/2]` subcritical (`N = 2`), critical (`N = 4`), & supercritical (`u = 3`) cycles!
private theorem cert_z7_1mw_3 :
    checkExactPeriodChunked (z7Step ⟨1, -1⟩) ⟨-1, 0⟩ 5 0 2 (z7Step ⟨1, -1⟩ ⟨-1, 0⟩) = true := rfl
private theorem cert_z7_m1pw_2 :
    checkExactPeriodChunked (z7Step ⟨-1, 1⟩) ⟨-1, 0⟩ 5 0 1 (z7Step ⟨-1, 1⟩ ⟨-1, 0⟩) = true := rfl
private theorem cert_z7_m1pw_3 :
    checkExactPeriodChunked (z7Step ⟨-1, 1⟩) ⟨1, -2⟩ 5 0 2 (z7Step ⟨-1, 1⟩ ⟨1, -2⟩) = true := rfl

-- EXACT CRITICAL N(u) = 4 GIANT CYCLES (chunk size ≤ 50, depth ≤ 60!):
-- u = 1 + π: TWO disjoint primitive 126-cycles at (11, -26) and (7, 24)
private theorem cert_z7_crit1_126a :
    checkExactPeriodChunked (z7Step ⟨1, 1⟩) ⟨11, -26⟩ 45 2 35
      (z7Step ⟨1, 1⟩ ⟨11, -26⟩) = true := rfl
private theorem cert_z7_crit1_126b :
    checkExactPeriodChunked (z7Step ⟨1, 1⟩) ⟨7, 24⟩ 45 2 35
      (z7Step ⟨1, 1⟩ ⟨7, 24⟩) = true := rfl
private theorem cert_z7_crit1_126_disj :
    checkAvoidChunked (z7Step ⟨1, 1⟩) ⟨7, 24⟩ 45 2 36 ⟨11, -26⟩ = true := rfl

-- u = -1 - π: primitive 3-cycle at (-1, 0), primitive 52-cycle at (5, 0), & GIANT primitive 226-cycle at (1, 12)!
private theorem cert_z7_crit2_3 :
    checkExactPeriodChunked (z7Step ⟨-1, -1⟩) ⟨-1, 0⟩ 5 0 2
      (z7Step ⟨-1, -1⟩ ⟨-1, 0⟩) = true := rfl
private theorem cert_z7_crit2_52 :
    checkExactPeriodChunked (z7Step ⟨-1, -1⟩) ⟨5, 0⟩ 30 1 21
      (z7Step ⟨-1, -1⟩ ⟨5, 0⟩) = true := rfl
private theorem cert_z7_crit2_226 :
    checkExactPeriodChunked (z7Step ⟨-1, -1⟩) ⟨1, 12⟩ 50 4 25
      (z7Step ⟨-1, -1⟩ ⟨1, 12⟩) = true := rfl
private theorem cert_z7_crit2_disj_3_52 :
    checkAvoidChunked (z7Step ⟨-1, -1⟩) ⟨5, 0⟩ 5 0 3 ⟨-1, 0⟩ = true := rfl
private theorem cert_z7_crit2_disj_3_226 :
    checkAvoidChunked (z7Step ⟨-1, -1⟩) ⟨1, 12⟩ 5 0 3 ⟨-1, 0⟩ = true := rfl
private theorem cert_z7_crit2_disj_52_226 :
    checkAvoidChunked (z7Step ⟨-1, -1⟩) ⟨1, 12⟩ 30 1 22 ⟨5, 0⟩ = true := rfl

-- Supercritical u = 3 (N = 9): primitive 5-cycle at (-1, 0)
private theorem cert_z7_u3_5 :
    checkExactPeriodChunked (z7Step ⟨3, 0⟩) ⟨-1, 0⟩ 5 0 4 (z7Step ⟨3, 0⟩ ⟨-1, 0⟩) = true := rfl

/-- **Certified Critical `N(u) = 4` Giant Cycles (`126`, `126`, `52`, `226`) in `ℤ[(1 + √-7)/2]`**:
- `u = 1 + π`: fixed points `{0}, {-1}` plus **TWO disjoint primitive `126`-cycles** at `(11, -26)` and `(7, 24)`!
- `u = -1 - π`: `{0}` plus mutually disjoint primitive **`3`-cycle** at `(-1, 0)`, **`52`-cycle** at `(5, 0)`,
  and **`226`-cycle** at `(1, 12)`! -/
theorem z7_critical_norm4_giant_cycles :
    z7Step ⟨1, 1⟩ ⟨-1, 0⟩ = ⟨-1, 0⟩ ∧
    IsPrimitiveCycle (z7Step ⟨1, 1⟩) ⟨11, -26⟩ 126 ∧
    IsPrimitiveCycle (z7Step ⟨1, 1⟩) ⟨7, 24⟩ 126 ∧
    AreDisjointOrbits (z7Step ⟨1, 1⟩) ⟨11, -26⟩ ⟨7, 24⟩ ∧
    IsPrimitiveCycle (z7Step ⟨-1, -1⟩) ⟨-1, 0⟩ 3 ∧
    IsPrimitiveCycle (z7Step ⟨-1, -1⟩) ⟨5, 0⟩ 52 ∧
    IsPrimitiveCycle (z7Step ⟨-1, -1⟩) ⟨1, 12⟩ 226 ∧
    AreDisjointOrbits (z7Step ⟨-1, -1⟩) ⟨-1, 0⟩ ⟨5, 0⟩ ∧
    AreDisjointOrbits (z7Step ⟨-1, -1⟩) ⟨-1, 0⟩ ⟨1, 12⟩ ∧
    AreDisjointOrbits (z7Step ⟨-1, -1⟩) ⟨5, 0⟩ ⟨1, 12⟩ := by
  have h126a := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 45 2 35 cert_z7_crit1_126a
  have h126b := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 45 2 35 cert_z7_crit1_126b
  have hd126 := areDisjointOrbits_of_checkAvoidChunked _ h126a h126b 45 2 36 rfl cert_z7_crit1_126_disj
  have h3 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 5 0 2 cert_z7_crit2_3
  have h52 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 30 1 21 cert_z7_crit2_52
  have h226 := isPrimitiveCycle_of_checkExactPeriodChunked _ _ 50 4 25 cert_z7_crit2_226
  have hd352 := areDisjointOrbits_of_checkAvoidChunked _ h3 h52 5 0 3 rfl cert_z7_crit2_disj_3_52
  have hd3226 := areDisjointOrbits_of_checkAvoidChunked _ h3 h226 5 0 3 rfl cert_z7_crit2_disj_3_226
  have hd52226 := areDisjointOrbits_of_checkAvoidChunked _ h52 h226 30 1 22 rfl cert_z7_crit2_disj_52_226
  exact ⟨rfl, h126a, h126b, hd126, h3, h52, h226, hd352, hd3226, hd52226⟩

/-- **Certified Subcritical (`N = 2`) & Supercritical (`u = 3`, `N = 9`) Cycles in `ℤ[(1 + √-7)/2]`**:
- `u = 1 - π` (`N = 2`): primitive `3`-cycle `(-1, 0) → (1, 0) → (0, -1)`.
- `u = -1 + π` (`N = 2`): fixed point `1`, primitive `2`-cycle at `(-1, 0)`, primitive `3`-cycle at `(1, -2)`.
- `u = 3` (`N = 9`): primitive `5`-cycle at `(-1, 0)`. -/
theorem z7_subcritical_and_supercritical_cycles :
    z7Norm ⟨1, -1⟩ = 2 ∧
    IsPrimitiveCycle (z7Step ⟨1, -1⟩) ⟨-1, 0⟩ 3 ∧
    z7Norm ⟨-1, 1⟩ = 2 ∧
    z7Step ⟨-1, 1⟩ ⟨1, 0⟩ = ⟨1, 0⟩ ∧
    IsPrimitiveCycle (z7Step ⟨-1, 1⟩) ⟨-1, 0⟩ 2 ∧
    IsPrimitiveCycle (z7Step ⟨-1, 1⟩) ⟨1, -2⟩ 3 ∧
    z7Norm ⟨3, 0⟩ = 9 ∧
    IsPrimitiveCycle (z7Step ⟨3, 0⟩) ⟨-1, 0⟩ 5 :=
  ⟨rfl,
   isPrimitiveCycle_of_checkExactPeriodChunked _ _ 5 0 2 cert_z7_1mw_3,
   rfl, rfl,
   isPrimitiveCycle_of_checkExactPeriodChunked _ _ 5 0 1 cert_z7_m1pw_2,
   isPrimitiveCycle_of_checkExactPeriodChunked _ _ 5 0 2 cert_z7_m1pw_3,
   rfl,
   isPrimitiveCycle_of_checkExactPeriodChunked _ _ 5 0 4 cert_z7_u3_5⟩

end SqrtNeg7Atlas

/-!
## §4. Master Capstone: Class-Number-1 Euclidean Imaginary Quadratic Collatz Atlas
-/

section MasterAtlas

/-- **Master Capstone (`euclidean_imaginary_quadratic_collatz_atlas_master`)**:
Unconditional, pure-`ℤ`, pure-kernel formalization of the complete class-number-1 Euclidean
imaginary quadratic Collatz atlas across `ℤ[ω]` (Models A & B), `ℤ[√-2]`, and `ℤ[(1 + √-7)/2]`:
1. **Eisenstein `ℤ[ω]`**: complete unit global classifications for Models A (`π = 1 - ω`) & B (`π = 2`),
   non-unit `u = 1 - ω` & `2 + ω` global contraction via the certified `55`-point disk `{N ≤ 13}`,
   plus certified disjoint `36`-cycles (Model A `u = ±2`), `18`-cycle (Model A `u = 2 - ω`), and
   `105`-cycle (Model B `u = 2 - ω`);
2. **`ℤ[√-2]`**: `[CC3]` pitfall guard (`u = 2 + π` ill-defined), unit `N(u) = 1` global `N ≤ 5`
   classification (`u = 1 → {0}`, `u = -1 → {0, {-1, -π}}`), chiral conjugate asymmetry (`u = 1 + π`
   certified `5`- & `13`-cycles vs `u = 1 - π` certified `3`-cycle), plus supercritical `u = 3`
   `4`-cycle & disjoint `16`-cycles;
3. **`ℤ[(1 + √-7)/2]`**: `[CC3]` pitfall guard (`u = 2 + π` ill-defined), unit `N(u) = 1` global
   `N ≤ 5` classification (`u = ±1 → {0}` uniquely!), exact `N(u) = 4` zero-drift criticality
   (proved algebraically impossible over `ℤ`!) with certified giant `126`-cycles (`u = 1 + π`),
   `52`-cycle & `226`-cycle (`u = -1 - π`), plus subcritical `N = 2` & supercritical `u = 3` cycles. -/
theorem euclidean_imaginary_quadratic_collatz_atlas_master :
    -- 1. Eisenstein Z[omega]: Model A & B global unit theorems, 55-pt non-unit global contraction, & 36-/105-cycles
    (eisenDisk1List.length = 7 ∧
      eisenDisk13List.length = 55 ∧
      (∀ z : EisenInt, ∃ k, k ≤ eisenNorm z + 2 ∧ (eisenModelBStep ⟨-1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      (∀ z : EisenInt, ∃ k, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) + 17 ∧
        IsEisenModelBNorm3Fixed ((eisenModelBStep ⟨1, -1⟩)^[k] z)) ∧
      (∀ z : EisenInt, ∃ k, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) + 17 ∧
        IsEisenModelBNorm3Fixed ((eisenModelBStep ⟨2, 1⟩)^[k] z)) ∧
      IsPrimitiveCycle (eisenModelAStep ⟨2, 0⟩) ⟨-9, -7⟩ 36 ∧
      IsPrimitiveCycle (eisenModelAStep ⟨2, 0⟩) ⟨-5, 4⟩ 36 ∧
      AreDisjointOrbits (eisenModelAStep ⟨2, 0⟩) ⟨-9, -7⟩ ⟨-5, 4⟩ ∧
      IsPrimitiveCycle (eisenModelBStep ⟨2, -1⟩) ⟨-7, -5⟩ 105) ∧
    -- 2. Z[sqrt(-2)]: pitfall guard, unit N <= 5 global classification, chiral 13-cycle vs 3-cycle, & u = 3 cycles
    ((∀ z : SqrtNeg2Int, z.a % 2 ≠ 0 →
        ¬ ∃ q : SqrtNeg2Int, sn2Mul sn2Pi q = sn2Add (sn2Mul ⟨2, 1⟩ z) sn2One) ∧
      (∀ z : SqrtNeg2Int, ∃ k, k ≤ sn2Norm z + 5 ∧ (sn2Step ⟨1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      (∀ z : SqrtNeg2Int, ∃ k, k ≤ sn2Norm z + 4 ∧
        let w := (sn2Step ⟨-1, 0⟩)^[k] z; w = ⟨0, 0⟩ ∨ w = ⟨-1, 0⟩ ∨ w = ⟨0, -1⟩) ∧
      sn2Conj (sn2Step ⟨1, 1⟩ ⟨1, 0⟩) ≠ sn2Step ⟨1, -1⟩ (sn2Conj ⟨1, 0⟩) ∧
      IsPrimitiveCycle (sn2Step ⟨1, 1⟩) ⟨7, -4⟩ 13 ∧
      IsPrimitiveCycle (sn2Step ⟨1, -1⟩) ⟨1, 0⟩ 3 ∧
      IsPrimitiveCycle (sn2Step ⟨3, 0⟩) ⟨3, -2⟩ 16 ∧
      IsPrimitiveCycle (sn2Step ⟨3, 0⟩) ⟨9, -2⟩ 16 ∧
      AreDisjointOrbits (sn2Step ⟨3, 0⟩) ⟨3, -2⟩ ⟨9, -2⟩) ∧
    -- 3. Z[(1 + sqrt(-7))/2]: pitfall guard, unit N <= 5 global classification, exact N(u) = 4 criticality vs Z, & 126-/52-/226-cycles
    ((∀ z : Z7Int, z.a % 2 ≠ 0 →
        ¬ ∃ q : Z7Int, z7Mul z7Pi q = z7Add (z7Mul ⟨2, 1⟩ z) z7One) ∧
      (∀ z : Z7Int, ∃ k, k ≤ z7Norm z + 6 ∧ (z7Step ⟨1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      (∀ z : Z7Int, ∃ k, k ≤ z7Norm z + 6 ∧ (z7Step ⟨-1, 0⟩)^[k] z = ⟨0, 0⟩) ∧
      (∀ u : ℤ, u % 2 ≠ 0 → u ^ 2 ≠ 4) ∧
      (¬ ∃ q : Z7Int, z7Mul z7Pi q = ⟨1, 1⟩) ∧
      z7Norm ⟨1, 1⟩ = z7Norm z7Pi ^ 2 ∧
      IsPrimitiveCycle (z7Step ⟨1, 1⟩) ⟨11, -26⟩ 126 ∧
      IsPrimitiveCycle (z7Step ⟨1, 1⟩) ⟨7, 24⟩ 126 ∧
      AreDisjointOrbits (z7Step ⟨1, 1⟩) ⟨11, -26⟩ ⟨7, 24⟩ ∧
      IsPrimitiveCycle (z7Step ⟨-1, -1⟩) ⟨5, 0⟩ 52 ∧
      IsPrimitiveCycle (z7Step ⟨-1, -1⟩) ⟨1, 12⟩ 226 ∧
      AreDisjointOrbits (z7Step ⟨-1, -1⟩) ⟨5, 0⟩ ⟨1, 12⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨eisenDisk1_card, eisenDisk13_card,
      eisenModelB_all_six_units_global_classification.1,
      fun z => let ⟨k, hk, hf, _⟩ := eisenModelB_nonunit_global_contraction_55disk.2.1 z; ⟨k, hk, hf⟩,
      fun z => let ⟨k, hk, hf, _⟩ := eisenModelB_nonunit_global_contraction_55disk.2.2 z; ⟨k, hk, hf⟩,
      eisenModelA_certified_long_cycles.1,
      eisenModelA_certified_long_cycles.2.1,
      eisenModelA_certified_long_cycles.2.2.1,
      eisenModelB_u2mw_certified_105_cycle⟩
  · exact ⟨sn2_two_add_pi_ill_defined.2,
      fun z => let ⟨k, hk, h0⟩ := sn2_unit_global_classification.2.1 z; ⟨k, by omega, h0⟩,
      fun z => let ⟨k, hk, hw⟩ := sn2_unit_global_classification.2.2.1 z; ⟨k, by omega, hw⟩,
      sn2_chiral_conjugate_asymmetry.2.2.2.1,
      sn2_chiral_conjugate_asymmetry.2.2.2.2.2.2.1,
      sn2_chiral_conjugate_asymmetry.2.2.2.2.2.2.2.2,
      sn2_supercritical_u3_cycles.2.1,
      sn2_supercritical_u3_cycles.2.2.1,
      sn2_supercritical_u3_cycles.2.2.2⟩
  · exact ⟨z7_two_add_pi_ill_defined.2,
      z7_unit_global_classification.2.1,
      z7_unit_global_classification.2.2,
      z7_exact_zero_drift_criticality_vs_int.1,
      z7_exact_zero_drift_criticality_vs_int.2.1,
      z7_exact_zero_drift_criticality_vs_int.2.2.1,
      z7_critical_norm4_giant_cycles.2.1,
      z7_critical_norm4_giant_cycles.2.2.1,
      z7_critical_norm4_giant_cycles.2.2.2.1,
      z7_critical_norm4_giant_cycles.2.2.2.2.2.1,
      z7_critical_norm4_giant_cycles.2.2.2.2.2.2.1,
      z7_critical_norm4_giant_cycles.2.2.2.2.2.2.2.2.2⟩

end MasterAtlas

end EuclideanImaginaryQuadraticCollatz

end
