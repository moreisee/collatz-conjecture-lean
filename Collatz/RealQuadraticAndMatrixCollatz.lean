module

public import Collatz.Basic
public import Collatz.Core
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Pure-`ℤ` Real-Quadratic (`ℤ[φ]`, `ℤ[√3]`, `ℤ[√2]`) & Full `2×2` Integer Matrix (`M_2(ℤ)`, `UT_2(ℤ)`) Collatz Atlas

This standalone algebraic-dynamics module proves four unconditional Collatz classification,
invariant-manifold, chiral-asymmetry, and spectral-radius dichotomy theorems using **pure integer
arithmetic ONLY** (ZERO floating-point numbers, ZERO real square roots or logarithms, default Lean
heartbeats, and strictly standard Lean foundations `{propext, Classical.choice, Quot.sound}`):

1. **§1. Golden Ratio Ring `ℤ[φ]` (`φ² = φ + 1`, `π = 2` inert, `𝔽_4` reps `{0, 1, φ, 1 - φ}`)**:
   - Exact ring `ZPhiInt` with multiplicative norm `N(a + b φ) = a² + a b - b²`, Galois involution
     `σ(a + b φ) = (a + b) - b φ` commuting identically with `zphiStep`, and positive-definite
     pure-`ℤ` quadratic Lyapunov form `Q(a, b) := (2 a + b)² + 5 b²`.
   - Exact 1-line pure-`ℤ` SOS identities:
     * `11 Q(a, b) - 4 Q(±φ · α) = 5 (2 a - b)² + 5 b² ≥ 0`;
     * `11 Q(a, b) - 4 Q(±(1 - φ) · α) = 5 (2 a + 3 b)² + 5 b² ≥ 0`;
     * `52 Q(X) + 286 Q(R) - 44 Q(X + R) = 2 Q(2 X - 11 R) ≥ 0`,
     yielding **`16 Q(T_u(α)) ≤ 13 Q(α) + 156`** (`< 16 Q(α)` for ALL `Q ≥ 53`, `≤ 15 Q(α)` for
     ALL `Q ≥ 78`), collapsing ALL of `ℤ[φ]` into the exact **`33`-point attractor `{Q ≤ 52}`**!
   - Complete global classification for ALL `4` fundamental units `{±φ, ±(1 - φ)}` + units `±1`:
     * `u = -φ` and `u = φ - 1`: EVERY `z : ZPhiInt` reaches the **UNIQUE fixed point `(0, 0)`** in
       `≤ 16 · Nat.log 2 (Q(z) + 1) + 31` steps!
     * `u = +φ` and `u = 1 - φ`: EVERY `z : ZPhiInt` enters exact Galois-conjugate `5`-cycle sets
       (`4` fixed points + minimal `2`-cycle `(0, 1) ↔ (1, 0)` / `(1, -1) ↔ (1, 0)`) in
       `≤ 16 · Nat.log 2 (Q(z) + 1) + 27` steps!
     * `u = ±1`: global descent for `Q ≥ 7` onto the exact `7`-pt ball `{Q ≤ 6}` (`u = -1 → {0}`;
       `u = 1 → {0, 1, φ, 1 - φ}`).

2. **§2. Real Quadratic `ℤ[√3]` (`ZSqrt3Int`, `τ² = 3`) Hyperbolic `1D` Escape Manifold Theorem**:
   - Units `u = ±1`: global contraction for `a² + 3 b² ≥ 5` onto the exact `11`-pt ball `{Q ≤ 4}`.
   - Exact pure-`ℤ` ordered-ring cones `z3Nonneg2` (`a - b√3 ≥ 0`) and `z3Nonneg1` (`a + b√3 ≥ 0`),
     with exact polynomial factorizations proving pure-`ℤ` equivalences with the hyperbolic strips:
     * `u = 2 + √3`: `(a = 0 ∧ b = 0) ∨ (0 ≤ a b ∧ (a² - 3 b²)² + 1 ≤ 2 (a² + 3 b²))` (`|σ_2| ≤ 1`);
     * `u = 2 - √3`: `3 a² + 9 b² ≤ 4 ∨ (3 a b ≤ 1 ∧ (3 a² + 9 b² - 4)² ≤ 12 (1 - 3 a b)²)`.
   - **Unconditional 1-Step `T_u`-Invariance** of BOTH hyperbolic strips, plus **unconditional
     arbitrary-length (`∀ k ≥ 1`) exponential escape witnesses INSIDE BOTH strips**:
     `z₀ = (-1, 0) + 2^k (2 + √3)^k` and `w₀ = (1, 0) + 2^k (2 - √3)^k`!

3. **§3. Real Quadratic `ℤ[√2]` (`ZSqrt2Int`, `s² = 2`) Chiral Galois Asymmetry & Supercritical `π = √2` Escape**:
   - Units `u = ±1`: global contraction for `a² + 2 b² ≥ 4` onto the exact `9`-pt ball `{Q ≤ 3}`.
   - **Certified Chiral Galois Asymmetry (`π = 2`, reps `{0, 1, √2, 1 + √2}`)**:
     * `u = 1 + √2`: ALL `8` pairwise-disjoint certified cycles (`4` fixed + minimal `3, 4, 5, 23`-cycles)
       + exhaustive `[-10, 10]²` (`441` pts) convergence in `≤ 12` steps;
     * `u = 1 - √2`: ALL `5` pairwise-disjoint certified cycles (`4` fixed + minimal `4`-cycle)
       + exhaustive `[-10, 10]²` (`441` pts) convergence in `≤ 25` steps;
     * Direct witness breaking Galois equivariance (`z2Conj (T_{1+√2}(1)) ≠ T_{1-√2}(z2Conj 1)`).
   - **Supercritical `π = √2` Unconditional Arbitrary-Length Escape**: for EVERY `k ≥ 1`,
     `z₀ = (-1, 0) + (√2)^k (1 + √2)^k` exhibits `k` consecutive steps of strict quadratic growth!

4. **§4. Full `2×2` Integer Matrix `M_2(ℤ)` & `UT_2(ℤ)` Spectral-Radius Dichotomy (`ρ(U) < 2` vs `ρ(U) > 2`)**:
   - **Subcritical Pure-`ℤ` Global Contraction & Unconditional Eventual Periodicity (`ρ < 2`, ZERO escapes)**:
     * Unipotent shear `U_uni = [[1, 1], [0, 1]]` (`ρ = 1`): `Q_uni = a² + b² + 4(c² + d²)`,
       `7 Q_uni(A) - 4 Q_uni(U_uni A) = 2(a - 2c)² + a² + 2(b - 2d)² + b² ≥ 0` ⇒ global descent
       for `Q_uni ≥ 41`, logarithmic entry into `{Q_uni ≤ 40}`, and EVERY orbit eventually periodic!
     * Fibonacci hyperbolic `U_fib = [[1, 1], [1, 0]]` (`ρ = φ < 2`): `Q_fib = (2c + a)² + 5a² + (2d + b)² + 5b²`,
       `11 Q_fib(A) - 4 Q_fib(U_fib A) = 5(2c - a)² + 5a² + 5(2d - b)² + 5b² ≥ 0` ⇒ global descent
       for `Q_fib ≥ 243`, logarithmic entry into `{Q_fib ≤ 242}`, and EVERY orbit eventually periodic!
     * Order-`6` rotation `U_rot = [[0, -1], [1, 1]]` (`ρ = 1`): exact isometry `Q_rot(U_rot A) = Q_rot(A)`,
       global descent for `Q_rot ≥ 7`, and EVERY orbit eventually periodic!
   - **Supercritical Exponential Blowup (`ρ > 2`)**:
     * `UT_2(ℤ)` shear `U_ut = [[3, 1], [0, 1]]` (`ρ = 3`): 2-line invariant (`c = 0, d = 1` forever)
       proving unconditional infinite `(3/2)^t` blowup `2^t (y_t + 1) ≥ 3^t (y_0 + 1)` and unbounded
       strict growth `∀ t, y_t < y_{t+1}` + concrete `34`-step witness `y_{34} = 1,574,801`!
     * `SL_2(ℤ)` hyperbolic `U_sl2 = [[2, 1], [1, 1]]` (`ρ = φ² > 2`): arbitrary-`k` exponential escape
       `A₀ = ⟨-1, 0, 0, 0⟩ + 2^k U_sl2^k` with strict entry growth at every step `j < k`!

5. **§5. Master Capstone**: `real_quadratic_and_matrix_collatz_master`.
-/

@[expose] public section

namespace RealQuadraticAndMatrixCollatz

/-!
## §0. Shared Pure-`ℕ` Logarithmic Contraction, Pigeonhole Periodicity, & Kernel Checkers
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

/-- Finite-ball pigeonhole theorem: if every orbit enters a finite set `S : Finset α`,
then EVERY orbit is unconditionally eventually periodic (ZERO divergent orbits!). -/
private theorem eventually_periodic_of_finset_entry {α : Type*} (f : α → α) (S : Finset α)
    (hentry : ∀ x : α, ∃ k : ℕ, (f^[k]) x ∈ S) :
    ∀ x : α, ∃ k p : ℕ, 1 ≤ p ∧ (f^[k + p]) x = (f^[k]) x := by
  intro x
  classical
  -- Recursively pick strictly increasing return times t(0) < t(1) < ... hitting S
  let nextHit : α → ℕ := fun y => Classical.choose (hentry y)
  have hnext : ∀ y, (f^[nextHit y]) y ∈ S := fun y => Classical.choose_spec (hentry y)
  let t : ℕ → ℕ := fun n => Nat.rec (nextHit x) (fun _ prev => prev + 1 + nextHit ((f^[prev + 1]) x)) n
  have ht_mem : ∀ n, (f^[t n]) x ∈ S := by
    intro n
    induction n with
    | zero => exact hnext x
    | succ n _ =>
      change (f^[t n + 1 + nextHit ((f^[t n + 1]) x)]) x ∈ S
      rw [Nat.add_comm (t n + 1), Function.iterate_add_apply]
      exact hnext _
  have ht_strict : StrictMono t := strictMono_nat_of_lt_succ fun n => by
    change t n < t n + 1 + nextHit ((f^[t n + 1]) x)
    omega
  have hcard : S.card < (Finset.range (S.card + 1)).card := by simp
  have hmaps : ∀ i ∈ Finset.range (S.card + 1), (f^[t i]) x ∈ S := fun i _ => ht_mem i
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have htlt : t i < t j := ht_strict hlt
    refine ⟨t i, t j - t i, by omega, ?_⟩
    rw [show t i + (t j - t i) = t j by omega]
    exact heq.symm
  · have htlt : t j < t i := ht_strict hgt
    refine ⟨t j, t i - t j, by omega, ?_⟩
    rw [show t j + (t i - t j) = t i by omega]
    exact heq

/-- Bounded tail-recursive quantifier over `0 ≤ i < N`. -/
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
## §1. Golden Ratio Ring `ℤ[φ]` (`φ² = φ + 1`, `π = 2` Inert) — Pure-`ℤ` Global SOS Theorem
-/

section GoldenRatioZPhi

/-- Element `a + b · φ` of the golden-ratio real quadratic integer ring `ℤ[φ]` (`φ² = φ + 1`). -/
@[ext]
structure ZPhiInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def zphiZero : ZPhiInt := ⟨0, 0⟩
def zphiOne : ZPhiInt := ⟨1, 0⟩
def zphiPhi : ZPhiInt := ⟨0, 1⟩
def zphiAdd (z w : ZPhiInt) : ZPhiInt := ⟨z.a + w.a, z.b + w.b⟩
def zphiSub (z w : ZPhiInt) : ZPhiInt := ⟨z.a - w.a, z.b - w.b⟩
def zphiNeg (z : ZPhiInt) : ZPhiInt := ⟨-z.a, -z.b⟩
def zphiMul (z w : ZPhiInt) : ZPhiInt :=
  ⟨z.a * w.a + z.b * w.b, z.a * w.b + z.b * w.a + z.b * w.b⟩

/-- Galois conjugation `σ(a + b φ) = (a + b) - b φ` on `ℤ[φ]` (`σ(φ) = 1 - φ`). -/
def zphiConj (z : ZPhiInt) : ZPhiInt := ⟨z.a + z.b, -z.b⟩

/-- Algebraic field norm `N(a + b φ) = a² + a b - b²` on `ℤ[φ]`. -/
def zphiNorm (z : ZPhiInt) : ℤ := z.a ^ 2 + z.a * z.b - z.b ^ 2

/-- Positive-definite pure-`ℤ` quadratic Lyapunov form `Q(a, b) := (2 a + b)² + 5 b²`
(`= 2 (σ_1(α)² + σ_2(α)²)`). -/
def zphiQ (z : ZPhiInt) : ℕ :=
  ((2 * z.a + z.b) ^ 2 + 5 * z.b ^ 2).natAbs

theorem zphiQ_cast (z : ZPhiInt) :
    (zphiQ z : ℤ) = (2 * z.a + z.b) ^ 2 + 5 * z.b ^ 2 :=
  Int.natAbs_of_nonneg (by positivity)

theorem zphiNorm_mul (z w : ZPhiInt) :
    zphiNorm (zphiMul z w) = zphiNorm z * zphiNorm w := by
  unfold zphiNorm zphiMul; dsimp only; ring

theorem zphiConj_invol (z : ZPhiInt) : zphiConj (zphiConj z) = z := by
  ext <;> simp [zphiConj]

theorem zphiConj_add (z w : ZPhiInt) :
    zphiConj (zphiAdd z w) = zphiAdd (zphiConj z) (zphiConj w) := by
  ext <;> simp [zphiConj, zphiAdd] <;> ring

theorem zphiConj_mul (z w : ZPhiInt) :
    zphiConj (zphiMul z w) = zphiMul (zphiConj z) (zphiConj w) := by
  ext <;> simp [zphiConj, zphiMul] <;> ring

theorem zphiConj_Q (z : ZPhiInt) : zphiQ (zphiConj z) = zphiQ z := by
  zify; rw [zphiQ_cast, zphiQ_cast]; unfold zphiConj; dsimp only; ring

/-- Galois-invariant minimal `𝔽_4` residue shift `r ∈ {0, 1, φ, 1 - φ}` (`Q(r) ≤ 6`). -/
def zphiShift (z : ZPhiInt) : ZPhiInt :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨0, 0⟩
  else if z.a % 2 = 1 ∧ z.b % 2 = 0 then ⟨1, 0⟩
  else if z.a % 2 = 0 ∧ z.b % 2 = 1 then ⟨0, 1⟩
  else ⟨1, -1⟩

theorem zphiShift_div2 (z : ZPhiInt) :
    (zphiAdd z (zphiShift z)).a % 2 = 0 ∧ (zphiAdd z (zphiShift z)).b % 2 = 0 := by
  unfold zphiAdd zphiShift
  split_ifs <;> dsimp only <;> constructor <;> omega

theorem zphiQ_shift_le_six (z : ZPhiInt) : zphiQ (zphiShift z) ≤ 6 := by
  unfold zphiShift; split_ifs <;> decide

theorem zphiConj_shift (z : ZPhiInt) :
    zphiConj (zphiShift z) = zphiShift (zphiConj z) := by
  have ha : z.a % 2 = 0 ∨ z.a % 2 = 1 := by omega
  have hb : z.b % 2 = 0 ∨ z.b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h1 : (z.a + z.b) % 2 = 0 := by omega
    have h2 : (-z.b) % 2 = 0 := by omega
    simp [zphiShift, zphiConj, ha, hb, h1, h2]
  · have h1 : (z.a + z.b) % 2 = 1 := by omega
    have h2 : (-z.b) % 2 = 1 := by omega
    simp [zphiShift, zphiConj, ha, hb, h1, h2]
  · have h1 : (z.a + z.b) % 2 = 1 := by omega
    have h2 : (-z.b) % 2 = 0 := by omega
    simp [zphiShift, zphiConj, ha, hb, h1, h2]
  · have h1 : (z.a + z.b) % 2 = 0 := by omega
    have h2 : (-z.b) % 2 = 1 := by omega
    simp [zphiShift, zphiConj, ha, hb, h1, h2]

theorem four_mul_zphiQ_div2 {z : ZPhiInt} (ha : z.a % 2 = 0) (hb : z.b % 2 = 0) :
    4 * zphiQ ⟨z.a / 2, z.b / 2⟩ = zphiQ z := by
  zify; rw [zphiQ_cast, zphiQ_cast]; dsimp only
  have h1 : 2 * (z.a / 2) = z.a := by omega
  have h2 : 2 * (z.b / 2) = z.b := by omega
  calc 4 * ((2 * (z.a / 2) + z.b / 2) ^ 2 + 5 * (z.b / 2) ^ 2)
      = (2 * (2 * (z.a / 2)) + 2 * (z.b / 2)) ^ 2 + 5 * (2 * (z.b / 2)) ^ 2 := by ring
    _ = (2 * z.a + z.b) ^ 2 + 5 * z.b ^ 2 := by rw [h1, h2]

/-- Collatz step on `ℤ[φ]` (`π = 2` inert) with multiplier `u`. -/
def zphiStep (u z : ZPhiInt) : ZPhiInt :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨z.a / 2, z.b / 2⟩
  else
    let uz := zphiMul u z
    let w := zphiAdd uz (zphiShift uz)
    ⟨w.a / 2, w.b / 2⟩

def zphiIter (u : ZPhiInt) (k : ℕ) (z : ZPhiInt) : ZPhiInt :=
  (zphiStep u)^[k] z

/-- **Exact Galois Equivariance on `ℤ[φ]`**: `T_{σ(u)}(σ(z)) = σ(T_u(z))` for ALL `u, z : ZPhiInt`! -/
theorem zphiStep_conj (u z : ZPhiInt) :
    zphiStep (zphiConj u) (zphiConj z) = zphiConj (zphiStep u z) := by
  unfold zphiStep
  have hev : (zphiConj z).a % 2 = 0 ∧ (zphiConj z).b % 2 = 0 ↔ z.a % 2 = 0 ∧ z.b % 2 = 0 := by
    unfold zphiConj; dsimp only; omega
  by_cases h2 : z.a % 2 = 0 ∧ z.b % 2 = 0
  · have h2c := hev.mpr h2
    simp only [h2, h2c, and_self, ↓reduceIte]
    unfold zphiConj; ext <;> dsimp only <;> omega
  · have h2c : ¬ ((zphiConj z).a % 2 = 0 ∧ (zphiConj z).b % 2 = 0) := fun hc => h2 (hev.mp hc)
    simp only [h2, h2c, ↓reduceIte]
    set uz := zphiMul u z
    have hmul : zphiMul (zphiConj u) (zphiConj z) = zphiConj uz := (zphiConj_mul u z).symm
    rw [hmul, ← zphiConj_shift uz, ← zphiConj_add uz (zphiShift uz)]
    have hdiv := zphiShift_div2 uz
    set w := zphiAdd uz (zphiShift uz)
    unfold zphiConj; ext <;> dsimp only <;> omega

theorem zphiIter_conj (u : ZPhiInt) (k : ℕ) (z : ZPhiInt) :
    zphiIter (zphiConj u) k (zphiConj z) = zphiConj (zphiIter u k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    unfold zphiIter at ih ⊢
    rw [Function.iterate_succ_apply, zphiStep_conj, ih, ← Function.iterate_succ_apply]

/-- **Exact 1-Line Pure-`ℤ` SOS Identities for ALL FOUR Fundamental Units `u ∈ {±φ, ±(1 - φ)}`**:
- `11 Q(z) - 4 Q(±φ · z) = 5 (2 a - b)² + 5 b² ≥ 0`;
- `11 Q(z) - 4 Q(±(1 - φ) · z) = 5 (2 a + 3 b)² + 5 b² ≥ 0`. -/
theorem zphiQ_mul_fund_unit_sos (u z : ZPhiInt) :
    ((u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) →
      11 * (zphiQ z : ℤ) - 4 * (zphiQ (zphiMul u z) : ℤ) =
        5 * (2 * z.a - z.b) ^ 2 + 5 * z.b ^ 2) ∧
    ((u = ⟨1, -1⟩ ∨ u = ⟨-1, 1⟩) →
      11 * (zphiQ z : ℤ) - 4 * (zphiQ (zphiMul u z) : ℤ) =
        5 * (2 * z.a + 3 * z.b) ^ 2 + 5 * z.b ^ 2) := by
  constructor <;> (intro hu; rcases hu with rfl | rfl <;>
    (rw [zphiQ_cast, zphiQ_cast]; unfold zphiMul; dsimp only; ring))

/-- Pure-`ℤ` Young / Cauchy-Schwarz identity for `zphiQ`:
`52 Q(x) + 286 Q(r) - 44 Q(x + r) = 2 Q(2 x - 11 r) ≥ 0`, hence `44 Q(x + r) ≤ 52 Q(x) + 286 Q(r)`. -/
theorem zphiQ_add_young (x r : ZPhiInt) :
    44 * zphiQ (zphiAdd x r) ≤ 52 * zphiQ x + 286 * zphiQ r := by
  zify
  rw [zphiQ_cast, zphiQ_cast, zphiQ_cast]
  unfold zphiAdd; dsimp only
  nlinarith [sq_nonneg (2 * (2 * x.a + x.b) - 11 * (2 * r.a + r.b)),
             sq_nonneg (2 * x.b - 11 * r.b)]

/-- **Universal Fundamental-Unit Pure-`ℤ` Contraction Lemma on `ℤ[φ]`**:
for ALL FOUR fundamental units `u ∈ {φ, -φ, 1 - φ, φ - 1}` and EVERY `z : ZPhiInt`:
1. `16 * zphiQ (zphiStep u z) ≤ 13 * zphiQ z + 156`;
2. `53 ≤ zphiQ z → zphiQ (zphiStep u z) < zphiQ z` (strict 1-step descent);
3. `78 ≤ zphiQ z → 16 * zphiQ (zphiStep u z) ≤ 15 * zphiQ z` (`15/16`-exponential decay). -/
theorem zphiStep_fund_unit_contraction {u : ZPhiInt}
    (hu : u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, -1⟩ ∨ u = ⟨-1, 1⟩) (z : ZPhiInt) :
    16 * zphiQ (zphiStep u z) ≤ 13 * zphiQ z + 156 ∧
    (53 ≤ zphiQ z → zphiQ (zphiStep u z) < zphiQ z) ∧
    (78 ≤ zphiQ z → 16 * zphiQ (zphiStep u z) ≤ 15 * zphiQ z) := by
  have hmain : 16 * zphiQ (zphiStep u z) ≤ 13 * zphiQ z + 156 := by
    unfold zphiStep
    split_ifs with h2
    · have hdiv := four_mul_zphiQ_div2 h2.1 h2.2; omega
    · dsimp only
      set uz := zphiMul u z
      set r := zphiShift uz
      have hdiv2 := zphiShift_div2 uz
      have hdiv := four_mul_zphiQ_div2 hdiv2.1 hdiv2.2
      change 4 * zphiQ ⟨(zphiAdd uz r).a / 2, (zphiAdd uz r).b / 2⟩ = zphiQ (zphiAdd uz r) at hdiv
      have hsos : 4 * zphiQ uz ≤ 11 * zphiQ z := by
        zify
        rcases hu with rfl | rfl | rfl | rfl
        · have h := (zphiQ_mul_fund_unit_sos ⟨0, 1⟩ z).1 (Or.inl rfl)
          nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]
        · have h := (zphiQ_mul_fund_unit_sos ⟨0, -1⟩ z).1 (Or.inr rfl)
          nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]
        · have h := (zphiQ_mul_fund_unit_sos ⟨1, -1⟩ z).2 (Or.inl rfl)
          nlinarith [sq_nonneg (2 * z.a + 3 * z.b), sq_nonneg z.b]
        · have h := (zphiQ_mul_fund_unit_sos ⟨-1, 1⟩ z).2 (Or.inr rfl)
          nlinarith [sq_nonneg (2 * z.a + 3 * z.b), sq_nonneg z.b]
      have hyoung := zphiQ_add_young uz r
      have hr : zphiQ r ≤ 6 := zphiQ_shift_le_six uz
      omega
  exact ⟨hmain, fun h53 => by omega, fun h78 => by omega⟩

/-- The exact `33`-point pure-`ℤ` attractor ball `{z : ZPhiInt | zphiQ z ≤ 52}`. -/
def zphiBall52 : List ZPhiInt :=
  (List.range 11).flatMap (fun (ia : ℕ) =>
    (List.range 7).filterMap (fun (ib : ℕ) =>
      let z : ZPhiInt := ⟨(ia : ℤ) - 5, (ib : ℤ) - 3⟩
      if zphiQ z ≤ 52 then some z else none))

theorem zphiBall52_length : zphiBall52.length = 33 := rfl

private theorem zphiQ_le_52_bounds {z : ZPhiInt} (h : zphiQ z ≤ 52) :
    -5 ≤ z.a ∧ z.a ≤ 5 ∧ -3 ≤ z.b ∧ z.b ≤ 3 := by
  have hZ : (2 * z.a + z.b) ^ 2 + 5 * z.b ^ 2 ≤ 52 := by
    have hc := zphiQ_cast z; omega
  have hb_lo : -3 ≤ z.b := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have hb_hi : z.b ≤ 3 := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have h2ab_lo : -7 ≤ 2 * z.a + z.b := by nlinarith [sq_nonneg z.b]
  have h2ab_hi : 2 * z.a + z.b ≤ 7 := by nlinarith [sq_nonneg z.b]
  omega

theorem mem_zphiBall52_of_Q_le_52 {z : ZPhiInt} (h : zphiQ z ≤ 52) : z ∈ zphiBall52 := by
  have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := zphiQ_le_52_bounds h
  have ha_cast : ((z.a + 5).toNat : ℤ) = z.a + 5 := Int.toNat_of_nonneg (by omega)
  have hb_cast : ((z.b + 3).toNat : ℤ) = z.b + 3 := Int.toNat_of_nonneg (by omega)
  have ha_mem : (z.a + 5).toNat ∈ List.range 11 := List.mem_range.mpr (by omega)
  have hb_mem : (z.b + 3).toNat ∈ List.range 7 := List.mem_range.mpr (by omega)
  unfold zphiBall52
  rw [List.mem_flatMap]
  refine ⟨(z.a + 5).toNat, ha_mem, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨(z.b + 3).toNat, hb_mem, ?_⟩
  have heq : (⟨(((z.a + 5).toNat : ℤ) - 5), (((z.b + 3).toNat : ℤ) - 3)⟩ : ZPhiInt) = z := by
    ext <;> dsimp only <;> omega
  dsimp only; rw [heq]; simp only [h, ↓reduceIte]

private def checkZPhiBall52 (P : ZPhiInt → Bool) : Bool :=
  forallNat (fun ia =>
    forallNat (fun ib =>
      let z : ZPhiInt := ⟨(ia : ℤ) - 5, (ib : ℤ) - 3⟩
      if zphiQ z ≤ 52 then P z else true) 7) 11

private theorem checkZPhiBall52_sound {P : ZPhiInt → Bool} (h : checkZPhiBall52 P = true) :
    ∀ z : ZPhiInt, zphiQ z ≤ 52 → P z = true := by
  intro z h52
  have ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := zphiQ_le_52_bounds h52
  have ha_cast : ((z.a + 5).toNat : ℤ) = z.a + 5 := Int.toNat_of_nonneg (by omega)
  have hb_cast : ((z.b + 3).toNat : ℤ) = z.b + 3 := Int.toNat_of_nonneg (by omega)
  have h1 := forallNat_sound 11 h (z.a + 5).toNat (by omega)
  have h2 := forallNat_sound 7 h1 (z.b + 3).toNat (by omega)
  have heq : (⟨(((z.a + 5).toNat : ℤ) - 5), (((z.b + 3).toNat : ℤ) - 3)⟩ : ZPhiInt) = z := by
    ext <;> dsimp only <;> omega
  dsimp only at h2
  rw [heq] at h2
  simp only [h52, ↓reduceIte] at h2
  exact h2

private theorem cert_zphiBall52_neg_phi :
    checkZPhiBall52 (fun z => decide (zphiIter ⟨0, -1⟩ 6 z = zphiZero)) = true := rfl

private theorem cert_zphiBall52_pos_phi :
    checkZPhiBall52 (fun z =>
      let w := zphiIter ⟨0, 1⟩ 2 z
      decide (w = ⟨0, -1⟩ ∨ w = ⟨0, 0⟩ ∨ w = ⟨1, 1⟩ ∨ w = ⟨1, 2⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 0⟩)) = true := rfl

/-- **Theorem 1.1 (`zphi_neg_phi_and_conj_global_unique_fixed`)**:
For BOTH `u = -φ = (0, -1)` AND its Galois conjugate `u = φ - 1 = (-1, 1)`, EVERY `z : ZPhiInt`
reaches the **UNIQUE fixed point `(0, 0)`** in `≤ 16 · Nat.log 2 (zphiQ z + 1) + 31` steps, with
ZERO other cycles and ZERO divergent orbits! -/
theorem zphi_neg_phi_and_conj_global_unique_fixed (u : ZPhiInt)
    (hu : u = ⟨0, -1⟩ ∨ u = ⟨-1, 1⟩) :
    (∀ z : ZPhiInt, ∃ k ≤ 16 * Nat.log 2 (zphiQ z + 1) + 31, zphiIter u k z = zphiZero) ∧
    (∀ z : ZPhiInt, ∀ p ≥ 1, zphiIter u p z = z → z = zphiZero) := by
  have hreach_neg : ∀ z : ZPhiInt,
      ∃ k ≤ 16 * Nat.log 2 (zphiQ z + 1) + 31, zphiIter ⟨0, -1⟩ k z = zphiZero := by
    intro z
    obtain ⟨k1, hk1, hlt53⟩ := log_descent_of_decay (zphiStep ⟨0, -1⟩) zphiQ 53 78 (by decide) (by decide)
      (fun w hw _ => (zphiStep_fund_unit_contraction (Or.inr (Or.inl rfl)) w).2.1 hw)
      (fun w hw => (zphiStep_fund_unit_contraction (Or.inr (Or.inl rfl)) w).2.2 hw) z
    have h6 : zphiIter ⟨0, -1⟩ 6 ((zphiStep ⟨0, -1⟩)^[k1] z) = zphiZero :=
      of_decide_eq_true (checkZPhiBall52_sound cert_zphiBall52_neg_phi _ (by omega))
    refine ⟨6 + k1, by omega, ?_⟩
    unfold zphiIter at h6 ⊢; rw [Function.iterate_add_apply]; exact h6
  have hreach : ∀ z : ZPhiInt, ∃ k ≤ 16 * Nat.log 2 (zphiQ z + 1) + 31, zphiIter u k z = zphiZero := by
    rcases hu with rfl | rfl
    · exact hreach_neg
    · intro z
      obtain ⟨k, hk, h0⟩ := hreach_neg (zphiConj z)
      rw [zphiConj_Q] at hk
      refine ⟨k, hk, ?_⟩
      have hconj := zphiIter_conj ⟨0, -1⟩ k (zphiConj z)
      rw [zphiConj_invol, show zphiConj ⟨0, -1⟩ = ⟨-1, 1⟩ from rfl] at hconj
      rw [hconj, h0]; rfl
  have hfix0 : zphiStep u zphiZero = zphiZero := by rcases hu with rfl | rfl <;> rfl
  have hfix0_iter : ∀ m, zphiIter u m zphiZero = zphiZero := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => unfold zphiIter at ih ⊢; rw [Function.iterate_succ_apply', ih, hfix0]
  refine ⟨hreach, ?_⟩
  intro z p hp hper
  obtain ⟨k, _, hk⟩ := hreach z
  have hmul : ∀ m, zphiIter u (m * p) z = z := by
    intro m; induction m with
    | zero => simp [zphiIter]
    | succ m ih =>
      unfold zphiIter at ih hper ⊢
      rw [show (m + 1) * p = p + m * p by ring, Function.iterate_add_apply, ih, hper]
  have hmp : k ≤ k * p := Nat.le_mul_of_pos_right k (by omega)
  have hzero : zphiIter u (k * p) z = zphiZero := by
    unfold zphiIter at hk hfix0_iter ⊢
    rw [show k * p = (k * p - k) + k by omega, Function.iterate_add_apply, hk]
    exact hfix0_iter _
  exact (hmul k).symm.trans hzero

/-- **Theorem 1.2 (`zphi_pos_phi_and_conj_global_five_cycles`)**:
Exact Galois-conjugate global `5`-cycle classification for `u = +φ = (0, 1)` and `u = 1 - φ = (1, -1)`:
1. For `u = +φ`: EVERY `z : ZPhiInt` enters `{ (0,-1), (0,0), (1,1), (1,2) } ∪ { (0,1) ↔ (1,0) }`
   within `≤ 16 · Nat.log 2 (zphiQ z + 1) + 27` steps (`4` fixed points + minimal `2`-cycle);
2. For `u = 1 - φ`: EVERY `z : ZPhiInt` enters the exact Galois-conjugate attractor
   `{ (-1,1), (0,0), (2,-1), (3,-2) } ∪ { (1,-1) ↔ (1,0) }` within `≤ 16 · Nat.log 2 (zphiQ z + 1) + 27` steps! -/
theorem zphi_pos_phi_and_conj_global_five_cycles :
    (∀ z : ZPhiInt, ∃ k ≤ 16 * Nat.log 2 (zphiQ z + 1) + 27,
      let w := zphiIter ⟨0, 1⟩ k z
      w = ⟨0, -1⟩ ∨ w = ⟨0, 0⟩ ∨ w = ⟨1, 1⟩ ∨ w = ⟨1, 2⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 0⟩) ∧
    (zphiStep ⟨0, 1⟩ ⟨0, -1⟩ = ⟨0, -1⟩ ∧ zphiStep ⟨0, 1⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧
      zphiStep ⟨0, 1⟩ ⟨1, 1⟩ = ⟨1, 1⟩ ∧ zphiStep ⟨0, 1⟩ ⟨1, 2⟩ = ⟨1, 2⟩ ∧
      zphiStep ⟨0, 1⟩ ⟨0, 1⟩ = ⟨1, 0⟩ ∧ zphiStep ⟨0, 1⟩ ⟨1, 0⟩ = ⟨0, 1⟩) ∧
    (∀ z : ZPhiInt, ∃ k ≤ 16 * Nat.log 2 (zphiQ z + 1) + 27,
      let w := zphiIter ⟨1, -1⟩ k z
      w = ⟨-1, 1⟩ ∨ w = ⟨0, 0⟩ ∨ w = ⟨2, -1⟩ ∨ w = ⟨3, -2⟩ ∨ w = ⟨1, -1⟩ ∨ w = ⟨1, 0⟩) ∧
    (zphiStep ⟨1, -1⟩ ⟨-1, 1⟩ = ⟨-1, 1⟩ ∧ zphiStep ⟨1, -1⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧
      zphiStep ⟨1, -1⟩ ⟨2, -1⟩ = ⟨2, -1⟩ ∧ zphiStep ⟨1, -1⟩ ⟨3, -2⟩ = ⟨3, -2⟩ ∧
      zphiStep ⟨1, -1⟩ ⟨1, -1⟩ = ⟨1, 0⟩ ∧ zphiStep ⟨1, -1⟩ ⟨1, 0⟩ = ⟨1, -1⟩) := by
  have hpos : ∀ z : ZPhiInt, ∃ k ≤ 16 * Nat.log 2 (zphiQ z + 1) + 27,
      let w := zphiIter ⟨0, 1⟩ k z
      w = ⟨0, -1⟩ ∨ w = ⟨0, 0⟩ ∨ w = ⟨1, 1⟩ ∨ w = ⟨1, 2⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 0⟩ := by
    intro z
    obtain ⟨k1, hk1, hlt53⟩ := log_descent_of_decay (zphiStep ⟨0, 1⟩) zphiQ 53 78 (by decide) (by decide)
      (fun w hw _ => (zphiStep_fund_unit_contraction (Or.inl rfl) w).2.1 hw)
      (fun w hw => (zphiStep_fund_unit_contraction (Or.inl rfl) w).2.2 hw) z
    have h2 := of_decide_eq_true (checkZPhiBall52_sound cert_zphiBall52_pos_phi
      ((zphiStep ⟨0, 1⟩)^[k1] z) (by omega))
    refine ⟨2 + k1, by omega, ?_⟩
    unfold zphiIter at h2 ⊢; rw [Function.iterate_add_apply]; exact h2
  refine ⟨hpos, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  intro z
  obtain ⟨k, hk, hw⟩ := hpos (zphiConj z)
  rw [zphiConj_Q] at hk
  refine ⟨k, hk, ?_⟩
  have hconj := zphiIter_conj ⟨0, 1⟩ k (zphiConj z)
  rw [zphiConj_invol, show zphiConj ⟨0, 1⟩ = ⟨1, -1⟩ from rfl] at hconj
  rw [hconj]
  rcases hw with h | h | h | h | h | h <;> rw [h] <;> decide

/-- Exact `7`-point ball `{z : ZPhiInt | zphiQ z ≤ 6}` for units `u = ±1`. -/
def zphiBall6 : List ZPhiInt :=
  [⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨1, 0⟩]

theorem zphiBall6_length : zphiBall6.length = 7 := rfl

theorem mem_zphiBall6_of_Q_le_six {z : ZPhiInt} (h : zphiQ z ≤ 6) : z ∈ zphiBall6 := by
  have hZ : (2 * z.a + z.b) ^ 2 + 5 * z.b ^ 2 ≤ 6 := by have hc := zphiQ_cast z; omega
  have hb_lo : -1 ≤ z.b := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have hb_hi : z.b ≤ 1 := by nlinarith [sq_nonneg (2 * z.a + z.b)]
  have h2ab_lo : -2 ≤ 2 * z.a + z.b := by nlinarith [sq_nonneg z.b]
  have h2ab_hi : 2 * z.a + z.b ≤ 2 := by nlinarith [sq_nonneg z.b]
  have ha_lo : -1 ≤ z.a := by omega
  have ha_hi : z.a ≤ 1 := by omega
  rcases z with ⟨a, b⟩; dsimp only at *
  interval_cases b <;> interval_cases a <;> first | omega | decide

private theorem zphiQ_add_le_two (x r : ZPhiInt) :
    zphiQ (zphiAdd x r) ≤ 2 * zphiQ x + 2 * zphiQ r := by
  zify; rw [zphiQ_cast, zphiQ_cast, zphiQ_cast]; unfold zphiAdd; dsimp only
  nlinarith [sq_nonneg ((2 * x.a + x.b) - (2 * r.a + r.b)), sq_nonneg (x.b - r.b)]

theorem zphiStep_unit_pm1_norm_lt {u : ZPhiInt} (hu : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) (z : ZPhiInt)
    (h7 : 7 ≤ zphiQ z) : zphiQ (zphiStep u z) < zphiQ z := by
  unfold zphiStep
  split_ifs with h2
  · have hdiv := four_mul_zphiQ_div2 h2.1 h2.2; omega
  · dsimp only
    set uz := zphiMul u z
    set r := zphiShift uz
    have hdiv2 := zphiShift_div2 uz
    have hdiv := four_mul_zphiQ_div2 hdiv2.1 hdiv2.2
    change 4 * zphiQ ⟨(zphiAdd uz r).a / 2, (zphiAdd uz r).b / 2⟩ = zphiQ (zphiAdd uz r) at hdiv
    have huz : zphiQ uz = zphiQ z := by
      zify; rw [zphiQ_cast, zphiQ_cast]
      rcases hu with rfl | rfl <;> (dsimp only [uz, zphiMul]; ring)
    have hle := zphiQ_add_le_two uz r
    have hr : zphiQ r ≤ 6 := zphiQ_shift_le_six uz
    omega

private theorem zphiBall6_minus1 :
    zphiBall6.all (fun z => decide (zphiIter ⟨-1, 0⟩ 2 z = zphiZero)) = true := rfl

private theorem zphiBall6_plus1 :
    zphiBall6.all (fun z =>
      let w := zphiIter ⟨1, 0⟩ 1 z
      decide (w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, -1⟩)) = true := rfl

/-- **Theorem 1.3 (`zphi_units_pm1_global_classification`)**:
Units `u = ±1` on `ℤ[φ]` contract for ALL `Q ≥ 7` onto the exact `7`-point ball `{Q ≤ 6}`:
- `u = -1`: EVERY `z : ZPhiInt` reaches the UNIQUE fixed point `(0, 0)`;
- `u = +1`: EVERY `z : ZPhiInt` reaches one of the four fixed points `{(0, 0), (1, 0), (0, 1), (1, -1)}`. -/
theorem zphi_units_pm1_global_classification :
    (∀ z : ZPhiInt, ∃ k, zphiIter ⟨-1, 0⟩ k z = zphiZero) ∧
    (∀ z : ZPhiInt, ∃ k,
      let w := zphiIter ⟨1, 0⟩ k z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, -1⟩) ∧
    (zphiStep ⟨1, 0⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧ zphiStep ⟨1, 0⟩ ⟨1, 0⟩ = ⟨1, 0⟩ ∧
      zphiStep ⟨1, 0⟩ ⟨0, 1⟩ = ⟨0, 1⟩ ∧ zphiStep ⟨1, 0⟩ ⟨1, -1⟩ = ⟨1, -1⟩) := by
  have hdesc : ∀ u, (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) → ∀ n z, zphiQ z ≤ n →
      ∃ k, zphiQ (zphiIter u k z) ≤ 6 := by
    intro u hu n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hzn
      by_cases h6 : zphiQ z ≤ 6
      · exact ⟨0, h6⟩
      · have hlt := zphiStep_unit_pm1_norm_lt hu z (by omega)
        obtain ⟨k, hk⟩ := ih (zphiQ (zphiStep u z)) (by omega) (zphiStep u z) (le_refl _)
        exact ⟨k + 1, by unfold zphiIter at hk ⊢; rw [Function.iterate_succ_apply]; exact hk⟩
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨-1, 0⟩ (Or.inr rfl) (zphiQ z) z (le_refl _)
    have h2 := of_decide_eq_true (List.all_eq_true.mp zphiBall6_minus1 _ (mem_zphiBall6_of_Q_le_six hk1))
    exact ⟨2 + k1, by unfold zphiIter at h2 ⊢; rw [Function.iterate_add_apply]; exact h2⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨1, 0⟩ (Or.inl rfl) (zphiQ z) z (le_refl _)
    have h1 := of_decide_eq_true (List.all_eq_true.mp zphiBall6_plus1 _ (mem_zphiBall6_of_Q_le_six hk1))
    exact ⟨1 + k1, by unfold zphiIter at h1 ⊢; rw [Function.iterate_add_apply]; exact h1⟩

end GoldenRatioZPhi

/-!
## §2. Real Quadratic `ℤ[√3]` (`ZSqrt3Int`) — Pure-`ℤ` Hyperbolic `1D` Escape Manifold Theorem
-/

section RealQuadraticZSqrt3

/-- Element `a + b · √3` of the real quadratic ring `ℤ[√3]`. -/
@[ext]
structure ZSqrt3Int where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def z3Zero : ZSqrt3Int := ⟨0, 0⟩
def z3One : ZSqrt3Int := ⟨1, 0⟩
def z3Tau : ZSqrt3Int := ⟨0, 1⟩
def z3Add (z w : ZSqrt3Int) : ZSqrt3Int := ⟨z.a + w.a, z.b + w.b⟩
def z3Sub (z w : ZSqrt3Int) : ZSqrt3Int := ⟨z.a - w.a, z.b - w.b⟩
def z3Neg (z : ZSqrt3Int) : ZSqrt3Int := ⟨-z.a, -z.b⟩
def z3Mul (z w : ZSqrt3Int) : ZSqrt3Int := ⟨z.a * w.a + 3 * z.b * w.b, z.a * w.b + z.b * w.a⟩
def z3Scale (c : ℤ) (z : ZSqrt3Int) : ZSqrt3Int := ⟨c * z.a, c * z.b⟩

def z3Pow (u : ZSqrt3Int) : ℕ → ZSqrt3Int
  | 0 => z3One
  | k + 1 => z3Mul u (z3Pow u k)

/-- Field norm `N(a + b √3) = a² - 3 b²` on `ℤ[√3]`. -/
def z3Norm (z : ZSqrt3Int) : ℤ := z.a ^ 2 - 3 * z.b ^ 2

/-- Positive-definite quadratic form `Q_3(a + b √3) = a² + 3 b²` on `ℤ[√3]`. -/
def z3Q (z : ZSqrt3Int) : ℕ := (z.a ^ 2 + 3 * z.b ^ 2).natAbs

theorem z3Q_cast (z : ZSqrt3Int) : (z3Q z : ℤ) = z.a ^ 2 + 3 * z.b ^ 2 :=
  Int.natAbs_of_nonneg (by positivity)

theorem z3Norm_mul (z w : ZSqrt3Int) : z3Norm (z3Mul z w) = z3Norm z * z3Norm w := by
  unfold z3Norm z3Mul; dsimp only; ring

theorem z3Mul_comm (z w : ZSqrt3Int) : z3Mul z w = z3Mul w z := by
  ext <;> simp [z3Mul] <;> ring

theorem z3Mul_assoc (x y z : ZSqrt3Int) : z3Mul (z3Mul x y) z = z3Mul x (z3Mul y z) := by
  ext <;> simp [z3Mul] <;> ring

/-- Mod-`(2)` Collatz step on `ℤ[√3]` with reps `{0, 1, √3, 1 + √3}` and multiplier `u`. -/
def z3Step (u z : ZSqrt3Int) : ZSqrt3Int :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨z.a / 2, z.b / 2⟩
  else
    let uz := z3Mul u z
    ⟨(uz.a + uz.a % 2) / 2, (uz.b + uz.b % 2) / 2⟩

def z3Iter (u : ZSqrt3Int) (k : ℕ) (z : ZSqrt3Int) : ZSqrt3Int :=
  (z3Step u)^[k] z

/-! ### 2A. Units `u = ±1` Global Classification on `ℤ[√3]` (`Q_3 ≥ 5`, Exact `11`-Pt Ball `{Q_3 ≤ 4}`) -/

private theorem four_mul_z3Q_div2 {z : ZSqrt3Int} (ha : z.a % 2 = 0) (hb : z.b % 2 = 0) :
    4 * z3Q ⟨z.a / 2, z.b / 2⟩ = z3Q z := by
  zify; rw [z3Q_cast, z3Q_cast]; dsimp only
  have h1 : 2 * (z.a / 2) = z.a := by omega
  have h2 : 2 * (z.b / 2) = z.b := by omega
  calc 4 * ((z.a / 2) ^ 2 + 3 * (z.b / 2) ^ 2)
      = (2 * (z.a / 2)) ^ 2 + 3 * (2 * (z.b / 2)) ^ 2 := by ring
    _ = z.a ^ 2 + 3 * z.b ^ 2 := by rw [h1, h2]

theorem z3Step_unit_pm1_norm_lt {u : ZSqrt3Int} (hu : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) (z : ZSqrt3Int)
    (h5 : 5 ≤ z3Q z) : z3Q (z3Step u z) < z3Q z := by
  unfold z3Step
  split_ifs with h2
  · have hdiv := four_mul_z3Q_div2 h2.1 h2.2; omega
  · dsimp only
    set uz := z3Mul u z
    set r : ZSqrt3Int := ⟨uz.a % 2, uz.b % 2⟩
    have ha2 : (z3Add uz r).a % 2 = 0 := by unfold z3Add; dsimp only [r]; omega
    have hb2 : (z3Add uz r).b % 2 = 0 := by unfold z3Add; dsimp only [r]; omega
    have hdiv := four_mul_z3Q_div2 ha2 hb2
    have huz : z3Q uz = z3Q z := by
      zify; rw [z3Q_cast, z3Q_cast]
      rcases hu with rfl | rfl <;> (dsimp only [uz, z3Mul]; ring)
    have hr : z3Q r ≤ 4 := by
      have ha : uz.a % 2 = 0 ∨ uz.a % 2 = 1 := by omega
      have hb : uz.b % 2 = 0 ∨ uz.b % 2 = 1 := by omega
      have hrc : (z3Q r : ℤ) = (uz.a % 2) ^ 2 + 3 * (uz.b % 2) ^ 2 := z3Q_cast r
      rcases ha with h | h <;> rcases hb with k | k <;> (rw [h, k] at hrc; norm_num at hrc; omega)
    have hle : z3Q (z3Add uz r) ≤ 2 * z3Q uz + 2 * z3Q r := by
      zify; rw [z3Q_cast, z3Q_cast, z3Q_cast]; unfold z3Add; dsimp only
      nlinarith [sq_nonneg (uz.a - r.a), sq_nonneg (uz.b - r.b)]
    change z3Q ⟨(z3Add uz r).a / 2, (z3Add uz r).b / 2⟩ < z3Q z
    omega

/-- The exact `11`-point ball `{z : ZSqrt3Int | z3Q z ≤ 4}`. -/
def z3Ball4 : List ZSqrt3Int :=
  [⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩]

theorem z3Ball4_length : z3Ball4.length = 11 := rfl

theorem mem_z3Ball4_of_Q_le_four {z : ZSqrt3Int} (h : z3Q z ≤ 4) : z ∈ z3Ball4 := by
  have hZ : z.a ^ 2 + 3 * z.b ^ 2 ≤ 4 := by have hc := z3Q_cast z; omega
  have hb_lo : -1 ≤ z.b := by nlinarith [sq_nonneg z.a]
  have hb_hi : z.b ≤ 1 := by nlinarith [sq_nonneg z.a]
  have ha_lo : -2 ≤ z.a := by nlinarith [sq_nonneg z.b]
  have ha_hi : z.a ≤ 2 := by nlinarith [sq_nonneg z.b]
  rcases z with ⟨a, b⟩; dsimp only at *
  interval_cases b <;> interval_cases a <;> first | omega | decide

private theorem z3Ball4_minus1 :
    z3Ball4.all (fun z => decide (z3Iter ⟨-1, 0⟩ 3 z = z3Zero)) = true := rfl

private theorem z3Ball4_plus1 :
    z3Ball4.all (fun z =>
      let w := z3Iter ⟨1, 0⟩ 2 z
      decide (w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 1⟩)) = true := rfl

/-- **Theorem 2.1 (`z3_units_pm1_global_classification`)**:
Units `u = ±1` on `ℤ[√3]` contract for ALL `Q_3 ≥ 5` onto the `11`-pt ball `{Q_3 ≤ 4}`:
- `u = -1`: EVERY `z : ZSqrt3Int` reaches the UNIQUE fixed point `(0, 0)`;
- `u = +1`: EVERY `z : ZSqrt3Int` reaches one of the four fixed points `{(0, 0), (1, 0), (0, 1), (1, 1)}`. -/
theorem z3_units_pm1_global_classification :
    (∀ z : ZSqrt3Int, ∃ k, z3Iter ⟨-1, 0⟩ k z = z3Zero) ∧
    (∀ z : ZSqrt3Int, ∃ k,
      let w := z3Iter ⟨1, 0⟩ k z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 1⟩) ∧
    (z3Step ⟨1, 0⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧ z3Step ⟨1, 0⟩ ⟨1, 0⟩ = ⟨1, 0⟩ ∧
      z3Step ⟨1, 0⟩ ⟨0, 1⟩ = ⟨0, 1⟩ ∧ z3Step ⟨1, 0⟩ ⟨1, 1⟩ = ⟨1, 1⟩) := by
  have hdesc : ∀ u, (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) → ∀ n z, z3Q z ≤ n →
      ∃ k, z3Q (z3Iter u k z) ≤ 4 := by
    intro u hu n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hzn
      by_cases h4 : z3Q z ≤ 4
      · exact ⟨0, h4⟩
      · have hlt := z3Step_unit_pm1_norm_lt hu z (by omega)
        obtain ⟨k, hk⟩ := ih (z3Q (z3Step u z)) (by omega) (z3Step u z) (le_refl _)
        exact ⟨k + 1, by unfold z3Iter at hk ⊢; rw [Function.iterate_succ_apply]; exact hk⟩
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨-1, 0⟩ (Or.inr rfl) (z3Q z) z (le_refl _)
    have h3 := of_decide_eq_true (List.all_eq_true.mp z3Ball4_minus1 _ (mem_z3Ball4_of_Q_le_four hk1))
    exact ⟨3 + k1, by unfold z3Iter at h3 ⊢; rw [Function.iterate_add_apply]; exact h3⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨1, 0⟩ (Or.inl rfl) (z3Q z) z (le_refl _)
    have h2 := of_decide_eq_true (List.all_eq_true.mp z3Ball4_plus1 _ (mem_z3Ball4_of_Q_le_four hk1))
    exact ⟨2 + k1, by unfold z3Iter at h2 ⊢; rw [Function.iterate_add_apply]; exact h2⟩

/-! ### 2B. Pure-`ℤ` Ordered-Ring Cones `z3Nonneg2` (`σ_2 ≥ 0`) & `z3Nonneg1` (`σ_1 ≥ 0`) and Exact Hyperbolic Strips -/

/-- Exact pure-`ℤ` predicate encoding `σ_2(u) = u.a - u.b · √3 ≥ 0` on `ℤ[√3]`. -/
def z3Nonneg2 (u : ZSqrt3Int) : Prop :=
  (0 ≤ u.a ∧ (u.b ≤ 0 ∨ 3 * u.b ^ 2 ≤ u.a ^ 2)) ∨
  (u.a < 0 ∧ u.b < 0 ∧ u.a ^ 2 ≤ 3 * u.b ^ 2)

/-- Exact pure-`ℤ` predicate encoding `σ_1(u) = u.a + u.b · √3 ≥ 0` on `ℤ[√3]`. -/
def z3Nonneg1 (u : ZSqrt3Int) : Prop :=
  z3Nonneg2 ⟨u.a, -u.b⟩

/-- Exact pure-`ℤ` characterization of the hyperbolic boundary strip `|a - b √3| ≤ 1` (`u = 2 + √3`). -/
def z3StripPlus (z : ZSqrt3Int) : Prop :=
  (z.a = 0 ∧ z.b = 0) ∨
  (0 ≤ z.a * z.b ∧ (z.a ^ 2 - 3 * z.b ^ 2) ^ 2 + 1 ≤ 2 * (z.a ^ 2 + 3 * z.b ^ 2))

/-- Exact pure-`ℤ` characterization of the hyperbolic boundary strip `|a + b √3| ≤ 1 + 1/√3` (`u = 2 - √3`). -/
def z3StripMinus (z : ZSqrt3Int) : Prop :=
  3 * z.a ^ 2 + 9 * z.b ^ 2 ≤ 4 ∨
  (3 * z.a * z.b ≤ 1 ∧ (3 * z.a ^ 2 + 9 * z.b ^ 2 - 4) ^ 2 ≤ 12 * (1 - 3 * z.a * z.b) ^ 2)

theorem z3Nonneg2_scale_pos {c : ℤ} (hc : 0 < c) {u : ZSqrt3Int} :
    z3Nonneg2 (z3Scale c u) ↔ z3Nonneg2 u := by
  rcases u with ⟨a, b⟩
  unfold z3Nonneg2 z3Scale; dsimp only
  have hc2 : 0 < c ^ 2 := by positivity
  constructor
  · rintro (⟨hca, hcb | hsq⟩ | ⟨hca, hcb, hsq⟩)
    · left; exact ⟨by nlinarith, Or.inl (by nlinarith)⟩
    · left; refine ⟨by nlinarith, Or.inr ?_⟩
      have : c ^ 2 * (3 * b ^ 2) ≤ c ^ 2 * a ^ 2 := by linarith
      nlinarith
    · right; refine ⟨by nlinarith, by nlinarith, ?_⟩
      have : c ^ 2 * a ^ 2 ≤ c ^ 2 * (3 * b ^ 2) := by linarith
      nlinarith
  · rintro (⟨ha, hb | hsq⟩ | ⟨ha, hb, hsq⟩)
    · left; exact ⟨by nlinarith, Or.inl (by nlinarith)⟩
    · left; exact ⟨by nlinarith, Or.inr (by nlinarith)⟩
    · right; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem z3Nonneg1_scale_pos {c : ℤ} (hc : 0 < c) {u : ZSqrt3Int} :
    z3Nonneg1 (z3Scale c u) ↔ z3Nonneg1 u := by
  unfold z3Nonneg1
  have : (⟨(z3Scale c u).a, -(z3Scale c u).b⟩ : ZSqrt3Int) = z3Scale c ⟨u.a, -u.b⟩ := by
    ext <;> simp [z3Scale]
  rw [this]; exact z3Nonneg2_scale_pos hc

private theorem add_nonneg_of_sq_le {x y : ℤ} (hx : 0 ≤ x) (hsq : y ^ 2 ≤ x ^ 2) : 0 ≤ x + y := by
  by_contra h; nlinarith

private theorem add_nonpos_of_sq_le {x y : ℤ} (hx : x ≤ 0) (hsq : y ^ 2 ≤ x ^ 2) : x + y ≤ 0 := by
  by_contra h; nlinarith

private theorem z3Nonneg2_add_aux {a b c d : ℤ}
    (h1 : 0 ≤ a ∧ 0 < b ∧ 3 * b ^ 2 ≤ a ^ 2)
    (h2 : c < 0 ∧ d < 0 ∧ c ^ 2 ≤ 3 * d ^ 2) :
    z3Nonneg2 ⟨a + c, b + d⟩ := by
  rcases h1 with ⟨ha0, hbpos, hba⟩
  rcases h2 with ⟨hcneg, hdneg, hcd⟩
  unfold z3Nonneg2; dsimp only
  have hapos : 0 < a := by nlinarith
  have hbc_ad : a * d ≤ b * c := by
    have hprod : (b * c) ^ 2 ≤ (a * d) ^ 2 := by
      have : 3 * (b * c) ^ 2 ≤ 3 * (a * d) ^ 2 := by
        calc 3 * (b * c) ^ 2 = (3 * b ^ 2) * c ^ 2 := by ring
          _ ≤ a ^ 2 * (3 * d ^ 2) := mul_le_mul hba hcd (sq_nonneg c) (sq_nonneg a)
          _ = 3 * (a * d) ^ 2 := by ring
      linarith
    have hbc_neg : b * c < 0 := mul_neg_of_pos_of_neg hbpos hcneg
    have had_neg : a * d < 0 := mul_neg_of_pos_of_neg hapos hdneg
    nlinarith
  by_cases hac : 0 ≤ a + c
  · left; refine ⟨hac, ?_⟩
    by_cases hbd : b + d ≤ 0
    · exact Or.inl hbd
    · right
      have hbd_pos : 0 < b + d := by omega
      have hlin : a * (b + d) ≤ b * (a + c) := by linarith
      have hpos1 : 0 ≤ a * (b + d) := by nlinarith
      have hsq : (a * (b + d)) ^ 2 ≤ (b * (a + c)) ^ 2 := by nlinarith
      have h3 : a ^ 2 * (3 * (b + d) ^ 2) ≤ a ^ 2 * (a + c) ^ 2 := by
        calc a ^ 2 * (3 * (b + d) ^ 2) = 3 * (a * (b + d)) ^ 2 := by ring
          _ ≤ 3 * (b * (a + c)) ^ 2 := by linarith
          _ = (3 * b ^ 2) * (a + c) ^ 2 := by ring
          _ ≤ a ^ 2 * (a + c) ^ 2 := mul_le_mul_of_nonneg_right hba (sq_nonneg _)
      nlinarith [sq_pos_of_pos hapos]
  · right
    have hac_neg : a + c < 0 := by omega
    have hbd_neg : b + d < 0 := by
      by_contra hge
      have hbd0 : 0 ≤ b + d := by omega
      have hdb : 3 * d ^ 2 ≤ 3 * b ^ 2 := by nlinarith
      have hsq : c ^ 2 ≤ a ^ 2 := by linarith
      nlinarith
    refine ⟨hac_neg, hbd_neg, ?_⟩
    have hlin : d * (a + c) ≤ c * (b + d) := by linarith
    have hd_pos : 0 < d * (a + c) := mul_pos_of_neg_of_neg hdneg hac_neg
    have hsq : (d * (a + c)) ^ 2 ≤ (c * (b + d)) ^ 2 := by nlinarith
    have h3 : d ^ 2 * (a + c) ^ 2 ≤ d ^ 2 * (3 * (b + d) ^ 2) := by
      calc d ^ 2 * (a + c) ^ 2 = (d * (a + c)) ^ 2 := by ring
        _ ≤ (c * (b + d)) ^ 2 := hsq
        _ = c ^ 2 * (b + d) ^ 2 := by ring
        _ ≤ (3 * d ^ 2) * (b + d) ^ 2 := mul_le_mul_of_nonneg_right hcd (sq_nonneg _)
        _ = d ^ 2 * (3 * (b + d) ^ 2) := by ring
    nlinarith [sq_pos_of_neg hdneg]

theorem z3Nonneg2_add {u v : ZSqrt3Int} (hu : z3Nonneg2 u) (hv : z3Nonneg2 v) :
    z3Nonneg2 (z3Add u v) := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  unfold z3Add; dsimp only
  have split3 : ∀ x y : ℤ, z3Nonneg2 ⟨x, y⟩ →
      (0 ≤ x ∧ y ≤ 0) ∨ (0 ≤ x ∧ 0 < y ∧ 3 * y ^ 2 ≤ x ^ 2) ∨ (x < 0 ∧ y < 0 ∧ x ^ 2 ≤ 3 * y ^ 2) := by
    intro x y h
    rcases h with ⟨hx, hy | hsq⟩ | h3
    · exact Or.inl ⟨hx, hy⟩
    · by_cases hy0 : y ≤ 0
      · exact Or.inl ⟨hx, hy0⟩
      · exact Or.inr (Or.inl ⟨hx, by omega, hsq⟩)
    · exact Or.inr (Or.inr h3)
  have hu3 := split3 a b hu
  have hv3 := split3 c d hv
  rcases hu3 with ⟨ha, hb⟩ | h2a | h3a
  · unfold z3Nonneg2; dsimp only
    rcases hv3 with ⟨hc, hd⟩ | ⟨hc, hd, hsq⟩ | ⟨hc, hd, hsq⟩
    · left; exact ⟨by omega, Or.inl (by omega)⟩
    · left; refine ⟨by omega, ?_⟩
      by_cases hbd : b + d ≤ 0
      · exact Or.inl hbd
      · right; nlinarith
    · by_cases hac : 0 ≤ a + c
      · left; exact ⟨hac, Or.inl (by omega)⟩
      · right; refine ⟨by omega, by omega, ?_⟩; nlinarith
  · rcases hv3 with ⟨hc, hd⟩ | ⟨hc, hd, hsq⟩ | h3b
    · unfold z3Nonneg2; dsimp only
      rcases h2a with ⟨ha, hb, hsq1⟩
      left; refine ⟨by omega, ?_⟩
      by_cases hbd : b + d ≤ 0
      · exact Or.inl hbd
      · right; nlinarith
    · unfold z3Nonneg2; dsimp only
      rcases h2a with ⟨ha, hb, hsq1⟩
      left; refine ⟨by omega, Or.inr ?_⟩
      have hcross : 3 * (b * d) ≤ a * c := by
        have hsq' : (3 * b * d) ^ 2 ≤ (a * c) ^ 2 := by
          calc (3 * b * d) ^ 2 = (3 * b ^ 2) * (3 * d ^ 2) := by ring
            _ ≤ a ^ 2 * c ^ 2 := mul_le_mul hsq1 hsq (by positivity) (sq_nonneg a)
            _ = (a * c) ^ 2 := by ring
        have hac0 : 0 ≤ a * c := mul_nonneg ha hc
        have hbd0 : 0 ≤ 3 * b * d := by nlinarith
        nlinarith
      nlinarith
    · exact z3Nonneg2_add_aux h2a h3b
  · rcases hv3 with ⟨hc, hd⟩ | h2b | ⟨hc, hd, hsq⟩
    · unfold z3Nonneg2; dsimp only
      rcases h3a with ⟨ha, hb, hsq1⟩
      by_cases hac : 0 ≤ a + c
      · left; exact ⟨hac, Or.inl (by omega)⟩
      · right; refine ⟨by omega, by omega, ?_⟩; nlinarith
    · rw [add_comm a c, add_comm b d]; exact z3Nonneg2_add_aux h2b h3a
    · unfold z3Nonneg2; dsimp only
      rcases h3a with ⟨ha, hb, hsq1⟩
      right; refine ⟨by omega, by omega, ?_⟩
      have hcross : a * c ≤ 3 * (b * d) := by
        have hsq' : (a * c) ^ 2 ≤ (3 * b * d) ^ 2 := by
          calc (a * c) ^ 2 = a ^ 2 * c ^ 2 := by ring
            _ ≤ (3 * b ^ 2) * (3 * d ^ 2) := mul_le_mul hsq1 hsq (sq_nonneg c) (by positivity)
            _ = (3 * b * d) ^ 2 := by ring
        have hac_pos : 0 < a * c := mul_pos_of_neg_of_neg ha hc
        have hbd_pos : 0 < b * d := mul_pos_of_neg_of_neg hb hd
        nlinarith
      nlinarith

theorem z3Nonneg2_mul {u v : ZSqrt3Int} (hu : z3Nonneg2 u) (hv : z3Nonneg2 v) :
    z3Nonneg2 (z3Mul u v) := by
  have haux : ∀ a b c d : ℤ,
      ((0 ≤ a ∧ b ≤ 0) ∨ (0 ≤ a ∧ 0 < b ∧ 3 * b ^ 2 ≤ a ^ 2) ∨ (a < 0 ∧ b < 0 ∧ a ^ 2 ≤ 3 * b ^ 2)) →
      ((0 ≤ c ∧ d ≤ 0) ∨ (0 ≤ c ∧ 0 < d ∧ 3 * d ^ 2 ≤ c ^ 2) ∨ (c < 0 ∧ d < 0 ∧ c ^ 2 ≤ 3 * d ^ 2)) →
      z3Nonneg2 ⟨a * c + 3 * b * d, a * d + b * c⟩ := by
    intro a b c d h1 h2
    unfold z3Nonneg2; dsimp only
    have hnorm : (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 =
        (a ^ 2 - 3 * b ^ 2) * (c ^ 2 - 3 * d ^ 2) := by ring
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb, hba⟩ | ⟨ha, hb, hab⟩
    · rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd, hdc⟩ | ⟨hc, hd, hcd⟩
      · left; exact ⟨by nlinarith, Or.inl (by nlinarith)⟩
      · by_cases hns : 3 * b ^ 2 ≤ a ^ 2
        · have hge : 0 ≤ (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 := by
            rw [hnorm]; exact mul_nonneg (by linarith) (by linarith)
          have hpos : 0 ≤ a * c + 3 * b * d := by
            have hsq : (3 * b * d) ^ 2 ≤ (a * c) ^ 2 := by
              calc (3 * b * d) ^ 2 = (3 * b ^ 2) * (3 * d ^ 2) := by ring
                _ ≤ a ^ 2 * c ^ 2 := mul_le_mul hns hdc (by positivity) (sq_nonneg a)
                _ = (a * c) ^ 2 := by ring
            exact add_nonneg_of_sq_le (mul_nonneg ha hc) hsq
          left; exact ⟨hpos, Or.inr (by linarith)⟩
        · have hle : (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 ≤ 0 := by
            rw [hnorm]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          have hneg : a * d + b * c ≤ 0 := by
            have hsq : (a * d) ^ 2 ≤ (b * c) ^ 2 := by
              have : 3 * (a * d) ^ 2 ≤ 3 * (b * c) ^ 2 := by
                calc 3 * (a * d) ^ 2 = a ^ 2 * (3 * d ^ 2) := by ring
                  _ ≤ (3 * b ^ 2) * c ^ 2 := mul_le_mul (by linarith) hdc (by positivity) (by positivity)
                  _ = 3 * (b * c) ^ 2 := by ring
              linarith
            rw [add_comm]
            exact add_nonpos_of_sq_le (mul_nonpos_of_nonpos_of_nonneg hb hc) hsq
          by_cases hp : 0 ≤ a * c + 3 * b * d
          · left; exact ⟨hp, Or.inl hneg⟩
          · right; exact ⟨by omega, by nlinarith, by linarith⟩
      · by_cases hns : 3 * b ^ 2 ≤ a ^ 2
        · have hbc_ad : a * d + b * c ≤ 0 := by
            have hsq : (b * c) ^ 2 ≤ (a * d) ^ 2 := by
              have : 3 * (b * c) ^ 2 ≤ 3 * (a * d) ^ 2 := by
                calc 3 * (b * c) ^ 2 = (3 * b ^ 2) * c ^ 2 := by ring
                  _ ≤ a ^ 2 * (3 * d ^ 2) := mul_le_mul hns hcd (sq_nonneg c) (sq_nonneg a)
                  _ = 3 * (a * d) ^ 2 := by ring
              linarith
            exact add_nonpos_of_sq_le (mul_nonpos_of_nonneg_of_nonpos ha (le_of_lt hd)) hsq
          have hle : (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 ≤ 0 := by
            rw [hnorm]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          by_cases hp : 0 ≤ a * c + 3 * b * d
          · left; exact ⟨hp, Or.inl hbc_ad⟩
          · right
            have hlt : a * d + b * c < 0 := by nlinarith
            exact ⟨by omega, hlt, by linarith⟩
        · have hge : 0 ≤ (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 := by
            rw [hnorm]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          have hpos : 0 ≤ a * c + 3 * b * d := by
            have hsq : (a * c) ^ 2 ≤ (3 * b * d) ^ 2 := by
              calc (a * c) ^ 2 = a ^ 2 * c ^ 2 := by ring
                _ ≤ (3 * b ^ 2) * (3 * d ^ 2) := mul_le_mul (by linarith) hcd (sq_nonneg c) (by positivity)
                _ = (3 * b * d) ^ 2 := by ring
            rw [add_comm]
            exact add_nonneg_of_sq_le (by nlinarith) hsq
          left; exact ⟨hpos, Or.inr (by linarith)⟩
    · rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd, hdc⟩ | ⟨hc, hd, hcd⟩
      · by_cases hns : 3 * d ^ 2 ≤ c ^ 2
        · have hge : 0 ≤ (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 := by
            rw [hnorm]; exact mul_nonneg (by linarith) (by linarith)
          have hpos : 0 ≤ a * c + 3 * b * d := by
            have hsq : (3 * b * d) ^ 2 ≤ (a * c) ^ 2 := by
              calc (3 * b * d) ^ 2 = (3 * b ^ 2) * (3 * d ^ 2) := by ring
                _ ≤ a ^ 2 * c ^ 2 := mul_le_mul hba hns (by positivity) (sq_nonneg a)
                _ = (a * c) ^ 2 := by ring
            exact add_nonneg_of_sq_le (mul_nonneg ha hc) hsq
          left; exact ⟨hpos, Or.inr (by linarith)⟩
        · have hle : (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 ≤ 0 := by
            rw [hnorm]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          have hneg : a * d + b * c ≤ 0 := by
            have hsq : (b * c) ^ 2 ≤ (a * d) ^ 2 := by
              have : 3 * (b * c) ^ 2 ≤ 3 * (a * d) ^ 2 := by
                calc 3 * (b * c) ^ 2 = (3 * b ^ 2) * c ^ 2 := by ring
                  _ ≤ a ^ 2 * (3 * d ^ 2) := mul_le_mul hba (by linarith) (sq_nonneg c) (sq_nonneg a)
                  _ = 3 * (a * d) ^ 2 := by ring
              linarith
            exact add_nonpos_of_sq_le (mul_nonpos_of_nonneg_of_nonpos ha hd) hsq
          by_cases hp : 0 ≤ a * c + 3 * b * d
          · left; exact ⟨hp, Or.inl hneg⟩
          · right; exact ⟨by omega, by nlinarith, by linarith⟩
      · have hge : 0 ≤ (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 := by
          rw [hnorm]; exact mul_nonneg (by linarith) (by linarith)
        left; exact ⟨by nlinarith, Or.inr (by linarith)⟩
      · have hle : (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 ≤ 0 := by
          rw [hnorm]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have hneg : a * d + b * c < 0 := by nlinarith
        by_cases hp : 0 ≤ a * c + 3 * b * d
        · left; exact ⟨hp, Or.inl (by omega)⟩
        · right; exact ⟨by omega, hneg, by linarith⟩
    · rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd, hdc⟩ | ⟨hc, hd, hcd⟩
      · by_cases hns : 3 * d ^ 2 ≤ c ^ 2
        · have hbc_ad : a * d + b * c ≤ 0 := by
            have hsq : (a * d) ^ 2 ≤ (b * c) ^ 2 := by
              have : 3 * (a * d) ^ 2 ≤ 3 * (b * c) ^ 2 := by
                calc 3 * (a * d) ^ 2 = a ^ 2 * (3 * d ^ 2) := by ring
                  _ ≤ (3 * b ^ 2) * c ^ 2 := mul_le_mul hab hns (by positivity) (by positivity)
                  _ = 3 * (b * c) ^ 2 := by ring
              linarith
            rw [add_comm]
            exact add_nonpos_of_sq_le (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hb) hc) hsq
          have hle : (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 ≤ 0 := by
            rw [hnorm]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          by_cases hp : 0 ≤ a * c + 3 * b * d
          · left; exact ⟨hp, Or.inl hbc_ad⟩
          · right
            have hlt : a * d + b * c < 0 := by nlinarith
            exact ⟨by omega, hlt, by linarith⟩
        · have hge : 0 ≤ (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 := by
            rw [hnorm]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          have hpos : 0 ≤ a * c + 3 * b * d := by
            have hsq : (a * c) ^ 2 ≤ (3 * b * d) ^ 2 := by
              calc (a * c) ^ 2 = a ^ 2 * c ^ 2 := by ring
                _ ≤ (3 * b ^ 2) * (3 * d ^ 2) := mul_le_mul hab (by linarith) (sq_nonneg c) (by positivity)
                _ = (3 * b * d) ^ 2 := by ring
            rw [add_comm]
            exact add_nonneg_of_sq_le (by nlinarith) hsq
          left; exact ⟨hpos, Or.inr (by linarith)⟩
      · have hle : (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 ≤ 0 := by
          rw [hnorm]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have hneg : a * d + b * c < 0 := by nlinarith
        by_cases hp : 0 ≤ a * c + 3 * b * d
        · left; exact ⟨hp, Or.inl (by omega)⟩
        · right; exact ⟨by omega, hneg, by linarith⟩
      · have hge : 0 ≤ (a * c + 3 * b * d) ^ 2 - 3 * (a * d + b * c) ^ 2 := by
          rw [hnorm]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        left; exact ⟨by nlinarith, Or.inr (by linarith)⟩
  have split3 : ∀ x y : ℤ, z3Nonneg2 ⟨x, y⟩ →
      (0 ≤ x ∧ y ≤ 0) ∨ (0 ≤ x ∧ 0 < y ∧ 3 * y ^ 2 ≤ x ^ 2) ∨ (x < 0 ∧ y < 0 ∧ x ^ 2 ≤ 3 * y ^ 2) := by
    intro x y h
    rcases h with ⟨hx, hy | hsq⟩ | h3
    · exact Or.inl ⟨hx, hy⟩
    · by_cases hy0 : y ≤ 0
      · exact Or.inl ⟨hx, hy0⟩
      · exact Or.inr (Or.inl ⟨hx, by omega, hsq⟩)
    · exact Or.inr (Or.inr h3)
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  exact haux a b c d (split3 a b hu) (split3 c d hv)

theorem z3Nonneg1_add {u v : ZSqrt3Int} (hu : z3Nonneg1 u) (hv : z3Nonneg1 v) :
    z3Nonneg1 (z3Add u v) := by
  unfold z3Nonneg1 at hu hv ⊢
  have heq : (⟨(z3Add u v).a, -(z3Add u v).b⟩ : ZSqrt3Int) = z3Add ⟨u.a, -u.b⟩ ⟨v.a, -v.b⟩ := by
    ext
    · simp [z3Add]
    · simp [z3Add]; ring
  rw [heq]; exact z3Nonneg2_add hu hv

theorem z3Nonneg1_mul {u v : ZSqrt3Int} (hu : z3Nonneg1 u) (hv : z3Nonneg1 v) :
    z3Nonneg1 (z3Mul u v) := by
  unfold z3Nonneg1 at hu hv ⊢
  have heq : (⟨(z3Mul u v).a, -(z3Mul u v).b⟩ : ZSqrt3Int) = z3Mul ⟨u.a, -u.b⟩ ⟨v.a, -v.b⟩ := by
    ext
    · simp [z3Mul]
    · simp [z3Mul]; ring
  rw [heq]; exact z3Nonneg2_mul hu hv

/-- **Exact Pure-`ℤ` Strip-Plus Equivalence**:
`z3StripPlus z ↔ z3Nonneg2 (1 + z) ∧ z3Nonneg2 (1 - z)` (encoding `|a - b √3| ≤ 1`). -/
theorem z3StripPlus_iff_nonneg2 (z : ZSqrt3Int) :
    z3StripPlus z ↔ z3Nonneg2 (z3Add z3One z) ∧ z3Nonneg2 (z3Sub z3One z) := by
  rcases z with ⟨a, b⟩
  unfold z3StripPlus z3Nonneg2 z3Add z3Sub z3One; dsimp only
  simp only [zero_add, zero_sub, neg_sq]
  have hfac : (a ^ 2 - 3 * b ^ 2) ^ 2 + 1 - 2 * (a ^ 2 + 3 * b ^ 2) =
      (3 * b ^ 2 - (1 + a) ^ 2) * (3 * b ^ 2 - (1 - a) ^ 2) := by ring
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hab, hpoly⟩)
    · exact ⟨Or.inl ⟨by omega, Or.inl (by omega)⟩, Or.inl ⟨by omega, Or.inl (by omega)⟩⟩
    · have hprod : (3 * b ^ 2 - (1 + a) ^ 2) * (3 * b ^ 2 - (1 - a) ^ 2) ≤ 0 := by linarith only [hfac, hpoly]
      have hsign : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
        by_cases ha : 0 ≤ a
        · by_cases hb : 0 ≤ b
          · exact Or.inl ⟨ha, hb⟩
          · have : a = 0 := by nlinarith only [hab, ha, hb]
            exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by nlinarith only [hab, ha]⟩
      rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hle1 : 3 * b ^ 2 ≤ (1 + a) ^ 2 := by nlinarith only [hprod, ha]
        have hge2 : (1 - a) ^ 2 ≤ 3 * b ^ 2 ∨ a = 0 ∧ b = 0 := by
          by_cases h0 : a = 0
          · subst h0
            by_cases hb0 : b = 0
            · exact Or.inr ⟨rfl, hb0⟩
            · have : 1 ≤ b := by omega
              left; nlinarith only [this]
          · left; nlinarith only [hprod, ha, h0]
        constructor
        · left; exact ⟨by omega, Or.inr hle1⟩
        · by_cases ha1 : a ≤ 1
          · left; exact ⟨by omega, Or.inl (by omega)⟩
          · right
            have hbpos : 0 < b := by
              by_contra hb0
              have : b = 0 := by omega
              subst this; nlinarith only [hprod, ha1]
            rcases hge2 with hge2 | ⟨h0, _⟩
            · exact ⟨by omega, by omega, by linarith⟩
            · omega
      · have hle1 : 3 * b ^ 2 ≤ (1 - a) ^ 2 := by nlinarith only [hprod, ha]
        have hge2 : (1 + a) ^ 2 ≤ 3 * b ^ 2 ∨ a = 0 ∧ b = 0 := by
          by_cases h0 : a = 0
          · subst h0
            by_cases hb0 : b = 0
            · exact Or.inr ⟨rfl, hb0⟩
            · have : b ≤ -1 := by omega
              left; nlinarith only [this]
          · left; nlinarith only [hprod, ha, h0]
        constructor
        · by_cases ha1 : -1 ≤ a
          · left; exact ⟨by omega, Or.inl (by omega)⟩
          · right
            have hbneg : b < 0 := by
              by_contra hb0
              have : b = 0 := by omega
              subst this; nlinarith only [hprod, ha1]
            rcases hge2 with hge2 | ⟨h0, _⟩
            · exact ⟨by omega, hbneg, by linarith⟩
            · omega
        · left; exact ⟨by omega, Or.inr (by linarith)⟩
  · rintro ⟨h1, h2⟩
    by_cases h0 : a = 0 ∧ b = 0
    · exact Or.inl h0
    · right
      have hcases : (3 * b ^ 2 ≤ (1 + a) ^ 2 ∧ (1 - a) ^ 2 ≤ 3 * b ^ 2 ∧ 0 ≤ a * b) ∨
          (3 * b ^ 2 ≤ (1 - a) ^ 2 ∧ (1 + a) ^ 2 ≤ 3 * b ^ 2 ∧ 0 ≤ a * b) ∨
          (b = 0 ∧ (a = 1 ∨ a = -1)) := by
        rcases h1 with ⟨ha1, hb1 | hsq1⟩ | ⟨ha1, hb1, hsq1⟩
        · rcases h2 with ⟨ha2, hb2 | hsq2⟩ | ⟨ha2, hb2, hsq2⟩
          · have hb0 : b = 0 := by omega
            have : a = 1 ∨ a = -1 := by omega
            exact Or.inr (Or.inr ⟨hb0, this⟩)
          · have ha_lo : -1 ≤ a := by omega
            have ha_hi : a ≤ 1 := by omega
            interval_cases a
            · exact Or.inr (Or.inl ⟨by linarith, by nlinarith only [hb1], by nlinarith only [hb1]⟩)
            · have hb0 : b = 0 := by nlinarith only [hsq2]
              exact absurd ⟨rfl, hb0⟩ h0
            · have hb0 : b = 0 := by nlinarith only [hsq2]
              exact Or.inr (Or.inr ⟨hb0, Or.inl rfl⟩)
          · omega
        · rcases h2 with ⟨ha2, hb2 | hsq2⟩ | ⟨ha2, hb2, hsq2⟩
          · have ha_lo : -1 ≤ a := by omega
            have ha_hi : a ≤ 1 := by omega
            interval_cases a
            · have hb0 : b = 0 := by nlinarith only [hsq1]
              exact Or.inr (Or.inr ⟨hb0, Or.inr rfl⟩)
            · have hb0 : b = 0 := by nlinarith only [hsq1]
              exact absurd ⟨rfl, hb0⟩ h0
            · exact Or.inl ⟨by linarith, by nlinarith only [hb2], by nlinarith only [hb2]⟩
          · have ha_lo : -1 ≤ a := by omega
            have ha_hi : a ≤ 1 := by omega
            interval_cases a
            · have hb0 : b = 0 := by nlinarith only [hsq1]
              exact Or.inr (Or.inr ⟨hb0, Or.inr rfl⟩)
            · have hb0 : b = 0 := by nlinarith only [hsq1]
              exact absurd ⟨rfl, hb0⟩ h0
            · have hb0 : b = 0 := by nlinarith only [hsq2]
              exact Or.inr (Or.inr ⟨hb0, Or.inl rfl⟩)
          · exact Or.inl ⟨hsq1, hsq2, by nlinarith only [ha2, hb2]⟩
        · rcases h2 with ⟨ha2, hb2 | hsq2⟩ | ⟨ha2, hb2, hsq2⟩
          · omega
          · exact Or.inr (Or.inl ⟨hsq2, hsq1, by nlinarith only [ha1, hb1]⟩)
          · omega
      rcases hcases with ⟨hA, hB, hab⟩ | ⟨hA, hB, hab⟩ | ⟨rfl, rfl | rfl⟩
      · exact ⟨hab, by nlinarith only [hfac, hA, hB]⟩
      · exact ⟨hab, by nlinarith only [hfac, hA, hB]⟩
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num⟩

/-- **Exact Pure-`ℤ` Strip-Minus Equivalence**:
`z3StripMinus z ↔ z3Nonneg1 (⟨1, 1⟩ + √3 · z) ∧ z3Nonneg1 (⟨1, 1⟩ - √3 · z)` (encoding `|a + b √3| ≤ 1 + 1/√3`). -/
theorem z3StripMinus_iff_nonneg1 (z : ZSqrt3Int) :
    z3StripMinus z ↔
      z3Nonneg1 (z3Add ⟨1, 1⟩ (z3Mul z3Tau z)) ∧ z3Nonneg1 (z3Sub ⟨1, 1⟩ (z3Mul z3Tau z)) := by
  rcases z with ⟨a, b⟩
  unfold z3StripMinus z3Nonneg1 z3Nonneg2 z3Add z3Sub z3Mul z3Tau; dsimp only
  have hfac : (3 * a ^ 2 + 9 * b ^ 2 - 4) ^ 2 - 12 * (1 - 3 * a * b) ^ 2 =
      ((1 + 3 * b) ^ 2 - 3 * (1 + a) ^ 2) * ((1 - 3 * b) ^ 2 - 3 * (1 - a) ^ 2) := by ring
  have h1a : 1 + (0 * a + 3 * 1 * b) = 1 + 3 * b := by ring
  have h1b : -(1 + (0 * b + 1 * a)) = -(1 + a) := by ring
  have h2a : 1 - (0 * a + 3 * 1 * b) = 1 - 3 * b := by ring
  have h2b : -(1 - (0 * b + 1 * a)) = -(1 - a) := by ring
  rw [h1a, h1b, h2a, h2b]
  simp only [neg_sq]
  constructor
  · rintro (hsmall | ⟨hab, hpoly⟩)
    · have ha_lo : -1 ≤ a := by nlinarith only [hsmall, sq_nonneg b]
      have ha_hi : a ≤ 1 := by nlinarith only [hsmall, sq_nonneg b]
      have hb : b = 0 := by nlinarith only [hsmall, sq_nonneg a]
      subst hb
      interval_cases a <;> constructor <;> exact Or.inl ⟨by omega, Or.inl (by omega)⟩
    · have hprod : ((1 + 3 * b) ^ 2 - 3 * (1 + a) ^ 2) * ((1 - 3 * b) ^ 2 - 3 * (1 - a) ^ 2) ≤ 0 := by
        linarith only [hfac, hpoly]
      have hsign : (a = 0 ∧ b = 0) ∨ (0 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b) := by
        by_cases ha : 0 ≤ a
        · by_cases hb : b ≤ 0
          · exact Or.inr (Or.inl ⟨ha, hb⟩)
          · have : a = 0 := by nlinarith only [hab, ha, hb]
            exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · by_cases hb : 0 ≤ b
          · exact Or.inr (Or.inr ⟨by omega, hb⟩)
          · nlinarith only [hab, ha, hb]
      rcases hsign with ⟨rfl, rfl⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨Or.inl ⟨by omega, Or.inl (by omega)⟩, Or.inl ⟨by omega, Or.inl (by omega)⟩⟩
      · have hsum_ineq : 3 * (1 - a) ^ 2 ≤ (1 - 3 * b) ^ 2 := by
          by_contra hgt
          have h1gt : (1 - 3 * b) ^ 2 - 3 * (1 - a) ^ 2 < 0 := by omega
          have h2ge : 0 ≤ (1 + 3 * b) ^ 2 - 3 * (1 + a) ^ 2 := by nlinarith only [hprod, h1gt]
          have hle_b : (1 + 3 * b) ^ 2 ≤ (1 - 3 * b) ^ 2 := by nlinarith only [hb]
          have hle_a : 3 * (1 - a) ^ 2 ≤ 3 * (1 + a) ^ 2 := by nlinarith only [ha]
          linarith only [h1gt, h2ge, hle_b, hle_a]
        have h1le : (1 + 3 * b) ^ 2 ≤ 3 * (1 + a) ^ 2 := by
          by_cases h1 : (1 - 3 * b) ^ 2 = 3 * (1 - a) ^ 2
          · have hm : (1 - 3 * b) ^ 2 = 9 * b ^ 2 - 6 * b + 1 := by ring
            omega
          · have hpos : 0 < (1 - 3 * b) ^ 2 - 3 * (1 - a) ^ 2 := by omega
            nlinarith only [hprod, hpos]
        constructor
        · by_cases h1b : 0 ≤ 1 + 3 * b
          · left; exact ⟨h1b, Or.inl (by omega)⟩
          · right; exact ⟨by omega, by omega, h1le⟩
        · by_cases h1a : 0 ≤ 1 - a
          · left; exact ⟨by omega, Or.inl (by omega)⟩
          · left; exact ⟨by omega, Or.inr hsum_ineq⟩
      · have hsum_ineq : 3 * (1 + a) ^ 2 ≤ (1 + 3 * b) ^ 2 := by
          by_contra hgt
          have h1gt : (1 + 3 * b) ^ 2 - 3 * (1 + a) ^ 2 < 0 := by omega
          have h2ge : 0 ≤ (1 - 3 * b) ^ 2 - 3 * (1 - a) ^ 2 := by nlinarith only [hprod, h1gt]
          have hle_b : (1 - 3 * b) ^ 2 ≤ (1 + 3 * b) ^ 2 := by nlinarith only [hb]
          have hle_a : 3 * (1 + a) ^ 2 ≤ 3 * (1 - a) ^ 2 := by nlinarith only [ha]
          linarith only [h1gt, h2ge, hle_b, hle_a]
        have h2le : (1 - 3 * b) ^ 2 ≤ 3 * (1 - a) ^ 2 := by
          by_cases h1 : (1 + 3 * b) ^ 2 = 3 * (1 + a) ^ 2
          · have hm : (1 + 3 * b) ^ 2 = 9 * b ^ 2 + 6 * b + 1 := by ring
            omega
          · have hpos : 0 < (1 + 3 * b) ^ 2 - 3 * (1 + a) ^ 2 := by omega
            nlinarith only [hprod, hpos]
        constructor
        · by_cases h1a : 0 ≤ 1 + a
          · left; exact ⟨by omega, Or.inl (by omega)⟩
          · left; exact ⟨by omega, Or.inr hsum_ineq⟩
        · by_cases h1b : 0 ≤ 1 - 3 * b
          · left; exact ⟨h1b, Or.inl (by omega)⟩
          · right; exact ⟨by omega, by omega, h2le⟩
  · rintro ⟨h1, h2⟩
    by_cases hsm : 3 * a ^ 2 + 9 * b ^ 2 ≤ 4
    · exact Or.inl hsm
    · right
      have hres : 3 * a * b ≤ 1 ∧
          ((1 + 3 * b) ^ 2 - 3 * (1 + a) ^ 2) * ((1 - 3 * b) ^ 2 - 3 * (1 - a) ^ 2) ≤ 0 := by
        rcases h1 with ⟨ha1, hb1 | hsq1⟩ | ⟨ha1, hb1, hsq1⟩
        · rcases h2 with ⟨ha2, hb2 | hsq2⟩ | ⟨ha2, hb2, hsq2⟩
          · have hb0 : b = 0 := by omega
            have ha_lo : -1 ≤ a := by omega
            have ha_hi : a ≤ 1 := by omega
            subst hb0; interval_cases a <;> omega
          · have hb0 : b = 0 := by omega
            subst hb0
            have : a = 1 := by nlinarith only [hsq2, hb1]
            subst this; omega
          · have hbpos : 1 ≤ b := by omega
            have haneg : a ≤ 0 := by omega
            have ha0 : -1 ≤ a := by omega
            have hsq1' : 3 * (1 + a) ^ 2 ≤ (1 + 3 * b) ^ 2 := by
              have : a = -1 ∨ a = 0 := by omega
              rcases this with rfl | rfl <;> nlinarith only [hbpos]
            exact ⟨by nlinarith only [hbpos, haneg],
                   mul_nonpos_of_nonneg_of_nonpos (by linarith only [hsq1']) (by linarith only [hsq2])⟩
        · rcases h2 with ⟨ha2, hb2 | hsq2⟩ | ⟨ha2, hb2, hsq2⟩
          · have hb0 : b = 0 := by omega
            subst hb0
            have : a = -1 := by nlinarith only [hsq1, hb2]
            subst this; omega
          · have hb0 : b = 0 := by omega
            subst hb0
            have ha1' : -1 ≤ a ∧ a ≤ 1 := by
              constructor <;> nlinarith only [hsq1, hsq2]
            have ha_lo := ha1'.1; have ha_hi := ha1'.2
            interval_cases a <;> omega
          · have hbpos : 1 ≤ b := by omega
            have haneg : a ≤ 0 := by omega
            exact ⟨by nlinarith only [hbpos, haneg],
                   mul_nonpos_of_nonneg_of_nonpos (by linarith only [hsq1]) (by linarith only [hsq2])⟩
        · rcases h2 with ⟨ha2, hb2 | hsq2⟩ | ⟨ha2, hb2, hsq2⟩
          · have hbneg : b ≤ -1 := by omega
            have hapos : 0 ≤ a := by omega
            have ha1' : a ≤ 1 := by omega
            have hsq2' : 3 * (1 - a) ^ 2 ≤ (1 - 3 * b) ^ 2 := by
              have : a = 0 ∨ a = 1 := by omega
              rcases this with rfl | rfl <;> nlinarith only [hbneg]
            exact ⟨by nlinarith only [hbneg, hapos],
                   mul_nonpos_of_nonpos_of_nonneg (by linarith only [hsq1]) (by linarith only [hsq2'])⟩
          · have hbneg : b ≤ -1 := by omega
            have hapos : 0 ≤ a := by omega
            exact ⟨by nlinarith only [hbneg, hapos],
                   mul_nonpos_of_nonpos_of_nonneg (by linarith only [hsq1]) (by linarith only [hsq2])⟩
          · omega
      exact ⟨hres.1, by linarith only [hfac, hres.2]⟩

/-- **Theorem 2.2 (`z3_hyperbolic_strips_step_invariant`) — Pure-`ℤ` 1-Step Invariance**:
BOTH hyperbolic boundary strips in `ℤ[√3]` are **unconditionally forward-invariant**:
1. `∀ z, z3StripPlus z → z3StripPlus (z3Step ⟨2, 1⟩ z)` (`|σ_2| ≤ 1` under `u = 2 + √3`);
2. `∀ z, z3StripMinus z → z3StripMinus (z3Step ⟨2, -1⟩ z)` (`|σ_1| ≤ 1 + 1/√3` under `u = 2 - √3`). -/
theorem z3_hyperbolic_strips_step_invariant :
    (∀ z : ZSqrt3Int, z3StripPlus z → z3StripPlus (z3Step ⟨2, 1⟩ z)) ∧
    (∀ z : ZSqrt3Int, z3StripMinus z → z3StripMinus (z3Step ⟨2, -1⟩ z)) := by
  constructor
  · intro z hz
    rw [z3StripPlus_iff_nonneg2] at hz ⊢
    rcases hz with ⟨hlo, hhi⟩
    unfold z3Step
    split_ifs with h2
    · constructor
      · rw [← z3Nonneg2_scale_pos (by decide : (0 : ℤ) < 2)]
        have heq : z3Scale 2 (z3Add z3One ⟨z.a / 2, z.b / 2⟩) = z3Add z3One (z3Add z3One z) := by
          ext <;> simp [z3Scale, z3Add, z3One] <;> omega
        rw [heq]; exact z3Nonneg2_add (Or.inl ⟨by decide, Or.inl (by decide)⟩) hlo
      · rw [← z3Nonneg2_scale_pos (by decide : (0 : ℤ) < 2)]
        have heq : z3Scale 2 (z3Sub z3One ⟨z.a / 2, z.b / 2⟩) = z3Add z3One (z3Sub z3One z) := by
          ext <;> simp [z3Scale, z3Add, z3Sub, z3One] <;> omega
        rw [heq]; exact z3Nonneg2_add (Or.inl ⟨by decide, Or.inl (by decide)⟩) hhi
    · dsimp only
      set uz := z3Mul ⟨2, 1⟩ z
      set r : ZSqrt3Int := ⟨uz.a % 2, uz.b % 2⟩
      set nxt : ZSqrt3Int := ⟨(uz.a + uz.a % 2) / 2, (uz.b + uz.b % 2) / 2⟩
      have h2nxt : z3Scale 2 nxt = z3Add uz r := by
        ext <;> simp [z3Scale, z3Add, nxt, r] <;> omega
      have hu_nn : z3Nonneg2 ⟨2, 1⟩ := Or.inl ⟨by decide, Or.inr (by decide)⟩
      have hr_lo' : z3Nonneg2 (z3Add ⟨0, -1⟩ r) := by
        have ha : uz.a % 2 = 0 ∨ uz.a % 2 = 1 := by omega
        have hb : uz.b % 2 = 0 ∨ uz.b % 2 = 1 := by omega
        unfold z3Nonneg2 z3Add; dsimp only [r]
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
      have hr_hi' : z3Nonneg2 (z3Sub ⟨0, -1⟩ r) := by
        have ha : uz.a % 2 = 0 ∨ uz.a % 2 = 1 := by omega
        have hb : uz.b % 2 = 0 ∨ uz.b % 2 = 1 := by omega
        unfold z3Nonneg2 z3Sub; dsimp only [r]
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
        · exact Or.inr ⟨by omega, by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega, by omega⟩
      have h1 := z3Nonneg2_add (z3Nonneg2_mul hu_nn hlo) hr_lo'
      have h2' := z3Nonneg2_add (z3Nonneg2_mul hu_nn hhi) hr_hi'
      constructor
      · rw [← z3Nonneg2_scale_pos (by decide : (0 : ℤ) < 2)]
        have heq : z3Scale 2 (z3Add z3One nxt) = z3Add (z3Mul ⟨2, 1⟩ (z3Add z3One z)) (z3Add ⟨0, -1⟩ r) := by
          have ha := congrArg ZSqrt3Int.a h2nxt
          have hb := congrArg ZSqrt3Int.b h2nxt
          dsimp only [z3Scale, z3Add, uz, z3Mul] at ha hb
          ext <;> simp only [z3Scale, z3Add, z3Mul, z3One] <;> linarith
        rw [heq]; exact h1
      · rw [← z3Nonneg2_scale_pos (by decide : (0 : ℤ) < 2)]
        have heq : z3Scale 2 (z3Sub z3One nxt) = z3Add (z3Mul ⟨2, 1⟩ (z3Sub z3One z)) (z3Sub ⟨0, -1⟩ r) := by
          have ha := congrArg ZSqrt3Int.a h2nxt
          have hb := congrArg ZSqrt3Int.b h2nxt
          dsimp only [z3Scale, z3Add, uz, z3Mul] at ha hb
          ext <;> simp only [z3Scale, z3Add, z3Sub, z3Mul, z3One] <;> linarith
        rw [heq]; exact h2'
  · intro z hz
    rw [z3StripMinus_iff_nonneg1] at hz ⊢
    rcases hz with ⟨hlo, hhi⟩
    unfold z3Step
    split_ifs with h2
    · constructor
      · rw [← z3Nonneg1_scale_pos (by decide : (0 : ℤ) < 2)]
        have heq : z3Scale 2 (z3Add ⟨1, 1⟩ (z3Mul z3Tau ⟨z.a / 2, z.b / 2⟩)) =
            z3Add ⟨1, 1⟩ (z3Add ⟨1, 1⟩ (z3Mul z3Tau z)) := by
          ext <;> simp [z3Scale, z3Add, z3Mul, z3Tau] <;> omega
        rw [heq]; exact z3Nonneg1_add (Or.inl ⟨by decide, Or.inl (by decide)⟩) hlo
      · rw [← z3Nonneg1_scale_pos (by decide : (0 : ℤ) < 2)]
        have heq : z3Scale 2 (z3Sub ⟨1, 1⟩ (z3Mul z3Tau ⟨z.a / 2, z.b / 2⟩)) =
            z3Add ⟨1, 1⟩ (z3Sub ⟨1, 1⟩ (z3Mul z3Tau z)) := by
          ext <;> simp [z3Scale, z3Add, z3Sub, z3Mul, z3Tau] <;> omega
        rw [heq]; exact z3Nonneg1_add (Or.inl ⟨by decide, Or.inl (by decide)⟩) hhi
    · dsimp only
      set uz := z3Mul ⟨2, -1⟩ z
      set r : ZSqrt3Int := ⟨uz.a % 2, uz.b % 2⟩
      set nxt : ZSqrt3Int := ⟨(uz.a + uz.a % 2) / 2, (uz.b + uz.b % 2) / 2⟩
      have h2nxt : z3Scale 2 nxt = z3Add uz r := by
        ext <;> simp [z3Scale, z3Add, nxt, r] <;> omega
      have hu_nn : z3Nonneg1 ⟨2, -1⟩ := Or.inl ⟨by decide, Or.inr (by decide)⟩
      -- Note: (2 - √3)(1 + √3) = -1 + √3, and (3 + √3) + (-1 + √3) = 2(1 + √3)!
      -- And for r ∈ {(0,0),(1,0),(0,1),(1,1)}, 0 <=_1 √3 * r <=_1 3 + √3!
      have hr_lo' : z3Nonneg1 (z3Add ⟨3, 1⟩ (z3Mul z3Tau r)) := by
        have ha : uz.a % 2 = 0 ∨ uz.a % 2 = 1 := by omega
        have hb : uz.b % 2 = 0 ∨ uz.b % 2 = 1 := by omega
        unfold z3Nonneg1 z3Nonneg2 z3Add z3Mul z3Tau; dsimp only [r]
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
          exact Or.inl ⟨by omega, Or.inl (by omega)⟩
      have hr_hi' : z3Nonneg1 (z3Sub ⟨3, 1⟩ (z3Mul z3Tau r)) := by
        have ha : uz.a % 2 = 0 ∨ uz.a % 2 = 1 := by omega
        have hb : uz.b % 2 = 0 ∨ uz.b % 2 = 1 := by omega
        unfold z3Nonneg1 z3Nonneg2 z3Sub z3Mul z3Tau; dsimp only [r]
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
          exact Or.inl ⟨by omega, Or.inl (by omega)⟩
      have h1 := z3Nonneg1_add (z3Nonneg1_mul hu_nn hlo) hr_lo'
      have h2' := z3Nonneg1_add (z3Nonneg1_mul hu_nn hhi) hr_hi'
      constructor
      · rw [← z3Nonneg1_scale_pos (by decide : (0 : ℤ) < 2)]
        have heq : z3Scale 2 (z3Add ⟨1, 1⟩ (z3Mul z3Tau nxt)) =
            z3Add (z3Mul ⟨2, -1⟩ (z3Add ⟨1, 1⟩ (z3Mul z3Tau z))) (z3Add ⟨3, 1⟩ (z3Mul z3Tau r)) := by
          have ha := congrArg ZSqrt3Int.a h2nxt
          have hb := congrArg ZSqrt3Int.b h2nxt
          dsimp only [z3Scale, z3Add, uz, z3Mul] at ha hb
          ext <;> simp only [z3Scale, z3Add, z3Mul, z3Tau] <;> linarith
        rw [heq]; exact h1
      · rw [← z3Nonneg1_scale_pos (by decide : (0 : ℤ) < 2)]
        have heq : z3Scale 2 (z3Sub ⟨1, 1⟩ (z3Mul z3Tau nxt)) =
            z3Add (z3Mul ⟨2, -1⟩ (z3Sub ⟨1, 1⟩ (z3Mul z3Tau z))) (z3Sub ⟨3, 1⟩ (z3Mul z3Tau r)) := by
          have ha := congrArg ZSqrt3Int.a h2nxt
          have hb := congrArg ZSqrt3Int.b h2nxt
          dsimp only [z3Scale, z3Add, uz, z3Mul] at ha hb
          ext <;> simp only [z3Scale, z3Add, z3Sub, z3Mul, z3Tau] <;> linarith
        rw [heq]; exact h2'

/-! ### 2C. Unconditional Arbitrary-Length Exponential Escape Inside BOTH Hyperbolic Strips -/

private theorem z3Pow_plus_pos (n : ℕ) :
    0 < (z3Pow ⟨2, 1⟩ n).a ∧ 0 ≤ (z3Pow ⟨2, 1⟩ n).b ∧
    (1 ≤ n → 0 < (z3Pow ⟨2, 1⟩ n).b) := by
  induction n with
  | zero => exact ⟨by decide, by decide, fun h => by omega⟩
  | succ n ih =>
    unfold z3Pow z3Mul; dsimp only
    rcases ih with ⟨ha, hb, _⟩
    exact ⟨by nlinarith, by nlinarith, fun _ => by nlinarith⟩

private theorem z3Pow_minus_sign (n : ℕ) :
    0 < (z3Pow ⟨2, -1⟩ n).a ∧ (z3Pow ⟨2, -1⟩ n).b ≤ 0 ∧
    (1 ≤ n → (z3Pow ⟨2, -1⟩ n).b < 0) := by
  induction n with
  | zero => exact ⟨by decide, by decide, fun h => by omega⟩
  | succ n ih =>
    unfold z3Pow z3Mul; dsimp only
    rcases ih with ⟨ha, hb, _⟩
    exact ⟨by nlinarith, by nlinarith, fun _ => by nlinarith⟩

private theorem z3Step_plus_lift {m : ℕ} (w : ZSqrt3Int) :
    z3Step ⟨2, 1⟩ (z3Add ⟨-1, 0⟩ (z3Scale ((2 : ℤ) ^ (m + 1)) w)) =
      z3Add ⟨-1, 0⟩ (z3Scale ((2 : ℤ) ^ m) (z3Mul ⟨2, 1⟩ w)) := by
  set A : ℤ := (2 : ℤ) ^ m * w.a
  set B : ℤ := (2 : ℤ) ^ m * w.b
  have hp : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
  have h2A : (2 : ℤ) ^ (m + 1) * w.a = 2 * A := by rw [hp]; dsimp only [A]; ring
  have h2B : (2 : ℤ) ^ (m + 1) * w.b = 2 * B := by rw [hp]; dsimp only [B]; ring
  unfold z3Step
  have hnot : ¬ ((z3Add ⟨-1, 0⟩ (z3Scale ((2 : ℤ) ^ (m + 1)) w)).a % 2 = 0 ∧
      (z3Add ⟨-1, 0⟩ (z3Scale ((2 : ℤ) ^ (m + 1)) w)).b % 2 = 0) := by
    simp only [z3Add, z3Scale, h2A]; omega
  simp only [hnot, ↓reduceIte]
  ext
  · simp only [z3Mul, z3Add, z3Scale, h2A, h2B]
    have hmul : (2 : ℤ) ^ m * (2 * w.a + 3 * 1 * w.b) = 2 * A + 3 * B := by dsimp only [A, B]; ring
    rw [hmul]; omega
  · simp only [z3Mul, z3Add, z3Scale, h2A, h2B]
    have hmul : (2 : ℤ) ^ m * (2 * w.b + 1 * w.a) = A + 2 * B := by dsimp only [A, B]; ring
    rw [hmul]; omega

private theorem z3Step_minus_lift {m : ℕ} (w : ZSqrt3Int) :
    z3Step ⟨2, -1⟩ (z3Add ⟨1, 0⟩ (z3Scale ((2 : ℤ) ^ (m + 1)) w)) =
      z3Add ⟨1, 0⟩ (z3Scale ((2 : ℤ) ^ m) (z3Mul ⟨2, -1⟩ w)) := by
  set A : ℤ := (2 : ℤ) ^ m * w.a
  set B : ℤ := (2 : ℤ) ^ m * w.b
  have hp : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
  have h2A : (2 : ℤ) ^ (m + 1) * w.a = 2 * A := by rw [hp]; dsimp only [A]; ring
  have h2B : (2 : ℤ) ^ (m + 1) * w.b = 2 * B := by rw [hp]; dsimp only [B]; ring
  unfold z3Step
  have hnot : ¬ ((z3Add ⟨1, 0⟩ (z3Scale ((2 : ℤ) ^ (m + 1)) w)).a % 2 = 0 ∧
      (z3Add ⟨1, 0⟩ (z3Scale ((2 : ℤ) ^ (m + 1)) w)).b % 2 = 0) := by
    simp only [z3Add, z3Scale, h2A]; omega
  simp only [hnot, ↓reduceIte]
  ext
  · simp only [z3Mul, z3Add, z3Scale, h2A, h2B]
    have hmul : (2 : ℤ) ^ m * (2 * w.a + 3 * -1 * w.b) = 2 * A - 3 * B := by dsimp only [A, B]; ring
    rw [hmul]; omega
  · simp only [z3Mul, z3Add, z3Scale, h2A, h2B]
    have hmul : (2 : ℤ) ^ m * (2 * w.b + -1 * w.a) = 2 * B - A := by dsimp only [A, B]; ring
    rw [hmul]; omega

/-- **Theorem 2.3 (`z3_hyperbolic_strips_arbitrary_length_escape`)**:
For EVERY horizon `k ≥ 1`:
1. `z₀ := (-1, 0) + 2^k · (2 + √3)^k` stays strictly inside `z3StripPlus` for ALL `j ≤ k`
   while BOTH coordinates grow STRICTLY at every step (`z_j.a < z_{j+1}.a ∧ z_j.b < z_{j+1}.b`)
   and hits `(-1, 0) + (2 + √3)^{2k}` at step `k`;
2. `w₀ := (1, 0) + 2^k · (2 - √3)^k` stays strictly inside `z3StripMinus` for ALL `j ≤ k`
   while `w_j.a` grows STRICTLY upward and `w_j.b` grows STRICTLY downward! -/
theorem z3_hyperbolic_strips_arbitrary_length_escape (k : ℕ) (hk : 1 ≤ k) :
    (let z₀ := z3Add ⟨-1, 0⟩ (z3Scale ((2 : ℤ) ^ k) (z3Pow ⟨2, 1⟩ k))
     (∀ j ≤ k, z3StripPlus (z3Iter ⟨2, 1⟩ j z₀)) ∧
     z3Iter ⟨2, 1⟩ k z₀ = z3Add ⟨-1, 0⟩ (z3Pow ⟨2, 1⟩ (2 * k)) ∧
     (∀ j < k, (z3Iter ⟨2, 1⟩ j z₀).a < (z3Iter ⟨2, 1⟩ (j + 1) z₀).a ∧
       (z3Iter ⟨2, 1⟩ j z₀).b < (z3Iter ⟨2, 1⟩ (j + 1) z₀).b)) ∧
    (let w₀ := z3Add ⟨1, 0⟩ (z3Scale ((2 : ℤ) ^ k) (z3Pow ⟨2, -1⟩ k))
     (∀ j ≤ k, z3StripMinus (z3Iter ⟨2, -1⟩ j w₀)) ∧
     z3Iter ⟨2, -1⟩ k w₀ = z3Add ⟨1, 0⟩ (z3Pow ⟨2, -1⟩ (2 * k)) ∧
     (∀ j < k, (z3Iter ⟨2, -1⟩ j w₀).a < (z3Iter ⟨2, -1⟩ (j + 1) w₀).a ∧
       (z3Iter ⟨2, -1⟩ (j + 1) w₀).b < (z3Iter ⟨2, -1⟩ j w₀).b)) := by
  constructor
  · intro z₀
    -- Exact orbit formula: T^[j](z₀) = (-1, 0) + 2^(k - j) * (2 + √3)^(k + j)
    have horb : ∀ j ≤ k, z3Iter ⟨2, 1⟩ j z₀ =
        z3Add ⟨-1, 0⟩ (z3Scale ((2 : ℤ) ^ (k - j)) (z3Pow ⟨2, 1⟩ (k + j))) := by
      intro j
      induction j with
      | zero => intro _; simp [z3Iter, z₀]
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        rw [hsub] at hprev
        unfold z3Iter
        rw [Function.iterate_succ_apply']
        change z3Step ⟨2, 1⟩ (z3Iter ⟨2, 1⟩ j z₀) = _
        rw [hprev, z3Step_plus_lift]
        have hpow : z3Mul ⟨2, 1⟩ (z3Pow ⟨2, 1⟩ (k + j)) = z3Pow ⟨2, 1⟩ (k + (j + 1)) := by
          rw [show k + (j + 1) = (k + j) + 1 by omega]; rfl
        rw [hpow]
    -- Show z₀ ∈ z3StripPlus via pure-ℤ ordered-ring cone z3Nonneg2!
    have h0_strip : z3StripPlus z₀ := by
      rw [z3StripPlus_iff_nonneg2]
      -- First prove 0 ≤₂ (2 * (2 + √3))^m ≤₂ 1 for all m
      have hpow_le : ∀ m : ℕ, z3Nonneg2 (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, 1⟩ m)) ∧
          z3Nonneg2 (z3Sub z3One (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, 1⟩ m))) := by
        intro m
        induction m with
        | zero =>
          exact ⟨Or.inl ⟨by decide, Or.inl (by decide)⟩, Or.inl ⟨by decide, Or.inl (by decide)⟩⟩
        | succ m ih =>
          have hu2_nn : z3Nonneg2 ⟨4, 2⟩ := Or.inl ⟨by decide, Or.inr (by decide)⟩
          have hu2_le : z3Nonneg2 (z3Sub z3One ⟨4, 2⟩) := Or.inr ⟨by decide, by decide, by decide⟩
          have heq : z3Scale ((2 : ℤ) ^ (m + 1)) (z3Pow ⟨2, 1⟩ (m + 1)) =
              z3Mul ⟨4, 2⟩ (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, 1⟩ m)) := by
            ext <;> simp [z3Scale, z3Pow, z3Mul, pow_succ'] <;> ring
          rw [heq]
          refine ⟨z3Nonneg2_mul hu2_nn ih.1, ?_⟩
          -- 1 - u2*x = (1 - u2) + u2*(1 - x) >= 0!
          have hdecomp : z3Sub z3One (z3Mul ⟨4, 2⟩ (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, 1⟩ m))) =
              z3Add (z3Sub z3One ⟨4, 2⟩)
                (z3Mul ⟨4, 2⟩ (z3Sub z3One (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, 1⟩ m)))) := by
            ext <;> simp [z3Sub, z3Add, z3Mul, z3One] <;> ring
          rw [hdecomp]
          exact z3Nonneg2_add hu2_le (z3Nonneg2_mul hu2_nn ih.2)
      have h1z : z3Add z3One z₀ = z3Scale ((2 : ℤ) ^ k) (z3Pow ⟨2, 1⟩ k) := by
        ext <;> simp [z3Add, z3One, z₀]
      have h1mz : z3Sub z3One z₀ = z3Add z3One (z3Sub z3One (z3Scale ((2 : ℤ) ^ k) (z3Pow ⟨2, 1⟩ k))) := by
        ext
        · simp [z3Sub, z3Add, z3One, z₀]; ring
        · simp [z3Sub, z3Add, z3One, z₀]
      rw [h1z, h1mz]
      exact ⟨(hpow_le k).1, z3Nonneg2_add (Or.inl ⟨by decide, Or.inl (by decide)⟩) (hpow_le k).2⟩
    have hall_strip : ∀ j, z3StripPlus (z3Iter ⟨2, 1⟩ j z₀) := by
      intro j
      induction j with
      | zero => exact h0_strip
      | succ j ih =>
        unfold z3Iter; rw [Function.iterate_succ_apply']
        exact z3_hyperbolic_strips_step_invariant.1 _ ih
    refine ⟨fun j _ => hall_strip j, ?_, ?_⟩
    · have hk_eq := horb k (le_refl _)
      simp only [Nat.sub_self, pow_zero] at hk_eq
      rw [hk_eq, show k + k = 2 * k by omega]
      ext <;> simp [z3Add, z3Scale]
    · intro j hj
      rw [horb j (le_of_lt hj), horb (j + 1) (by omega)]
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ']
      have hpow_succ : z3Pow ⟨2, 1⟩ (k + (j + 1)) = z3Mul ⟨2, 1⟩ (z3Pow ⟨2, 1⟩ (k + j)) := by
        rw [show k + (j + 1) = (k + j) + 1 by omega]; rfl
      rw [hpow_succ]
      have ⟨ha, _, hb⟩ := z3Pow_plus_pos (k + j)
      have hb_pos : 0 < (z3Pow ⟨2, 1⟩ (k + j)).b := hb (by omega)
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (k - (j + 1)) := by positivity
      simp only [z3Add, z3Scale, z3Mul]
      constructor <;> nlinarith
  · intro w₀
    have horb : ∀ j ≤ k, z3Iter ⟨2, -1⟩ j w₀ =
        z3Add ⟨1, 0⟩ (z3Scale ((2 : ℤ) ^ (k - j)) (z3Pow ⟨2, -1⟩ (k + j))) := by
      intro j
      induction j with
      | zero => intro _; simp [z3Iter, w₀]
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        rw [hsub] at hprev
        unfold z3Iter
        rw [Function.iterate_succ_apply']
        change z3Step ⟨2, -1⟩ (z3Iter ⟨2, -1⟩ j w₀) = _
        rw [hprev, z3Step_minus_lift]
        have hpow : z3Mul ⟨2, -1⟩ (z3Pow ⟨2, -1⟩ (k + j)) = z3Pow ⟨2, -1⟩ (k + (j + 1)) := by
          rw [show k + (j + 1) = (k + j) + 1 by omega]; rfl
        rw [hpow]
    have h0_strip : z3StripMinus w₀ := by
      rw [z3StripMinus_iff_nonneg1]
      -- First prove 0 ≤₁ (2*(2-√3))^m ≤₁ 1 for all m, AND for m >= 1, √3 * (2*(2-√3))^m ≤₁ 1!
      have hpow_le : ∀ m : ℕ, z3Nonneg1 (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, -1⟩ m)) ∧
          z3Nonneg1 (z3Sub z3One (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, -1⟩ m))) := by
        intro m
        induction m with
        | zero =>
          exact ⟨Or.inl ⟨by decide, Or.inl (by decide)⟩, Or.inl ⟨by decide, Or.inl (by decide)⟩⟩
        | succ m ih =>
          have hu2_nn : z3Nonneg1 ⟨4, -2⟩ := Or.inl ⟨by decide, Or.inr (by decide)⟩
          have hu2_le : z3Nonneg1 (z3Sub z3One ⟨4, -2⟩) := Or.inr ⟨by decide, by decide, by decide⟩
          have heq : z3Scale ((2 : ℤ) ^ (m + 1)) (z3Pow ⟨2, -1⟩ (m + 1)) =
              z3Mul ⟨4, -2⟩ (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, -1⟩ m)) := by
            ext <;> simp [z3Scale, z3Pow, z3Mul, pow_succ'] <;> ring
          rw [heq]
          refine ⟨z3Nonneg1_mul hu2_nn ih.1, ?_⟩
          have hdecomp : z3Sub z3One (z3Mul ⟨4, -2⟩ (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, -1⟩ m))) =
              z3Add (z3Sub z3One ⟨4, -2⟩)
                (z3Mul ⟨4, -2⟩ (z3Sub z3One (z3Scale ((2 : ℤ) ^ m) (z3Pow ⟨2, -1⟩ m)))) := by
            ext <;> simp [z3Sub, z3Add, z3Mul, z3One] <;> ring
          rw [hdecomp]
          exact z3Nonneg1_add hu2_le (z3Nonneg1_mul hu2_nn ih.2)
      -- For k >= 1, peel off one factor of 2*(2-√3): √3*(4 - 2√3) = -6 + 4√3 <= 1 (since 7 - 4√3 >= 0, 48 <= 49)!
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have htau_nn : z3Nonneg1 z3Tau := Or.inl ⟨by decide, Or.inl (by decide)⟩
      have htau_u2_le : z3Nonneg1 (z3Sub z3One (z3Mul z3Tau ⟨4, -2⟩)) :=
        Or.inl ⟨by decide, Or.inr (by decide)⟩
      have htau_u2_nn : z3Nonneg1 (z3Mul z3Tau ⟨4, -2⟩) :=
        z3Nonneg1_mul htau_nn (Or.inl ⟨by decide, Or.inr (by decide)⟩)
      have heq_k : z3Scale ((2 : ℤ) ^ (k' + 1)) (z3Pow ⟨2, -1⟩ (k' + 1)) =
          z3Mul ⟨4, -2⟩ (z3Scale ((2 : ℤ) ^ k') (z3Pow ⟨2, -1⟩ k')) := by
        ext <;> simp [z3Scale, z3Pow, z3Mul, pow_succ'] <;> ring
      have htau_le : z3Nonneg1 (z3Sub z3One (z3Mul z3Tau (z3Scale ((2 : ℤ) ^ (k' + 1)) (z3Pow ⟨2, -1⟩ (k' + 1))))) := by
        rw [heq_k, ← z3Mul_assoc]
        set X := z3Scale ((2 : ℤ) ^ k') (z3Pow ⟨2, -1⟩ k')
        have hdecomp : z3Sub z3One (z3Mul (z3Mul z3Tau ⟨4, -2⟩) X) =
            z3Add (z3Sub z3One (z3Mul z3Tau ⟨4, -2⟩)) (z3Mul (z3Mul z3Tau ⟨4, -2⟩) (z3Sub z3One X)) := by
          ext <;> simp [z3Sub, z3Add, z3Mul, z3One] <;> ring
        rw [hdecomp]
        exact z3Nonneg1_add htau_u2_le (z3Nonneg1_mul htau_u2_nn (hpow_le k').2)
      constructor
      · have heq : z3Add ⟨1, 1⟩ (z3Mul z3Tau w₀) =
            z3Add ⟨1, 2⟩ (z3Mul z3Tau (z3Scale ((2 : ℤ) ^ (k' + 1)) (z3Pow ⟨2, -1⟩ (k' + 1)))) := by
          ext
          · simp [z3Add, z3Mul, z3Tau, w₀]
          · simp [z3Add, z3Mul, z3Tau, w₀]; ring
        rw [heq]
        exact z3Nonneg1_add (Or.inl ⟨by decide, Or.inl (by decide)⟩)
          (z3Nonneg1_mul htau_nn (hpow_le (k' + 1)).1)
      · have heq : z3Sub ⟨1, 1⟩ (z3Mul z3Tau w₀) =
            z3Sub z3One (z3Mul z3Tau (z3Scale ((2 : ℤ) ^ (k' + 1)) (z3Pow ⟨2, -1⟩ (k' + 1)))) := by
          ext <;> simp [z3Sub, z3Add, z3Mul, z3Tau, z3One, w₀]
        rw [heq]; exact htau_le
    have hall_strip : ∀ j, z3StripMinus (z3Iter ⟨2, -1⟩ j w₀) := by
      intro j
      induction j with
      | zero => exact h0_strip
      | succ j ih =>
        unfold z3Iter; rw [Function.iterate_succ_apply']
        exact z3_hyperbolic_strips_step_invariant.2 _ ih
    refine ⟨fun j _ => hall_strip j, ?_, ?_⟩
    · have hk_eq := horb k (le_refl _)
      simp only [Nat.sub_self, pow_zero] at hk_eq
      rw [hk_eq, show k + k = 2 * k by omega]
      ext <;> simp [z3Add, z3Scale]
    · intro j hj
      rw [horb j (le_of_lt hj), horb (j + 1) (by omega)]
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ']
      have hpow_succ : z3Pow ⟨2, -1⟩ (k + (j + 1)) = z3Mul ⟨2, -1⟩ (z3Pow ⟨2, -1⟩ (k + j)) := by
        rw [show k + (j + 1) = (k + j) + 1 by omega]; rfl
      rw [hpow_succ]
      have ⟨ha, _, hb⟩ := z3Pow_minus_sign (k + j)
      have hb_neg : (z3Pow ⟨2, -1⟩ (k + j)).b < 0 := hb (by omega)
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (k - (j + 1)) := by positivity
      simp only [z3Add, z3Scale, z3Mul]
      constructor <;> nlinarith

end RealQuadraticZSqrt3

/-!
## §3. Real Quadratic `ℤ[√2]` (`ZSqrt2Int`) — Chiral Galois Asymmetry & Supercritical `π = √2` Escape
-/

section RealQuadraticZSqrt2

/-- Element `a + b · √2` of the real quadratic ring `ℤ[√2]`. -/
@[ext]
structure ZSqrt2Int where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def z2Zero : ZSqrt2Int := ⟨0, 0⟩
def z2One : ZSqrt2Int := ⟨1, 0⟩
def z2Sqrt2 : ZSqrt2Int := ⟨0, 1⟩
def z2Add (z w : ZSqrt2Int) : ZSqrt2Int := ⟨z.a + w.a, z.b + w.b⟩
def z2Mul (z w : ZSqrt2Int) : ZSqrt2Int := ⟨z.a * w.a + 2 * z.b * w.b, z.a * w.b + z.b * w.a⟩
def z2Conj (z : ZSqrt2Int) : ZSqrt2Int := ⟨z.a, -z.b⟩

def z2Pow (u : ZSqrt2Int) : ℕ → ZSqrt2Int
  | 0 => z2One
  | k + 1 => z2Mul u (z2Pow u k)

/-- Field norm `N(a + b √2) = a² - 2 b²` on `ℤ[√2]`. -/
def z2Norm (z : ZSqrt2Int) : ℤ := z.a ^ 2 - 2 * z.b ^ 2

/-- Positive-definite quadratic form `Q_2(a + b √2) = a² + 2 b²` on `ℤ[√2]`. -/
def z2Q (z : ZSqrt2Int) : ℕ := (z.a ^ 2 + 2 * z.b ^ 2).natAbs

theorem z2Q_cast (z : ZSqrt2Int) : (z2Q z : ℤ) = z.a ^ 2 + 2 * z.b ^ 2 :=
  Int.natAbs_of_nonneg (by positivity)

theorem z2Norm_mul (z w : ZSqrt2Int) : z2Norm (z2Mul z w) = z2Norm z * z2Norm w := by
  unfold z2Norm z2Mul; dsimp only; ring

/-- Mod-`(2)` Collatz step on `ℤ[√2]` (`π = 2`, reps `{0, 1, √2, 1 + √2}`). -/
def z2Step2 (u z : ZSqrt2Int) : ZSqrt2Int :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨z.a / 2, z.b / 2⟩
  else
    let uz := z2Mul u z
    ⟨(uz.a + uz.a % 2) / 2, (uz.b + uz.b % 2) / 2⟩

def z2Iter2 (u : ZSqrt2Int) (k : ℕ) (z : ZSqrt2Int) : ZSqrt2Int :=
  (z2Step2 u)^[k] z

/-- Ramified mod-`(√2)` Collatz step on `ℤ[√2]` (`π = √2`, reps `{0, 1}`). -/
def z2StepSqrt2 (u z : ZSqrt2Int) : ZSqrt2Int :=
  if z.a % 2 = 0 then ⟨z.b, z.a / 2⟩
  else
    let uz := z2Mul u z
    ⟨uz.b, (uz.a + uz.a % 2) / 2⟩

def z2IterSqrt2 (u : ZSqrt2Int) (k : ℕ) (z : ZSqrt2Int) : ZSqrt2Int :=
  (z2StepSqrt2 u)^[k] z

/-! ### 3A. Units `u = ±1` Global Classification on `ℤ[√2]` (`Q_2 ≥ 4`, Exact `9`-Pt Ball `{Q_2 ≤ 3}`) -/

private theorem four_mul_z2Q_div2 {z : ZSqrt2Int} (ha : z.a % 2 = 0) (hb : z.b % 2 = 0) :
    4 * z2Q ⟨z.a / 2, z.b / 2⟩ = z2Q z := by
  zify; rw [z2Q_cast, z2Q_cast]; dsimp only
  have h1 : 2 * (z.a / 2) = z.a := by omega
  have h2 : 2 * (z.b / 2) = z.b := by omega
  calc 4 * ((z.a / 2) ^ 2 + 2 * (z.b / 2) ^ 2)
      = (2 * (z.a / 2)) ^ 2 + 2 * (2 * (z.b / 2)) ^ 2 := by ring
    _ = z.a ^ 2 + 2 * z.b ^ 2 := by rw [h1, h2]

theorem z2Step2_unit_pm1_norm_lt {u : ZSqrt2Int} (hu : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) (z : ZSqrt2Int)
    (h4 : 4 ≤ z2Q z) : z2Q (z2Step2 u z) < z2Q z := by
  unfold z2Step2
  split_ifs with h2
  · have hdiv := four_mul_z2Q_div2 h2.1 h2.2; omega
  · dsimp only
    set uz := z2Mul u z
    set r : ZSqrt2Int := ⟨uz.a % 2, uz.b % 2⟩
    have ha2 : (z2Add uz r).a % 2 = 0 := by unfold z2Add; dsimp only [r]; omega
    have hb2 : (z2Add uz r).b % 2 = 0 := by unfold z2Add; dsimp only [r]; omega
    have hdiv := four_mul_z2Q_div2 ha2 hb2
    have huz : z2Q uz = z2Q z := by
      zify; rw [z2Q_cast, z2Q_cast]
      rcases hu with rfl | rfl <;> (dsimp only [uz, z2Mul]; ring)
    have hr : z2Q r ≤ 3 := by
      have ha : uz.a % 2 = 0 ∨ uz.a % 2 = 1 := by omega
      have hb : uz.b % 2 = 0 ∨ uz.b % 2 = 1 := by omega
      have hrc : (z2Q r : ℤ) = (uz.a % 2) ^ 2 + 2 * (uz.b % 2) ^ 2 := z2Q_cast r
      rcases ha with h | h <;> rcases hb with k | k <;> (rw [h, k] at hrc; norm_num at hrc; omega)
    have hle : z2Q (z2Add uz r) ≤ 2 * z2Q uz + 2 * z2Q r := by
      zify; rw [z2Q_cast, z2Q_cast, z2Q_cast]; unfold z2Add; dsimp only
      nlinarith [sq_nonneg (uz.a - r.a), sq_nonneg (uz.b - r.b)]
    change z2Q ⟨(z2Add uz r).a / 2, (z2Add uz r).b / 2⟩ < z2Q z
    omega

/-- The exact `9`-point ball `{z : ZSqrt2Int | z2Q z ≤ 3}`. -/
def z2Ball3 : List ZSqrt2Int :=
  [⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨1, 1⟩]

theorem z2Ball3_length : z2Ball3.length = 9 := rfl

theorem mem_z2Ball3_of_Q_le_three {z : ZSqrt2Int} (h : z2Q z ≤ 3) : z ∈ z2Ball3 := by
  have hZ : z.a ^ 2 + 2 * z.b ^ 2 ≤ 3 := by have hc := z2Q_cast z; omega
  have hb_lo : -1 ≤ z.b := by nlinarith [sq_nonneg z.a]
  have hb_hi : z.b ≤ 1 := by nlinarith [sq_nonneg z.a]
  have ha_lo : -1 ≤ z.a := by nlinarith [sq_nonneg z.b]
  have ha_hi : z.a ≤ 1 := by nlinarith [sq_nonneg z.b]
  rcases z with ⟨a, b⟩; dsimp only at *
  interval_cases b <;> interval_cases a <;> decide

private theorem z2Ball3_minus1 :
    z2Ball3.all (fun z => decide (z2Iter2 ⟨-1, 0⟩ 3 z = z2Zero)) = true := rfl

private theorem z2Ball3_plus1 :
    z2Ball3.all (fun z =>
      let w := z2Iter2 ⟨1, 0⟩ 2 z
      decide (w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 1⟩)) = true := rfl

/-- **Theorem 3.1 (`z2_units_pm1_global_classification`)**:
Units `u = ±1` on `ℤ[√2]` (`π = 2`) contract for ALL `Q_2 ≥ 4` onto the `9`-pt ball `{Q_2 ≤ 3}`:
- `u = -1`: EVERY `z : ZSqrt2Int` reaches the UNIQUE fixed point `(0, 0)`;
- `u = +1`: EVERY `z : ZSqrt2Int` reaches one of the four fixed points `{(0, 0), (1, 0), (0, 1), (1, 1)}`. -/
theorem z2_units_pm1_global_classification :
    (∀ z : ZSqrt2Int, ∃ k, z2Iter2 ⟨-1, 0⟩ k z = z2Zero) ∧
    (∀ z : ZSqrt2Int, ∃ k,
      let w := z2Iter2 ⟨1, 0⟩ k z
      w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 1⟩) ∧
    (z2Step2 ⟨1, 0⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧ z2Step2 ⟨1, 0⟩ ⟨1, 0⟩ = ⟨1, 0⟩ ∧
      z2Step2 ⟨1, 0⟩ ⟨0, 1⟩ = ⟨0, 1⟩ ∧ z2Step2 ⟨1, 0⟩ ⟨1, 1⟩ = ⟨1, 1⟩) := by
  have hdesc : ∀ u, (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) → ∀ n z, z2Q z ≤ n →
      ∃ k, z2Q (z2Iter2 u k z) ≤ 3 := by
    intro u hu n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hzn
      by_cases h3 : z2Q z ≤ 3
      · exact ⟨0, h3⟩
      · have hlt := z2Step2_unit_pm1_norm_lt hu z (by omega)
        obtain ⟨k, hk⟩ := ih (z2Q (z2Step2 u z)) (by omega) (z2Step2 u z) (le_refl _)
        exact ⟨k + 1, by unfold z2Iter2 at hk ⊢; rw [Function.iterate_succ_apply]; exact hk⟩
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨-1, 0⟩ (Or.inr rfl) (z2Q z) z (le_refl _)
    have h3 := of_decide_eq_true (List.all_eq_true.mp z2Ball3_minus1 _ (mem_z2Ball3_of_Q_le_three hk1))
    exact ⟨3 + k1, by unfold z2Iter2 at h3 ⊢; rw [Function.iterate_add_apply]; exact h3⟩
  · intro z
    obtain ⟨k1, hk1⟩ := hdesc ⟨1, 0⟩ (Or.inl rfl) (z2Q z) z (le_refl _)
    have h2 := of_decide_eq_true (List.all_eq_true.mp z2Ball3_plus1 _ (mem_z2Ball3_of_Q_le_three hk1))
    exact ⟨2 + k1, by unfold z2Iter2 at h2 ⊢; rw [Function.iterate_add_apply]; exact h2⟩

/-! ### 3B. Certified Chiral Galois Asymmetry (`u = 1 + √2`: `8` Cycles / `23`-Cycle vs `u = 1 - √2`: `5` Cycles / Max `4`) -/

/-- The `8` canonical cycle representatives for `u = 1 + √2` (`π = 2`). -/
def isZ2PlusCycleRep (z : ZSqrt2Int) : Bool :=
  (z == ⟨-3, -2⟩) || (z == ⟨-2, -1⟩) || (z == ⟨-1, -1⟩) || (z == ⟨0, 0⟩) ||
  (z == ⟨1, 1⟩) || (z == ⟨7, 5⟩) || (z == ⟨-26, -18⟩) || (z == ⟨24, 17⟩)

/-- The `5` canonical cycle representatives for `u = 1 - √2` (`π = 2`). -/
def isZ2MinusCycleRep (z : ZSqrt2Int) : Bool :=
  (z == ⟨-1, 1⟩) || (z == ⟨0, 0⟩) || (z == ⟨1, 0⟩) || (z == ⟨2, -1⟩) || (z == ⟨-8, 6⟩)

def checkZ2Reaches (u : ZSqrt2Int) (isRep : ZSqrt2Int → Bool) : ℕ → ZSqrt2Int → Bool
  | 0, z => isRep z
  | fuel + 1, z => if isRep z then true else checkZ2Reaches u isRep fuel (z2Step2 u z)

private theorem checkZ2Reaches_sound {u : ZSqrt2Int} {isRep : ZSqrt2Int → Bool} :
    ∀ fuel z, checkZ2Reaches u isRep fuel z = true →
      ∃ k ≤ fuel, isRep (z2Iter2 u k z) = true := by
  intro fuel
  induction fuel with
  | zero => intro z h; exact ⟨0, le_refl _, h⟩
  | succ fuel ih =>
    intro z h
    unfold checkZ2Reaches at h
    split_ifs at h with hrep
    · exact ⟨0, Nat.zero_le _, hrep⟩
    · obtain ⟨k, hk, hdone⟩ := ih (z2Step2 u z) h
      exact ⟨k + 1, by omega, by simpa [z2Iter2, Function.iterate_succ_apply] using hdone⟩

private def checkZ2Box10Rows (u : ZSqrt2Int) (isRep : ZSqrt2Int → Bool) (fuel aStart rows : ℕ) : Bool :=
  forallNat (fun d =>
    forallNat (fun ib =>
      checkZ2Reaches u isRep fuel ⟨((aStart + d : ℕ) : ℤ) - 10, (ib : ℤ) - 10⟩) 21) rows

private theorem checkZ2Box10Rows_sound {u : ZSqrt2Int} {isRep : ZSqrt2Int → Bool}
    {fuel aStart rows : ℕ} (h : checkZ2Box10Rows u isRep fuel aStart rows = true)
    {a b : ℤ} (ha_lo : (aStart : ℤ) - 10 ≤ a) (ha_hi : a < ((aStart + rows : ℕ) : ℤ) - 10)
    (hb1 : -10 ≤ b) (hb2 : b ≤ 10) :
    checkZ2Reaches u isRep fuel ⟨a, b⟩ = true := by
  have hd_cast : ((a + 10 - (aStart : ℤ)).toNat : ℤ) = a + 10 - (aStart : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have hb_cast : ((b + 10).toNat : ℤ) = b + 10 := Int.toNat_of_nonneg (by omega)
  have h1 := forallNat_sound rows h (a + 10 - (aStart : ℤ)).toNat (by omega)
  have h2 := forallNat_sound 21 h1 (b + 10).toNat (by omega)
  have heq : (⟨(((aStart + (a + 10 - (aStart : ℤ)).toNat : ℕ) : ℤ) - 10),
      (((b + 10).toNat : ℤ) - 10)⟩ : ZSqrt2Int) = ⟨a, b⟩ := by
    ext <;> dsimp only <;> omega
  rw [heq] at h2
  exact h2

private theorem cert_z2_plus_box0 : checkZ2Box10Rows ⟨1, 1⟩ isZ2PlusCycleRep 12 0 7 = true := rfl
private theorem cert_z2_plus_box1 : checkZ2Box10Rows ⟨1, 1⟩ isZ2PlusCycleRep 12 7 7 = true := rfl
private theorem cert_z2_plus_box2 : checkZ2Box10Rows ⟨1, 1⟩ isZ2PlusCycleRep 12 14 7 = true := rfl

private theorem cert_z2_minus_box0 : checkZ2Box10Rows ⟨1, -1⟩ isZ2MinusCycleRep 25 0 7 = true := rfl
private theorem cert_z2_minus_box1 : checkZ2Box10Rows ⟨1, -1⟩ isZ2MinusCycleRep 25 7 7 = true := rfl
private theorem cert_z2_minus_box2 : checkZ2Box10Rows ⟨1, -1⟩ isZ2MinusCycleRep 25 14 7 = true := rfl

/-- **Theorem 3.2 (`z2_chiral_galois_asymmetry_certified`)**:
Certified chiral Galois asymmetry on `ℤ[√2]` (`π = 2`, reps `{0, 1, √2, 1 + √2}`):
1. Broken Galois equivariance: `z2Conj (T_{1+√2}(1)) ≠ T_{1-√2}(z2Conj 1)` (rep `1 + √2 ≠ 1 - √2`);
2. `u = 1 + √2`: ALL `8` certified cycles (`4` fixed `(-3,-2), (-2,-1), (-1,-1), (0,0)` + minimal
   `3`-cycle `(1, 1)`, `4`-cycle `(7, 5)`, `5`-cycle `(-26, -18)`, and **`23`-cycle `(24, 17)`**) +
   exhaustive `[-10, 10]²` (`441` points) convergence in `≤ 12` steps;
3. `u = 1 - √2`: ALL `5` certified cycles (`4` fixed `(-1, 1), (0, 0), (1, 0), (2, -1)` + minimal
   `4`-cycle `(-8, 6)`) + exhaustive `[-10, 10]²` (`441` points) convergence in `≤ 25` steps! -/
theorem z2_chiral_galois_asymmetry_certified :
    (z2Conj (z2Step2 ⟨1, 1⟩ ⟨1, 0⟩) ≠ z2Step2 ⟨1, -1⟩ (z2Conj ⟨1, 0⟩)) ∧
    -- u = 1 + √2: 8 certified cycles (4 fixed + 3, 4, 5, 23-cycles) + [-10, 10]^2 box
    ((z2Step2 ⟨1, 1⟩ ⟨-3, -2⟩ = ⟨-3, -2⟩ ∧ z2Step2 ⟨1, 1⟩ ⟨-2, -1⟩ = ⟨-2, -1⟩ ∧
        z2Step2 ⟨1, 1⟩ ⟨-1, -1⟩ = ⟨-1, -1⟩ ∧ z2Step2 ⟨1, 1⟩ ⟨0, 0⟩ = ⟨0, 0⟩) ∧
      (z2Iter2 ⟨1, 1⟩ 3 ⟨1, 1⟩ = ⟨1, 1⟩ ∧ ∀ k, 0 < k → k < 3 → z2Iter2 ⟨1, 1⟩ k ⟨1, 1⟩ ≠ ⟨1, 1⟩) ∧
      (z2Iter2 ⟨1, 1⟩ 4 ⟨7, 5⟩ = ⟨7, 5⟩ ∧ ∀ k, 0 < k → k < 4 → z2Iter2 ⟨1, 1⟩ k ⟨7, 5⟩ ≠ ⟨7, 5⟩) ∧
      (z2Iter2 ⟨1, 1⟩ 5 ⟨-26, -18⟩ = ⟨-26, -18⟩ ∧ ∀ k, 0 < k → k < 5 → z2Iter2 ⟨1, 1⟩ k ⟨-26, -18⟩ ≠ ⟨-26, -18⟩) ∧
      (z2Iter2 ⟨1, 1⟩ 23 ⟨24, 17⟩ = ⟨24, 17⟩ ∧ ∀ k, 0 < k → k < 23 → z2Iter2 ⟨1, 1⟩ k ⟨24, 17⟩ ≠ ⟨24, 17⟩) ∧
      (∀ a b : ℤ, -10 ≤ a → a ≤ 10 → -10 ≤ b → b ≤ 10 →
        ∃ k ≤ 12, isZ2PlusCycleRep (z2Iter2 ⟨1, 1⟩ k ⟨a, b⟩) = true)) ∧
    -- u = 1 - √2: 5 certified cycles (4 fixed + 4-cycle) + [-10, 10]^2 box
    ((z2Step2 ⟨1, -1⟩ ⟨-1, 1⟩ = ⟨-1, 1⟩ ∧ z2Step2 ⟨1, -1⟩ ⟨0, 0⟩ = ⟨0, 0⟩ ∧
        z2Step2 ⟨1, -1⟩ ⟨1, 0⟩ = ⟨1, 0⟩ ∧ z2Step2 ⟨1, -1⟩ ⟨2, -1⟩ = ⟨2, -1⟩) ∧
      (z2Iter2 ⟨1, -1⟩ 4 ⟨-8, 6⟩ = ⟨-8, 6⟩ ∧ ∀ k, 0 < k → k < 4 → z2Iter2 ⟨1, -1⟩ k ⟨-8, 6⟩ ≠ ⟨-8, 6⟩) ∧
      (∀ a b : ℤ, -10 ≤ a → a ≤ 10 → -10 ≤ b → b ≤ 10 →
        ∃ k ≤ 25, isZ2MinusCycleRep (z2Iter2 ⟨1, -1⟩ k ⟨a, b⟩) = true)) := by
  refine ⟨by decide,
    ⟨⟨rfl, rfl, rfl, rfl⟩,
     checkMinPeriod_sound (z2Step2 ⟨1, 1⟩) (by decide) (by rfl),
     checkMinPeriod_sound (z2Step2 ⟨1, 1⟩) (by decide) (by rfl),
     checkMinPeriod_sound (z2Step2 ⟨1, 1⟩) (by decide) (by rfl),
     checkMinPeriod_sound (z2Step2 ⟨1, 1⟩) (by decide) (by rfl), ?_⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩,
     checkMinPeriod_sound (z2Step2 ⟨1, -1⟩) (by decide) (by rfl), ?_⟩⟩
  · intro a b ha1 ha2 hb1 hb2
    have hok : checkZ2Reaches ⟨1, 1⟩ isZ2PlusCycleRep 12 ⟨a, b⟩ = true := by
      by_cases h0 : a < -3
      · exact checkZ2Box10Rows_sound cert_z2_plus_box0 (by omega) (by omega) hb1 hb2
      · by_cases h1 : a < 4
        · exact checkZ2Box10Rows_sound cert_z2_plus_box1 (by omega) (by omega) hb1 hb2
        · exact checkZ2Box10Rows_sound cert_z2_plus_box2 (by omega) (by omega) hb1 hb2
    exact checkZ2Reaches_sound 12 ⟨a, b⟩ hok
  · intro a b ha1 ha2 hb1 hb2
    have hok : checkZ2Reaches ⟨1, -1⟩ isZ2MinusCycleRep 25 ⟨a, b⟩ = true := by
      by_cases h0 : a < -3
      · exact checkZ2Box10Rows_sound cert_z2_minus_box0 (by omega) (by omega) hb1 hb2
      · by_cases h1 : a < 4
        · exact checkZ2Box10Rows_sound cert_z2_minus_box1 (by omega) (by omega) hb1 hb2
        · exact checkZ2Box10Rows_sound cert_z2_minus_box2 (by omega) (by omega) hb1 hb2
    exact checkZ2Reaches_sound 25 ⟨a, b⟩ hok

/-! ### 3C. Supercritical Ramified `π = √2` Unconditional Arbitrary-Length Exponential Escape -/

private theorem z2StepSqrt2_lift (w : ZSqrt2Int) :
    z2StepSqrt2 ⟨1, 1⟩ (z2Add ⟨-1, 0⟩ (z2Mul z2Sqrt2 w)) =
      z2Add ⟨-1, 0⟩ (z2Mul ⟨1, 1⟩ w) := by
  unfold z2StepSqrt2 z2Add z2Mul z2Sqrt2
  have hodd : ¬ (-1 + (0 * w.a + 2 * 1 * w.b)) % 2 = 0 := by omega
  simp only [hodd, ↓reduceIte]
  ext <;> dsimp only <;> omega

private theorem z2Pow_one_add_sq2_pos (n : ℕ) :
    0 < (z2Pow ⟨1, 1⟩ n).a ∧ 0 ≤ (z2Pow ⟨1, 1⟩ n).b ∧
    (1 ≤ n → 0 < (z2Pow ⟨1, 1⟩ n).b) := by
  induction n with
  | zero => exact ⟨by decide, by decide, fun h => by omega⟩
  | succ n ih =>
    unfold z2Pow z2Mul; dsimp only
    rcases ih with ⟨ha, hb, _⟩
    exact ⟨by nlinarith, by nlinarith, fun _ => by nlinarith⟩

private theorem z2Mul_comm (z w : ZSqrt2Int) : z2Mul z w = z2Mul w z := by
  ext <;> simp [z2Mul] <;> ring

private theorem z2Mul_assoc (x y z : ZSqrt2Int) : z2Mul (z2Mul x y) z = z2Mul x (z2Mul y z) := by
  ext <;> simp [z2Mul] <;> ring

private theorem z2Q_mul_sqrt2 (z : ZSqrt2Int) : z2Q (z2Mul z2Sqrt2 z) = 2 * z2Q z := by
  zify; rw [z2Q_cast, z2Q_cast]; unfold z2Mul z2Sqrt2; dsimp only; ring

private theorem z2Mul_pos_pos {x y : ZSqrt2Int} (hx : 0 ≤ x.a ∧ 0 ≤ x.b)
    (hy : 0 ≤ y.a ∧ 0 ≤ y.b) : 0 ≤ (z2Mul x y).a ∧ 0 ≤ (z2Mul x y).b := by
  unfold z2Mul; dsimp only; exact ⟨by nlinarith, by nlinarith⟩

private theorem z2Pow_succ (u : ZSqrt2Int) (n : ℕ) : z2Pow u (n + 1) = z2Mul u (z2Pow u n) := rfl

private theorem z2Pow_sqrt2_nonneg (m : ℕ) :
    0 ≤ (z2Pow z2Sqrt2 m).a ∧ 0 ≤ (z2Pow z2Sqrt2 m).b ∧
    1 ≤ (z2Pow z2Sqrt2 m).a + (z2Pow z2Sqrt2 m).b := by
  induction m with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ m ih =>
    have ha' : (z2Pow z2Sqrt2 (m + 1)).a = 2 * (z2Pow z2Sqrt2 m).b := by
      rw [z2Pow_succ]; unfold z2Mul; dsimp only; change 0 * _ + 2 * 1 * _ = _; ring
    have hb' : (z2Pow z2Sqrt2 (m + 1)).b = (z2Pow z2Sqrt2 m).a := by
      rw [z2Pow_succ]; unfold z2Mul; dsimp only; change 0 * _ + 1 * _ = _; ring
    rcases ih with ⟨ha, hb, hs⟩
    exact ⟨by omega, by omega, by omega⟩

/-- **Theorem 3.3 (`z2_supercritical_sqrt2_arbitrary_escape`)**:
Under ramified supercritical `π = √2` (`z2StepSqrt2`) with `u = 1 + √2`, for EVERY `k ≥ 1`,
`z₀ := (-1, 0) + (√2)^k · (1 + √2)^k` satisfies exact orbit
`z2IterSqrt2 (1 + √2) j z₀ = (-1, 0) + (√2)^{k - j} · (1 + √2)^{k + j}` for all `j ≤ k`
with STRICT quadratic-form growth `∀ j < k, z2Q (T^j z₀) < z2Q (T^{j + 1} z₀)`! -/
theorem z2_supercritical_sqrt2_arbitrary_escape (k : ℕ) (hk : 1 ≤ k) :
    let z₀ := z2Add ⟨-1, 0⟩ (z2Mul (z2Pow z2Sqrt2 k) (z2Pow ⟨1, 1⟩ k))
    (∀ j ≤ k, z2IterSqrt2 ⟨1, 1⟩ j z₀ =
      z2Add ⟨-1, 0⟩ (z2Mul (z2Pow z2Sqrt2 (k - j)) (z2Pow ⟨1, 1⟩ (k + j)))) ∧
    (∀ j < k, z2Q (z2IterSqrt2 ⟨1, 1⟩ j z₀) < z2Q (z2IterSqrt2 ⟨1, 1⟩ (j + 1) z₀)) := by
  intro z₀
  have horb : ∀ j ≤ k, z2IterSqrt2 ⟨1, 1⟩ j z₀ =
      z2Add ⟨-1, 0⟩ (z2Mul (z2Pow z2Sqrt2 (k - j)) (z2Pow ⟨1, 1⟩ (k + j))) := by
    intro j
    induction j with
    | zero => intro _; simp [z2IterSqrt2, z₀]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      rw [hsub] at hprev
      unfold z2IterSqrt2; rw [Function.iterate_succ_apply']
      change z2StepSqrt2 ⟨1, 1⟩ (z2IterSqrt2 ⟨1, 1⟩ j z₀) = _
      rw [hprev]
      have hassoc : z2Mul (z2Pow z2Sqrt2 (k - (j + 1) + 1)) (z2Pow ⟨1, 1⟩ (k + j)) =
          z2Mul z2Sqrt2 (z2Mul (z2Pow z2Sqrt2 (k - (j + 1))) (z2Pow ⟨1, 1⟩ (k + j))) := by
        rw [z2Pow_succ]; exact z2Mul_assoc _ _ _
      rw [hassoc, z2StepSqrt2_lift]
      have hswap : z2Mul ⟨1, 1⟩ (z2Mul (z2Pow z2Sqrt2 (k - (j + 1))) (z2Pow ⟨1, 1⟩ (k + j))) =
          z2Mul (z2Pow z2Sqrt2 (k - (j + 1))) (z2Pow ⟨1, 1⟩ (k + (j + 1))) := by
        rw [← z2Mul_assoc, z2Mul_comm ⟨1, 1⟩, z2Mul_assoc,
            show k + (j + 1) = (k + j) + 1 by omega]; rfl
      rw [hswap]
  refine ⟨horb, ?_⟩
  intro j hj
  rw [horb j (le_of_lt hj), horb (j + 1) (by omega)]
  have hsub : k - j = (k - (j + 1)) + 1 := by omega
  rw [hsub]
  set W := z2Mul (z2Pow z2Sqrt2 (k - (j + 1))) (z2Pow ⟨1, 1⟩ (k + j))
  have hL : z2Mul (z2Pow z2Sqrt2 (k - (j + 1) + 1)) (z2Pow ⟨1, 1⟩ (k + j)) = z2Mul z2Sqrt2 W := by
    rw [z2Pow_succ]; exact z2Mul_assoc _ _ _
  have hR : z2Mul (z2Pow z2Sqrt2 (k - (j + 1))) (z2Pow ⟨1, 1⟩ (k + (j + 1))) = z2Mul ⟨1, 1⟩ W := by
    rw [show k + (j + 1) = (k + j) + 1 by omega, z2Pow_succ,
        ← z2Mul_assoc, z2Mul_comm _ ⟨1, 1⟩, z2Mul_assoc]
  rw [hL, hR]
  -- W.a >= 1 and W.b >= 1 since k + j >= 1!
  have hWa_pos : 1 ≤ W.a ∧ 1 ≤ W.b := by
    have ⟨s1, s2, hs⟩ := z2Pow_sqrt2_nonneg (k - (j + 1))
    have ⟨u1, _, u2⟩ := z2Pow_one_add_sq2_pos (k + j)
    have hu2 : 0 < (z2Pow ⟨1, 1⟩ (k + j)).b := u2 (by omega)
    dsimp only [W, z2Mul]
    constructor <;> nlinarith
  -- Direct pure-Z comparison: Q(-1 + (1+√2)W) - Q(-1 + √2 W)
  -- = ((W.a + 2 W.b - 1)^2 + 2(W.a + W.b)^2) - ((2 W.b - 1)^2 + 2 W.a^2)
  -- = W.a^2 + 4 W.a W.b - 2 W.a + 4 W.a W.b + 2 W.b^2 = W.a^2 + 8 W.a W.b + 2 W.b^2 - 2 W.a > 0!
  zify
  rw [z2Q_cast, z2Q_cast]
  unfold z2Add z2Mul z2Sqrt2; dsimp only
  nlinarith

end RealQuadraticZSqrt2

/-!
## §4. Full `2×2` Integer Matrix `M_2(ℤ)` & `UT_2(ℤ)` Spectral-Radius Dichotomy (`ρ < 2` vs `ρ > 2`)
-/

section IntegerMatrixCollatz

/-- `2×2` integer matrix `[[a, b], [c, d]] ∈ M_2(ℤ)`. -/
@[ext]
structure Mat2Int where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

def mat2Zero : Mat2Int := ⟨0, 0, 0, 0⟩
def mat2One : Mat2Int := ⟨1, 0, 0, 1⟩
def mat2Add (A B : Mat2Int) : Mat2Int := ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩
def mat2Scale (k : ℤ) (A : Mat2Int) : Mat2Int := ⟨k * A.a, k * A.b, k * A.c, k * A.d⟩
def mat2Mul (U A : Mat2Int) : Mat2Int :=
  ⟨U.a * A.a + U.b * A.c, U.a * A.b + U.b * A.d,
   U.c * A.a + U.d * A.c, U.c * A.b + U.d * A.d⟩

def mat2Pow (U : Mat2Int) : ℕ → Mat2Int
  | 0 => mat2One
  | k + 1 => mat2Mul U (mat2Pow U k)

/-- Standard mod-`(2)` Collatz step on `M_2(ℤ)` with multiplier matrix `U`:
`A / 2` if `2 ∣ A` entrywise, else `(U * A + (U * A mod 2)) / 2`. -/
def mat2Step (U A : Mat2Int) : Mat2Int :=
  if A.a % 2 = 0 ∧ A.b % 2 = 0 ∧ A.c % 2 = 0 ∧ A.d % 2 = 0 then
    ⟨A.a / 2, A.b / 2, A.c / 2, A.d / 2⟩
  else
    let UA := mat2Mul U A
    ⟨(UA.a + UA.a % 2) / 2, (UA.b + UA.b % 2) / 2,
     (UA.c + UA.c % 2) / 2, (UA.d + UA.d % 2) / 2⟩

def mat2Iter (U : Mat2Int) (k : ℕ) (A : Mat2Int) : Mat2Int :=
  (mat2Step U)^[k] A

/-- The five canonical multiplier matrices spanning the spectral-radius dichotomy `ρ(U) < 2` vs `ρ(U) > 2`. -/
def mat2Uni : Mat2Int := ⟨1, 1, 0, 1⟩     -- Unipotent shear, ρ = 1 < 2
def mat2Fib : Mat2Int := ⟨1, 1, 1, 0⟩     -- Fibonacci GL_2(ℤ), ρ = φ < 2
def mat2Rot : Mat2Int := ⟨0, -1, 1, 1⟩    -- Order-6 rotation, ρ = 1 < 2
def mat2UT  : Mat2Int := ⟨3, 1, 0, 1⟩     -- UT_2(ℤ) shear, ρ = 3 > 2
def mat2SL2 : Mat2Int := ⟨2, 1, 1, 1⟩     -- Hyperbolic SL_2(ℤ), ρ = φ² > 2

/-- Helper embedding any coordinate-bounded subset of `M_2(ℤ)` into a finite `Finset Mat2Int`. -/
private def mat2Box (M : ℤ) : Finset Mat2Int :=
  let I := Finset.Icc (-M) M
  ((I ×ˢ I) ×ˢ (I ×ˢ I)).image (fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩)

private theorem mem_mat2Box {M : ℤ} {A : Mat2Int}
    (ha : -M ≤ A.a ∧ A.a ≤ M) (hb : -M ≤ A.b ∧ A.b ≤ M)
    (hc : -M ≤ A.c ∧ A.c ≤ M) (hd : -M ≤ A.d ∧ A.d ≤ M) :
    A ∈ mat2Box M := by
  unfold mat2Box
  rw [Finset.mem_image]
  refine ⟨((A.a, A.b), (A.c, A.d)), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩

private theorem mat2_eventually_periodic_of_coord_bound (f : Mat2Int → Mat2Int) (M : ℤ)
    (hentry : ∀ A : Mat2Int, ∃ k : ℕ,
      let B := (f^[k]) A
      (-M ≤ B.a ∧ B.a ≤ M) ∧ (-M ≤ B.b ∧ B.b ≤ M) ∧ (-M ≤ B.c ∧ B.c ≤ M) ∧ (-M ≤ B.d ∧ B.d ≤ M)) :
    ∀ A : Mat2Int, ∃ k p : ℕ, 1 ≤ p ∧ (f^[k + p]) A = (f^[k]) A :=
  eventually_periodic_of_finset_entry f (mat2Box M) fun A => by
    obtain ⟨k, h⟩ := hentry A
    exact ⟨k, mem_mat2Box h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/-! ### 4A. Subcritical Unipotent Shear `U_uni = [[1, 1], [0, 1]]` (`ρ = 1 < 2`) -/

/-- Pure-`ℤ` quadratic Lyapunov form `Q_uni(A) := a² + b² + 4(c² + d²)` for `U_uni = [[1, 1], [0, 1]]`. -/
def mat2QUni (A : Mat2Int) : ℕ :=
  (A.a ^ 2 + A.b ^ 2 + 4 * (A.c ^ 2 + A.d ^ 2)).natAbs

theorem mat2QUni_cast (A : Mat2Int) :
    (mat2QUni A : ℤ) = A.a ^ 2 + A.b ^ 2 + 4 * (A.c ^ 2 + A.d ^ 2) :=
  Int.natAbs_of_nonneg (by positivity)

theorem mat2QUni_sos (A : Mat2Int) :
    7 * (mat2QUni A : ℤ) - 4 * (mat2QUni (mat2Mul mat2Uni A) : ℤ) =
      2 * (A.a - 2 * A.c) ^ 2 + A.a ^ 2 + 2 * (A.b - 2 * A.d) ^ 2 + A.b ^ 2 := by
  rw [mat2QUni_cast, mat2QUni_cast]; unfold mat2Mul mat2Uni; dsimp only; ring

private theorem four_mul_mat2QUni_div2 {A : Mat2Int}
    (ha : A.a % 2 = 0) (hb : A.b % 2 = 0) (hc : A.c % 2 = 0) (hd : A.d % 2 = 0) :
    4 * mat2QUni ⟨A.a / 2, A.b / 2, A.c / 2, A.d / 2⟩ = mat2QUni A := by
  zify; rw [mat2QUni_cast, mat2QUni_cast]; dsimp only
  have h1 : 2 * (A.a / 2) = A.a := by omega
  have h2 : 2 * (A.b / 2) = A.b := by omega
  have h3 : 2 * (A.c / 2) = A.c := by omega
  have h4 : 2 * (A.d / 2) = A.d := by omega
  calc 4 * ((A.a / 2) ^ 2 + (A.b / 2) ^ 2 + 4 * ((A.c / 2) ^ 2 + (A.d / 2) ^ 2))
      = (2 * (A.a / 2)) ^ 2 + (2 * (A.b / 2)) ^ 2 +
          4 * ((2 * (A.c / 2)) ^ 2 + (2 * (A.d / 2)) ^ 2) := by ring
    _ = A.a ^ 2 + A.b ^ 2 + 4 * (A.c ^ 2 + A.d ^ 2) := by rw [h1, h2, h3, h4]

/-- **Theorem 4.1 (`mat2_unipotent_global_contraction`)**:
For unipotent shear `U_uni = [[1, 1], [0, 1]]` (`ρ = 1 < 2`):
1. `8 * mat2QUni (T A) ≤ 7 * mat2QUni A + 40` (strict descent for ALL `Q_uni ≥ 41`, `15/16`-decay for `Q_uni ≥ 80`);
2. EVERY `A : Mat2Int` enters `{Q_uni ≤ 40}` in `≤ 16 · Nat.log 2 (Q_uni A + 1) + 40` steps;
3. EVERY orbit in `M_2(ℤ)` is unconditionally eventually periodic (ZERO escaping orbits!). -/
theorem mat2_unipotent_global_contraction :
    (∀ A : Mat2Int, 8 * mat2QUni (mat2Step mat2Uni A) ≤ 7 * mat2QUni A + 40) ∧
    (∀ A : Mat2Int, ∃ k ≤ 16 * Nat.log 2 (mat2QUni A + 1) + 40,
      mat2QUni (mat2Iter mat2Uni k A) ≤ 40) ∧
    (∀ A : Mat2Int, ∃ k p : ℕ, 1 ≤ p ∧ mat2Iter mat2Uni (k + p) A = mat2Iter mat2Uni k A) := by
  have hstep : ∀ A : Mat2Int, 8 * mat2QUni (mat2Step mat2Uni A) ≤ 7 * mat2QUni A + 40 := by
    intro A
    unfold mat2Step
    split_ifs with h2
    · have hdiv := four_mul_mat2QUni_div2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2; omega
    · dsimp only
      set UA := mat2Mul mat2Uni A
      set R : Mat2Int := ⟨UA.a % 2, UA.b % 2, UA.c % 2, UA.d % 2⟩
      have ha2 : (mat2Add UA R).a % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hb2 : (mat2Add UA R).b % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hc2 : (mat2Add UA R).c % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hd2 : (mat2Add UA R).d % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hdiv := four_mul_mat2QUni_div2 ha2 hb2 hc2 hd2
      have hsos : 4 * mat2QUni UA ≤ 7 * mat2QUni A := by
        zify; have h := mat2QUni_sos A
        nlinarith [sq_nonneg (A.a - 2 * A.c), sq_nonneg A.a, sq_nonneg (A.b - 2 * A.d), sq_nonneg A.b]
      have hR : mat2QUni R ≤ 10 := by
        have hrc : (mat2QUni R : ℤ) = (UA.a % 2) ^ 2 + (UA.b % 2) ^ 2 +
            4 * ((UA.c % 2) ^ 2 + (UA.d % 2) ^ 2) := mat2QUni_cast R
        have h1 : (UA.a % 2) ^ 2 ≤ 1 := by
          have : UA.a % 2 = 0 ∨ UA.a % 2 = 1 := by omega
          rcases this with h | h <;> rw [h] <;> norm_num
        have h2' : (UA.b % 2) ^ 2 ≤ 1 := by
          have : UA.b % 2 = 0 ∨ UA.b % 2 = 1 := by omega
          rcases this with h | h <;> rw [h] <;> norm_num
        have h3 : (UA.c % 2) ^ 2 ≤ 1 := by
          have : UA.c % 2 = 0 ∨ UA.c % 2 = 1 := by omega
          rcases this with h | h <;> rw [h] <;> norm_num
        have h4 : (UA.d % 2) ^ 2 ≤ 1 := by
          have : UA.d % 2 = 0 ∨ UA.d % 2 = 1 := by omega
          rcases this with h | h <;> rw [h] <;> norm_num
        omega
      have hyoung : mat2QUni (mat2Add UA R) ≤ 2 * mat2QUni UA + 2 * mat2QUni R := by
        zify; rw [mat2QUni_cast, mat2QUni_cast, mat2QUni_cast]; unfold mat2Add; dsimp only
        nlinarith [sq_nonneg (UA.a - R.a), sq_nonneg (UA.b - R.b),
                   sq_nonneg (UA.c - R.c), sq_nonneg (UA.d - R.d)]
      change 8 * mat2QUni ⟨(mat2Add UA R).a / 2, (mat2Add UA R).b / 2,
          (mat2Add UA R).c / 2, (mat2Add UA R).d / 2⟩ ≤ 7 * mat2QUni A + 40
      omega
  have hentry : ∀ A : Mat2Int, ∃ k ≤ 16 * Nat.log 2 (mat2QUni A + 1) + 40,
      mat2QUni (mat2Iter mat2Uni k A) ≤ 40 := by
    intro A
    obtain ⟨k, hk, hlt⟩ := log_descent_of_decay (mat2Step mat2Uni) mat2QUni 41 80 (by decide) (by decide)
      (fun B h41 _ => by have := hstep B; omega)
      (fun B h80 => by have := hstep B; omega) A
    exact ⟨k, by omega, by unfold mat2Iter; omega⟩
  refine ⟨hstep, hentry, ?_⟩
  refine mat2_eventually_periodic_of_coord_bound (mat2Step mat2Uni) 7 ?_
  intro A
  obtain ⟨k, _, hk⟩ := hentry A
  refine ⟨k, ?_⟩
  set B := (mat2Step mat2Uni)^[k] A
  change mat2QUni B ≤ 40 at hk
  have hZ : B.a ^ 2 + B.b ^ 2 + 4 * (B.c ^ 2 + B.d ^ 2) ≤ 40 := by
    have hc := mat2QUni_cast B; omega
  exact ⟨⟨by nlinarith [sq_nonneg B.b, sq_nonneg B.c, sq_nonneg B.d],
          by nlinarith [sq_nonneg B.b, sq_nonneg B.c, sq_nonneg B.d]⟩,
         ⟨by nlinarith [sq_nonneg B.a, sq_nonneg B.c, sq_nonneg B.d],
          by nlinarith [sq_nonneg B.a, sq_nonneg B.c, sq_nonneg B.d]⟩,
         ⟨by nlinarith [sq_nonneg B.a, sq_nonneg B.b, sq_nonneg B.d],
          by nlinarith [sq_nonneg B.a, sq_nonneg B.b, sq_nonneg B.d]⟩,
         ⟨by nlinarith [sq_nonneg B.a, sq_nonneg B.b, sq_nonneg B.c],
          by nlinarith [sq_nonneg B.a, sq_nonneg B.b, sq_nonneg B.c]⟩⟩

/-! ### 4B. Subcritical Fibonacci Hyperbolic `U_fib = [[1, 1], [1, 0]]` (`ρ = φ < 2`) -/

/-- Pure-`ℤ` quadratic Lyapunov form `Q_fib(A) := (2 c + a)² + 5 a² + (2 d + b)² + 5 b²`
for `U_fib = [[1, 1], [1, 0]]`. -/
def mat2QFib (A : Mat2Int) : ℕ :=
  ((2 * A.c + A.a) ^ 2 + 5 * A.a ^ 2 + (2 * A.d + A.b) ^ 2 + 5 * A.b ^ 2).natAbs

theorem mat2QFib_cast (A : Mat2Int) :
    (mat2QFib A : ℤ) = (2 * A.c + A.a) ^ 2 + 5 * A.a ^ 2 + (2 * A.d + A.b) ^ 2 + 5 * A.b ^ 2 :=
  Int.natAbs_of_nonneg (by positivity)

theorem mat2QFib_sos (A : Mat2Int) :
    11 * (mat2QFib A : ℤ) - 4 * (mat2QFib (mat2Mul mat2Fib A) : ℤ) =
      5 * (2 * A.c - A.a) ^ 2 + 5 * A.a ^ 2 + 5 * (2 * A.d - A.b) ^ 2 + 5 * A.b ^ 2 := by
  rw [mat2QFib_cast, mat2QFib_cast]; unfold mat2Mul mat2Fib; dsimp only; ring

private theorem four_mul_mat2QFib_div2 {A : Mat2Int}
    (ha : A.a % 2 = 0) (hb : A.b % 2 = 0) (hc : A.c % 2 = 0) (hd : A.d % 2 = 0) :
    4 * mat2QFib ⟨A.a / 2, A.b / 2, A.c / 2, A.d / 2⟩ = mat2QFib A := by
  zify; rw [mat2QFib_cast, mat2QFib_cast]; dsimp only
  have h1 : 2 * (A.a / 2) = A.a := by omega
  have h2 : 2 * (A.b / 2) = A.b := by omega
  have h3 : 2 * (A.c / 2) = A.c := by omega
  have h4 : 2 * (A.d / 2) = A.d := by omega
  calc 4 * ((2 * (A.c / 2) + A.a / 2) ^ 2 + 5 * (A.a / 2) ^ 2 +
            (2 * (A.d / 2) + A.b / 2) ^ 2 + 5 * (A.b / 2) ^ 2)
      = (2 * (2 * (A.c / 2)) + 2 * (A.a / 2)) ^ 2 + 5 * (2 * (A.a / 2)) ^ 2 +
        (2 * (2 * (A.d / 2)) + 2 * (A.b / 2)) ^ 2 + 5 * (2 * (A.b / 2)) ^ 2 := by ring
    _ = (2 * A.c + A.a) ^ 2 + 5 * A.a ^ 2 + (2 * A.d + A.b) ^ 2 + 5 * A.b ^ 2 := by
        rw [h1, h2, h3, h4]

private theorem mat2QFib_add_young (X R : Mat2Int) :
    44 * mat2QFib (mat2Add X R) ≤ 52 * mat2QFib X + 286 * mat2QFib R := by
  zify; rw [mat2QFib_cast, mat2QFib_cast, mat2QFib_cast]; unfold mat2Add; dsimp only
  nlinarith [sq_nonneg (2 * (2 * X.c + X.a) - 11 * (2 * R.c + R.a)),
             sq_nonneg (2 * X.a - 11 * R.a),
             sq_nonneg (2 * (2 * X.d + X.b) - 11 * (2 * R.d + R.b)),
             sq_nonneg (2 * X.b - 11 * R.b)]

/-- **Theorem 4.2 (`mat2_fibonacci_global_contraction`)**:
For Fibonacci hyperbolic `U_fib = [[1, 1], [1, 0]]` (`ρ = φ < 2`):
1. `16 * mat2QFib (T A) ≤ 13 * mat2QFib A + 728` (strict descent for ALL `Q_fib ≥ 243`, `15/16`-decay for `Q_fib ≥ 364`);
2. EVERY `A : Mat2Int` enters `{Q_fib ≤ 242}` in `≤ 16 · Nat.log 2 (Q_fib A + 1) + 122` steps;
3. EVERY orbit in `M_2(ℤ)` is unconditionally eventually periodic (ZERO escaping orbits!). -/
theorem mat2_fibonacci_global_contraction :
    (∀ A : Mat2Int, 16 * mat2QFib (mat2Step mat2Fib A) ≤ 13 * mat2QFib A + 728) ∧
    (∀ A : Mat2Int, ∃ k ≤ 16 * Nat.log 2 (mat2QFib A + 1) + 122,
      mat2QFib (mat2Iter mat2Fib k A) ≤ 242) ∧
    (∀ A : Mat2Int, ∃ k p : ℕ, 1 ≤ p ∧ mat2Iter mat2Fib (k + p) A = mat2Iter mat2Fib k A) := by
  have hstep : ∀ A : Mat2Int, 16 * mat2QFib (mat2Step mat2Fib A) ≤ 13 * mat2QFib A + 728 := by
    intro A
    unfold mat2Step
    split_ifs with h2
    · have hdiv := four_mul_mat2QFib_div2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2; omega
    · dsimp only
      set UA := mat2Mul mat2Fib A
      set R : Mat2Int := ⟨UA.a % 2, UA.b % 2, UA.c % 2, UA.d % 2⟩
      have ha2 : (mat2Add UA R).a % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hb2 : (mat2Add UA R).b % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hc2 : (mat2Add UA R).c % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hd2 : (mat2Add UA R).d % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hdiv := four_mul_mat2QFib_div2 ha2 hb2 hc2 hd2
      have hsos : 4 * mat2QFib UA ≤ 11 * mat2QFib A := by
        zify; have h := mat2QFib_sos A
        nlinarith [sq_nonneg (2 * A.c - A.a), sq_nonneg A.a,
                   sq_nonneg (2 * A.d - A.b), sq_nonneg A.b]
      have hR : mat2QFib R ≤ 28 := by
        have hrc : (mat2QFib R : ℤ) = (2 * (UA.c % 2) + UA.a % 2) ^ 2 + 5 * (UA.a % 2) ^ 2 +
            (2 * (UA.d % 2) + UA.b % 2) ^ 2 + 5 * (UA.b % 2) ^ 2 := mat2QFib_cast R
        have h1 : 0 ≤ UA.a % 2 ∧ UA.a % 2 ≤ 1 := by omega
        have h2' : 0 ≤ UA.b % 2 ∧ UA.b % 2 ≤ 1 := by omega
        have h3 : 0 ≤ UA.c % 2 ∧ UA.c % 2 ≤ 1 := by omega
        have h4 : 0 ≤ UA.d % 2 ∧ UA.d % 2 ≤ 1 := by omega
        nlinarith
      have hyoung := mat2QFib_add_young UA R
      change 16 * mat2QFib ⟨(mat2Add UA R).a / 2, (mat2Add UA R).b / 2,
          (mat2Add UA R).c / 2, (mat2Add UA R).d / 2⟩ ≤ 13 * mat2QFib A + 728
      omega
  have hentry : ∀ A : Mat2Int, ∃ k ≤ 16 * Nat.log 2 (mat2QFib A + 1) + 122,
      mat2QFib (mat2Iter mat2Fib k A) ≤ 242 := by
    intro A
    obtain ⟨k, hk, hlt⟩ := log_descent_of_decay (mat2Step mat2Fib) mat2QFib 243 364 (by decide) (by decide)
      (fun B h243 _ => by have := hstep B; omega)
      (fun B h364 => by have := hstep B; omega) A
    exact ⟨k, by omega, by unfold mat2Iter; omega⟩
  refine ⟨hstep, hentry, ?_⟩
  refine mat2_eventually_periodic_of_coord_bound (mat2Step mat2Fib) 12 ?_
  intro A
  obtain ⟨k, _, hk⟩ := hentry A
  refine ⟨k, ?_⟩
  set B := (mat2Step mat2Fib)^[k] A
  change mat2QFib B ≤ 242 at hk
  have hZ : (2 * B.c + B.a) ^ 2 + 5 * B.a ^ 2 + (2 * B.d + B.b) ^ 2 + 5 * B.b ^ 2 ≤ 242 := by
    have hc := mat2QFib_cast B; omega
  have ha_lo : -7 ≤ B.a := by nlinarith [sq_nonneg (2 * B.c + B.a), sq_nonneg (2 * B.d + B.b), sq_nonneg B.b]
  have ha_hi : B.a ≤ 7 := by nlinarith [sq_nonneg (2 * B.c + B.a), sq_nonneg (2 * B.d + B.b), sq_nonneg B.b]
  have hb_lo : -7 ≤ B.b := by nlinarith [sq_nonneg (2 * B.c + B.a), sq_nonneg (2 * B.d + B.b), sq_nonneg B.a]
  have hb_hi : B.b ≤ 7 := by nlinarith [sq_nonneg (2 * B.c + B.a), sq_nonneg (2 * B.d + B.b), sq_nonneg B.a]
  have h2ca_lo : -16 ≤ 2 * B.c + B.a := by nlinarith [sq_nonneg B.a, sq_nonneg (2 * B.d + B.b), sq_nonneg B.b]
  have h2ca_hi : 2 * B.c + B.a ≤ 16 := by nlinarith [sq_nonneg B.a, sq_nonneg (2 * B.d + B.b), sq_nonneg B.b]
  have h2db_lo : -16 ≤ 2 * B.d + B.b := by nlinarith [sq_nonneg B.a, sq_nonneg (2 * B.c + B.a), sq_nonneg B.b]
  have h2db_hi : 2 * B.d + B.b ≤ 16 := by nlinarith [sq_nonneg B.a, sq_nonneg (2 * B.c + B.a), sq_nonneg B.b]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-! ### 4C. Subcritical Order-`6` Rotation `U_rot = [[0, -1], [1, 1]]` (`ρ = 1 < 2`) -/

/-- Exact invariant quadratic form `Q_rot(A) := (a² + ac + c²) + (b² + bd + d²)` for `U_rot = [[0, -1], [1, 1]]`. -/
def mat2QRot (A : Mat2Int) : ℕ :=
  (A.a ^ 2 + A.a * A.c + A.c ^ 2 + A.b ^ 2 + A.b * A.d + A.d ^ 2).natAbs

theorem mat2QRot_cast (A : Mat2Int) :
    (mat2QRot A : ℤ) = A.a ^ 2 + A.a * A.c + A.c ^ 2 + A.b ^ 2 + A.b * A.d + A.d ^ 2 := by
  refine Int.natAbs_of_nonneg ?_
  nlinarith [sq_nonneg (2 * A.a + A.c), sq_nonneg A.c, sq_nonneg (2 * A.b + A.d), sq_nonneg A.d]

/-- Exact pure-`ℤ` isometry: `Q_rot(U_rot * A) = Q_rot(A)` for ALL `A : Mat2Int`! -/
theorem mat2QRot_isometry (A : Mat2Int) :
    mat2QRot (mat2Mul mat2Rot A) = mat2QRot A := by
  zify; rw [mat2QRot_cast, mat2QRot_cast]; unfold mat2Mul mat2Rot; dsimp only; ring

private theorem four_mul_mat2QRot_div2 {A : Mat2Int}
    (ha : A.a % 2 = 0) (hb : A.b % 2 = 0) (hc : A.c % 2 = 0) (hd : A.d % 2 = 0) :
    4 * mat2QRot ⟨A.a / 2, A.b / 2, A.c / 2, A.d / 2⟩ = mat2QRot A := by
  zify; rw [mat2QRot_cast, mat2QRot_cast]; dsimp only
  have h1 : 2 * (A.a / 2) = A.a := by omega
  have h2 : 2 * (A.b / 2) = A.b := by omega
  have h3 : 2 * (A.c / 2) = A.c := by omega
  have h4 : 2 * (A.d / 2) = A.d := by omega
  calc 4 * ((A.a / 2) ^ 2 + (A.a / 2) * (A.c / 2) + (A.c / 2) ^ 2 +
            (A.b / 2) ^ 2 + (A.b / 2) * (A.d / 2) + (A.d / 2) ^ 2)
      = (2 * (A.a / 2)) ^ 2 + (2 * (A.a / 2)) * (2 * (A.c / 2)) + (2 * (A.c / 2)) ^ 2 +
        (2 * (A.b / 2)) ^ 2 + (2 * (A.b / 2)) * (2 * (A.d / 2)) + (2 * (A.d / 2)) ^ 2 := by ring
    _ = A.a ^ 2 + A.a * A.c + A.c ^ 2 + A.b ^ 2 + A.b * A.d + A.d ^ 2 := by rw [h1, h2, h3, h4]

/-- **Theorem 4.3 (`mat2_rotation_global_contraction`)**:
For order-`6` rotation `U_rot = [[0, -1], [1, 1]]` (`ρ = 1`):
`4 * Q_rot(T A) ≤ 2 * Q_rot(A) + 12` (strict descent for ALL `Q_rot ≥ 7`), driving EVERY `A : Mat2Int`
into `{Q_rot ≤ 6}` and guaranteeing unconditional eventual periodicity for EVERY orbit in `M_2(ℤ)`! -/
theorem mat2_rotation_global_contraction :
    (∀ A : Mat2Int, 4 * mat2QRot (mat2Step mat2Rot A) ≤ 2 * mat2QRot A + 12) ∧
    (∀ A : Mat2Int, ∃ k, mat2QRot (mat2Iter mat2Rot k A) ≤ 6) ∧
    (∀ A : Mat2Int, ∃ k p : ℕ, 1 ≤ p ∧ mat2Iter mat2Rot (k + p) A = mat2Iter mat2Rot k A) := by
  have hstep : ∀ A : Mat2Int, 4 * mat2QRot (mat2Step mat2Rot A) ≤ 2 * mat2QRot A + 12 := by
    intro A
    unfold mat2Step
    split_ifs with h2
    · have hdiv := four_mul_mat2QRot_div2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2; omega
    · dsimp only
      set UA := mat2Mul mat2Rot A
      set R : Mat2Int := ⟨UA.a % 2, UA.b % 2, UA.c % 2, UA.d % 2⟩
      have ha2 : (mat2Add UA R).a % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hb2 : (mat2Add UA R).b % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hc2 : (mat2Add UA R).c % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hd2 : (mat2Add UA R).d % 2 = 0 := by unfold mat2Add; dsimp only [R]; omega
      have hdiv := four_mul_mat2QRot_div2 ha2 hb2 hc2 hd2
      have hiso : mat2QRot UA = mat2QRot A := mat2QRot_isometry A
      have hR : mat2QRot R ≤ 6 := by
        have hrc : (mat2QRot R : ℤ) = (UA.a % 2) ^ 2 + (UA.a % 2) * (UA.c % 2) + (UA.c % 2) ^ 2 +
            (UA.b % 2) ^ 2 + (UA.b % 2) * (UA.d % 2) + (UA.d % 2) ^ 2 := mat2QRot_cast R
        have h1 : 0 ≤ UA.a % 2 ∧ UA.a % 2 ≤ 1 := by omega
        have h2' : 0 ≤ UA.b % 2 ∧ UA.b % 2 ≤ 1 := by omega
        have h3 : 0 ≤ UA.c % 2 ∧ UA.c % 2 ≤ 1 := by omega
        have h4 : 0 ≤ UA.d % 2 ∧ UA.d % 2 ≤ 1 := by omega
        nlinarith
      have hyoung : mat2QRot (mat2Add UA R) ≤ 2 * mat2QRot UA + 2 * mat2QRot R := by
        zify; rw [mat2QRot_cast, mat2QRot_cast, mat2QRot_cast]; unfold mat2Add; dsimp only
        nlinarith [sq_nonneg (2 * (UA.a - R.a) + (UA.c - R.c)), sq_nonneg (UA.c - R.c),
                   sq_nonneg (2 * (UA.b - R.b) + (UA.d - R.d)), sq_nonneg (UA.d - R.d)]
      change 4 * mat2QRot ⟨(mat2Add UA R).a / 2, (mat2Add UA R).b / 2,
          (mat2Add UA R).c / 2, (mat2Add UA R).d / 2⟩ ≤ 2 * mat2QRot A + 12
      omega
  have hentry : ∀ A : Mat2Int, ∃ k, mat2QRot (mat2Iter mat2Rot k A) ≤ 6 := by
    have hrec : ∀ n A, mat2QRot A ≤ n → ∃ k, mat2QRot (mat2Iter mat2Rot k A) ≤ 6 := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro A hAn
        by_cases h6 : mat2QRot A ≤ 6
        · exact ⟨0, h6⟩
        · have hlt : mat2QRot (mat2Step mat2Rot A) < mat2QRot A := by have := hstep A; omega
          obtain ⟨k, hk⟩ := ih (mat2QRot (mat2Step mat2Rot A)) (by omega) (mat2Step mat2Rot A) (le_refl _)
          exact ⟨k + 1, by unfold mat2Iter at hk ⊢; rw [Function.iterate_succ_apply]; exact hk⟩
    intro A; exact hrec (mat2QRot A) A (le_refl _)
  refine ⟨hstep, hentry, ?_⟩
  refine mat2_eventually_periodic_of_coord_bound (mat2Step mat2Rot) 4 ?_
  intro A
  obtain ⟨k, hk⟩ := hentry A
  refine ⟨k, ?_⟩
  set B := (mat2Step mat2Rot)^[k] A
  change mat2QRot B ≤ 6 at hk
  have hZ : B.a ^ 2 + B.a * B.c + B.c ^ 2 + B.b ^ 2 + B.b * B.d + B.d ^ 2 ≤ 6 := by
    have hc := mat2QRot_cast B; omega
  have h4 : (2 * B.a + B.c) ^ 2 + 3 * B.c ^ 2 + (2 * B.b + B.d) ^ 2 + 3 * B.d ^ 2 ≤ 24 := by linarith
  have hc_lo : -3 ≤ B.c := by nlinarith [sq_nonneg (2 * B.a + B.c), sq_nonneg (2 * B.b + B.d), sq_nonneg B.d]
  have hc_hi : B.c ≤ 3 := by nlinarith [sq_nonneg (2 * B.a + B.c), sq_nonneg (2 * B.b + B.d), sq_nonneg B.d]
  have hd_lo : -3 ≤ B.d := by nlinarith [sq_nonneg (2 * B.a + B.c), sq_nonneg (2 * B.b + B.d), sq_nonneg B.c]
  have hd_hi : B.d ≤ 3 := by nlinarith [sq_nonneg (2 * B.a + B.c), sq_nonneg (2 * B.b + B.d), sq_nonneg B.c]
  have h2ac_lo : -5 ≤ 2 * B.a + B.c := by nlinarith [sq_nonneg B.c, sq_nonneg (2 * B.b + B.d), sq_nonneg B.d]
  have h2ac_hi : 2 * B.a + B.c ≤ 5 := by nlinarith [sq_nonneg B.c, sq_nonneg (2 * B.b + B.d), sq_nonneg B.d]
  have h2bd_lo : -5 ≤ 2 * B.b + B.d := by nlinarith [sq_nonneg B.c, sq_nonneg (2 * B.a + B.c), sq_nonneg B.d]
  have h2bd_hi : 2 * B.b + B.d ≤ 5 := by nlinarith [sq_nonneg B.c, sq_nonneg (2 * B.a + B.c), sq_nonneg B.d]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-! ### 4D. Supercritical `UT_2(ℤ)` Exponential `(3/2)^t` Blowup & `SL_2(ℤ)` Arbitrary-Length Escape (`ρ > 2`) -/

private theorem cert_ut2_step12 :
    mat2Iter mat2UT 12 mat2One = ⟨210, 209, 0, 1⟩ := rfl

private theorem cert_ut2_step24 :
    mat2Iter mat2UT 12 ⟨210, 209, 0, 1⟩ = ⟨27309, 27308, 0, 1⟩ := rfl

private theorem cert_ut2_step34_tail :
    mat2Iter mat2UT 10 ⟨27309, 27308, 0, 1⟩ = ⟨1574802, 1574801, 0, 1⟩ := rfl

private theorem cert_ut2_step34 :
    (mat2Iter mat2UT 34 mat2One).b = 1574801 := by
  have h24 : mat2Iter mat2UT 24 mat2One = ⟨27309, 27308, 0, 1⟩ := by
    unfold mat2Iter
    rw [show (24 : ℕ) = 12 + 12 by rfl, Function.iterate_add_apply]
    change mat2Iter mat2UT 12 (mat2Iter mat2UT 12 mat2One) = _
    rw [cert_ut2_step12, cert_ut2_step24]
  have h34 : mat2Iter mat2UT 34 mat2One = ⟨1574802, 1574801, 0, 1⟩ := by
    unfold mat2Iter
    rw [show (34 : ℕ) = 10 + 24 by rfl, Function.iterate_add_apply]
    change mat2Iter mat2UT 10 (mat2Iter mat2UT 24 mat2One) = _
    rw [h24, cert_ut2_step34_tail]
  rw [h34]

/-- **Theorem 4.4 (`mat2_ut2_unconditional_exponential_blowup`) — 2-Line Supercritical `UT_2(ℤ)` Blowup (`ρ = 3 > 2`)**:
For `U_ut = [[3, 1], [0, 1]]` and EVERY upper-triangular matrix `A = [[x, y], [0, 1]]` with `0 ≤ y`:
1. Upper-triangularity `c = 0` and odd lower-right `d = 1` are preserved for ALL `t : ℕ` (so `2 ∤ A_t` forever);
2. **Exact Exponential `(3/2)^t` Lower Bound**: `2 ^ t * (y_t + 1) ≥ 3 ^ t * (y + 1)` for ALL `t : ℕ`;
3. Strict monotone divergence `∀ t, y_t < y_{t + 1}` and `∀ B : ℕ, ∃ t, (B : ℤ) ≤ y_t`;
4. Concrete pure-kernel `34`-step witness: `(mat2Iter mat2UT 34 mat2One).b = 1574801`! -/
theorem mat2_ut2_unconditional_exponential_blowup :
    (∀ x y : ℤ, 0 ≤ y → ∀ t : ℕ,
      let M := mat2Iter mat2UT t ⟨x, y, 0, 1⟩
      M.c = 0 ∧ M.d = 1 ∧ 0 ≤ M.b ∧
      (3 : ℤ) ^ t * (y + 1) ≤ (2 : ℤ) ^ t * (M.b + 1) ∧
      M.b < (mat2Iter mat2UT (t + 1) ⟨x, y, 0, 1⟩).b) ∧
    (∀ x y : ℤ, 0 ≤ y → ∀ B : ℕ, ∃ t : ℕ, (B : ℤ) ≤ (mat2Iter mat2UT t ⟨x, y, 0, 1⟩).b) ∧
    ((mat2Iter mat2UT 34 mat2One).b = 1574801) := by
  have hstep1 : ∀ M : Mat2Int, M.c = 0 → M.d = 1 →
      (mat2Step mat2UT M).c = 0 ∧ (mat2Step mat2UT M).d = 1 ∧
      (mat2Step mat2UT M).b = (3 * M.b + 1 + (3 * M.b + 1) % 2) / 2 := by
    intro M hc hd
    unfold mat2Step mat2Mul mat2UT
    have hnot : ¬ (M.a % 2 = 0 ∧ M.b % 2 = 0 ∧ M.c % 2 = 0 ∧ M.d % 2 = 0) := by omega
    simp only [hnot, ↓reduceIte]
    rw [hc, hd]
    refine ⟨by omega, by omega, ?_⟩
    ring_nf
  have hmain : ∀ x y : ℤ, 0 ≤ y → ∀ t : ℕ,
      let M := mat2Iter mat2UT t ⟨x, y, 0, 1⟩
      M.c = 0 ∧ M.d = 1 ∧ 0 ≤ M.b ∧
      (3 : ℤ) ^ t * (y + 1) ≤ (2 : ℤ) ^ t * (M.b + 1) ∧
      M.b < (mat2Iter mat2UT (t + 1) ⟨x, y, 0, 1⟩).b := by
    intro x y hy t
    have hinv : ∀ s : ℕ,
        (mat2Iter mat2UT s ⟨x, y, 0, 1⟩).c = 0 ∧
        (mat2Iter mat2UT s ⟨x, y, 0, 1⟩).d = 1 ∧
        0 ≤ (mat2Iter mat2UT s ⟨x, y, 0, 1⟩).b ∧
        (3 : ℤ) ^ s * (y + 1) ≤ (2 : ℤ) ^ s * ((mat2Iter mat2UT s ⟨x, y, 0, 1⟩).b + 1) := by
      intro s
      induction s with
      | zero => exact ⟨rfl, rfl, hy, by simp [mat2Iter]⟩
      | succ s ih =>
        rcases ih with ⟨hc, hd, hb0, hexp⟩
        have hs1 := hstep1 (mat2Iter mat2UT s ⟨x, y, 0, 1⟩) hc hd
        have hsucc : mat2Iter mat2UT (s + 1) ⟨x, y, 0, 1⟩ =
            mat2Step mat2UT (mat2Iter mat2UT s ⟨x, y, 0, 1⟩) := by
          unfold mat2Iter; rw [Function.iterate_succ_apply']
        rw [hsucc]
        refine ⟨hs1.1, hs1.2.1, ?_, ?_⟩
        · rw [hs1.2.2]; omega
        · have h2step : 3 * ((mat2Iter mat2UT s ⟨x, y, 0, 1⟩).b + 1) ≤
              2 * ((mat2Step mat2UT (mat2Iter mat2UT s ⟨x, y, 0, 1⟩)).b + 1) := by
            rw [hs1.2.2]; omega
          have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ s := by positivity
          calc (3 : ℤ) ^ (s + 1) * (y + 1)
              = 3 * ((3 : ℤ) ^ s * (y + 1)) := by rw [pow_succ']; ring
            _ ≤ 3 * ((2 : ℤ) ^ s * ((mat2Iter mat2UT s ⟨x, y, 0, 1⟩).b + 1)) := by linarith
            _ = (2 : ℤ) ^ s * (3 * ((mat2Iter mat2UT s ⟨x, y, 0, 1⟩).b + 1)) := by ring
            _ ≤ (2 : ℤ) ^ s * (2 * ((mat2Step mat2UT (mat2Iter mat2UT s ⟨x, y, 0, 1⟩)).b + 1)) :=
                mul_le_mul_of_nonneg_left h2step h2pos
            _ = (2 : ℤ) ^ (s + 1) * ((mat2Step mat2UT (mat2Iter mat2UT s ⟨x, y, 0, 1⟩)).b + 1) := by
                rw [pow_succ']; ring
    have ⟨hc, hd, hb0, hexp⟩ := hinv t
    have hs1 := hstep1 (mat2Iter mat2UT t ⟨x, y, 0, 1⟩) hc hd
    have hsucc : mat2Iter mat2UT (t + 1) ⟨x, y, 0, 1⟩ =
        mat2Step mat2UT (mat2Iter mat2UT t ⟨x, y, 0, 1⟩) := by
      unfold mat2Iter; rw [Function.iterate_succ_apply']
    refine ⟨hc, hd, hb0, hexp, ?_⟩
    rw [hsucc, hs1.2.2]; omega
  refine ⟨hmain, ?_, cert_ut2_step34⟩
  intro x y hy B
  -- Strict monotonicity y_t < y_{t+1} with y_0 = y >= 0 implies y_t >= t!
  have hge : ∀ t : ℕ, (t : ℤ) ≤ (mat2Iter mat2UT t ⟨x, y, 0, 1⟩).b := by
    intro t
    induction t with
    | zero => simpa [mat2Iter] using hy
    | succ t ih =>
      have hlt := (hmain x y hy t).2.2.2.2
      omega
  exact ⟨B, hge B⟩

private theorem mat2Step_sl2_lift {m : ℕ} (W : Mat2Int) :
    mat2Step mat2SL2 (mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ (m + 1)) W)) =
      mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ m) (mat2Mul mat2SL2 W)) := by
  set A := (2 : ℤ) ^ m * W.a
  set B := (2 : ℤ) ^ m * W.b
  set C := (2 : ℤ) ^ m * W.c
  set D := (2 : ℤ) ^ m * W.d
  have hp : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
  have h2A : (2 : ℤ) ^ (m + 1) * W.a = 2 * A := by rw [hp]; dsimp only [A]; ring
  have h2B : (2 : ℤ) ^ (m + 1) * W.b = 2 * B := by rw [hp]; dsimp only [B]; ring
  have h2C : (2 : ℤ) ^ (m + 1) * W.c = 2 * C := by rw [hp]; dsimp only [C]; ring
  have h2D : (2 : ℤ) ^ (m + 1) * W.d = 2 * D := by rw [hp]; dsimp only [D]; ring
  unfold mat2Step
  have hnot : ¬ ((mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ (m + 1)) W)).a % 2 = 0 ∧
      (mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ (m + 1)) W)).b % 2 = 0 ∧
      (mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ (m + 1)) W)).c % 2 = 0 ∧
      (mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ (m + 1)) W)).d % 2 = 0) := by
    simp only [mat2Add, mat2Scale, h2A]; omega
  simp only [hnot, ↓reduceIte]
  ext
  · simp only [mat2Mul, mat2SL2, mat2Add, mat2Scale, h2A, h2C]
    have hmul : (2 : ℤ) ^ m * (2 * W.a + 1 * W.c) = 2 * A + C := by dsimp only [A, C]; ring
    rw [hmul]; omega
  · simp only [mat2Mul, mat2SL2, mat2Add, mat2Scale, h2B, h2D]
    have hmul : (2 : ℤ) ^ m * (2 * W.b + 1 * W.d) = 2 * B + D := by dsimp only [B, D]; ring
    rw [hmul]; omega
  · simp only [mat2Mul, mat2SL2, mat2Add, mat2Scale, h2A, h2C]
    have hmul : (2 : ℤ) ^ m * (1 * W.a + 1 * W.c) = A + C := by dsimp only [A, C]; ring
    rw [hmul]; omega
  · simp only [mat2Mul, mat2SL2, mat2Add, mat2Scale, h2B, h2D]
    have hmul : (2 : ℤ) ^ m * (1 * W.b + 1 * W.d) = B + D := by dsimp only [B, D]; ring
    rw [hmul]; omega

private theorem mat2Pow_sl2_succ (n : ℕ) :
    (mat2Pow mat2SL2 (n + 1)).a = 2 * (mat2Pow mat2SL2 n).a + (mat2Pow mat2SL2 n).c ∧
    (mat2Pow mat2SL2 (n + 1)).c = (mat2Pow mat2SL2 n).a + (mat2Pow mat2SL2 n).c := by
  have ha : (mat2Pow mat2SL2 (n + 1)).a = 2 * (mat2Pow mat2SL2 n).a + 1 * (mat2Pow mat2SL2 n).c := rfl
  have hc : (mat2Pow mat2SL2 (n + 1)).c = 1 * (mat2Pow mat2SL2 n).a + 1 * (mat2Pow mat2SL2 n).c := rfl
  omega

private theorem mat2Pow_sl2_pos (n : ℕ) :
    0 < (mat2Pow mat2SL2 n).a ∧ 0 ≤ (mat2Pow mat2SL2 n).c ∧
    (1 ≤ n → 0 < (mat2Pow mat2SL2 n).c) := by
  induction n with
  | zero => exact ⟨by decide, by decide, fun h => by omega⟩
  | succ n ih =>
    have ⟨ha', hc'⟩ := mat2Pow_sl2_succ n
    rcases ih with ⟨ha, hc, _⟩
    exact ⟨by omega, by omega, fun _ => by omega⟩

/-- **Theorem 4.5 (`mat2_sl2_arbitrary_length_escape`) — Hyperbolic `SL_2(ℤ)` Escape (`ρ = φ² > 2`)**:
For `U_sl2 = [[2, 1], [1, 1]]` and EVERY horizon `k ≥ 1`, `A₀ := ⟨-1, 0, 0, 0⟩ + 2^k · U_sl2^k`
satisfies exact orbit `mat2Iter mat2SL2 j A₀ = ⟨-1, 0, 0, 0⟩ + 2^{k - j} · U_sl2^{k + j}` for all
`j ≤ k` with STRICT entry growth `∀ j < k, (T^j A₀).a < (T^{j+1} A₀).a ∧ (T^j A₀).c < (T^{j+1} A₀).c`! -/
theorem mat2_sl2_arbitrary_length_escape (k : ℕ) (hk : 1 ≤ k) :
    let A₀ := mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ k) (mat2Pow mat2SL2 k))
    (∀ j ≤ k, mat2Iter mat2SL2 j A₀ =
      mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ (k - j)) (mat2Pow mat2SL2 (k + j)))) ∧
    (∀ j < k, (mat2Iter mat2SL2 j A₀).a < (mat2Iter mat2SL2 (j + 1) A₀).a ∧
      (mat2Iter mat2SL2 j A₀).c < (mat2Iter mat2SL2 (j + 1) A₀).c) := by
  intro A₀
  have horb : ∀ j ≤ k, mat2Iter mat2SL2 j A₀ =
      mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ (k - j)) (mat2Pow mat2SL2 (k + j))) := by
    intro j
    induction j with
    | zero => intro _; simp [mat2Iter, A₀]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      rw [hsub] at hprev
      unfold mat2Iter; rw [Function.iterate_succ_apply']
      change mat2Step mat2SL2 (mat2Iter mat2SL2 j A₀) = _
      rw [hprev, mat2Step_sl2_lift]
      have hpow : mat2Mul mat2SL2 (mat2Pow mat2SL2 (k + j)) = mat2Pow mat2SL2 (k + (j + 1)) := by
        rw [show k + (j + 1) = (k + j) + 1 by omega]; rfl
      rw [hpow]
  have hca : ∀ m : ℕ, (mat2Pow mat2SL2 m).c < (mat2Pow mat2SL2 m).a := by
    intro m; induction m with
    | zero => decide
    | succ m ihm =>
      have ⟨ha', hc'⟩ := mat2Pow_sl2_succ m
      have ⟨ham, _, _⟩ := mat2Pow_sl2_pos m
      omega
  refine ⟨horb, ?_⟩
  intro j hj
  rw [horb j (le_of_lt hj), horb (j + 1) (by omega)]
  have hsub : k - j = (k - (j + 1)) + 1 := by omega
  rw [hsub, pow_succ', show k + (j + 1) = (k + j) + 1 by omega]
  have ⟨ha', hc'⟩ := mat2Pow_sl2_succ (k + j)
  have ⟨ha, _, hc⟩ := mat2Pow_sl2_pos (k + j)
  have hc_pos : 0 < (mat2Pow mat2SL2 (k + j)).c := hc (by omega)
  have hca_kj := hca (k + j)
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (k - (j + 1)) := by positivity
  simp only [mat2Add, mat2Scale]
  rw [ha', hc']
  constructor <;> nlinarith

end IntegerMatrixCollatz

/-!
## §5. Master Capstone
-/

section MasterCapstone

/-- **Master Capstone (`real_quadratic_and_matrix_collatz_master`)**:
Unconditional pure-`ℤ` real-quadratic & integer-matrix Collatz capstone (ZERO floats, ZERO
real square roots or logarithms, default Lean heartbeats):
1. **Golden Ratio Ring `ℤ[φ]`**: exact `33`-pt ball `{Q ≤ 52}`, pure-`ℤ` SOS global contraction
   `16 Q(T_u z) ≤ 13 Q(z) + 156` (`Q ≥ 53` descent), `u = -φ, φ - 1` → UNIQUE `{0}` globally in
   `≤ 16 · Nat.log 2 (Q + 1) + 31` steps, `u = +φ, 1 - φ` → exact Galois-conjugate `5`-cycle sets;
2. **Real Quadratic `ℤ[√3]`**: units `u = ±1` global classification via `{Q ≤ 4}`, exact pure-`ℤ`
   1-step invariance of BOTH hyperbolic boundary strips `z3StripPlus` (`u = 2 + √3`) and
   `z3StripMinus` (`u = 2 - √3`), plus unconditional arbitrary-`k` exponential escape inside BOTH strips;
3. **Real Quadratic `ℤ[√2]`**: units `u = ±1` global classification via `{Q ≤ 3}`, certified chiral
   Galois asymmetry (`u = 1 + √2`: `8` cycles incl. minimal `23`-cycle vs `u = 1 - √2`: `5` cycles,
   max length `4`, exhaustive `[-10, 10]²` verification), plus supercritical `π = √2` arbitrary-`k` escape;
4. **Full `M_2(ℤ)` & `UT_2(ℤ)` Spectral-Radius Dichotomy (`ρ < 2` vs `ρ > 2`)**:
   - Subcritical (`ρ < 2`): `U_uni = [[1,1],[0,1]]` (`Q_uni ≥ 41`), `U_fib = [[1,1],[1,0]]`
     (`Q_fib ≥ 243`), and `U_rot = [[0,-1],[1,1]]` (`Q_rot ≥ 7`) ALL satisfy pure-`ℤ` global
     contraction and unconditional eventual periodicity (ZERO escaping orbits in `M_2(ℤ)`!);
   - Supercritical (`ρ > 2`): `U_ut = [[3,1],[0,1]]` exhibits unconditional infinite `(3/2)^t`
     exponential blowup `2^t (y_t + 1) ≥ 3^t (y_0 + 1)` with `y_{34} = 1,574,801`, and
     `U_sl2 = [[2,1],[1,1]]` exhibits arbitrary-`k` exponential entry growth! -/
theorem real_quadratic_and_matrix_collatz_master :
    -- 1. Golden ratio ring Z[phi] pure-Z SOS global classification
    ((zphiBall52.length = 33 ∧
        ∀ u, (u = ⟨0, -1⟩ ∨ u = ⟨-1, 1⟩) →
          (∀ z : ZPhiInt, ∃ k ≤ 16 * Nat.log 2 (zphiQ z + 1) + 31, zphiIter u k z = zphiZero) ∧
          (∀ z : ZPhiInt, ∀ p ≥ 1, zphiIter u p z = z → z = zphiZero)) ∧
      (∀ z : ZPhiInt, ∃ k ≤ 16 * Nat.log 2 (zphiQ z + 1) + 27,
        let w := zphiIter ⟨0, 1⟩ k z
        w = ⟨0, -1⟩ ∨ w = ⟨0, 0⟩ ∨ w = ⟨1, 1⟩ ∨ w = ⟨1, 2⟩ ∨ w = ⟨0, 1⟩ ∨ w = ⟨1, 0⟩) ∧
      (∀ z : ZPhiInt, ∃ k ≤ 16 * Nat.log 2 (zphiQ z + 1) + 27,
        let w := zphiIter ⟨1, -1⟩ k z
        w = ⟨-1, 1⟩ ∨ w = ⟨0, 0⟩ ∨ w = ⟨2, -1⟩ ∨ w = ⟨3, -2⟩ ∨ w = ⟨1, -1⟩ ∨ w = ⟨1, 0⟩)) ∧
    -- 2. Real quadratic Z[sqrt(3)] hyperbolic 1D invariant strips & arbitrary-k escape
    ((∀ z : ZSqrt3Int, ∃ k, z3Iter ⟨-1, 0⟩ k z = z3Zero) ∧
      (∀ z : ZSqrt3Int, z3StripPlus z → z3StripPlus (z3Step ⟨2, 1⟩ z)) ∧
      (∀ z : ZSqrt3Int, z3StripMinus z → z3StripMinus (z3Step ⟨2, -1⟩ z)) ∧
      (∀ k ≥ 1,
        let z₀ := z3Add ⟨-1, 0⟩ (z3Scale ((2 : ℤ) ^ k) (z3Pow ⟨2, 1⟩ k))
        (∀ j ≤ k, z3StripPlus (z3Iter ⟨2, 1⟩ j z₀)) ∧
        (∀ j < k, (z3Iter ⟨2, 1⟩ j z₀).a < (z3Iter ⟨2, 1⟩ (j + 1) z₀).a ∧
          (z3Iter ⟨2, 1⟩ j z₀).b < (z3Iter ⟨2, 1⟩ (j + 1) z₀).b))) ∧
    -- 3. Real quadratic Z[sqrt(2)] chiral Galois asymmetry & supercritical pi = sqrt(2) escape
    ((∀ z : ZSqrt2Int, ∃ k, z2Iter2 ⟨-1, 0⟩ k z = z2Zero) ∧
      (z2Conj (z2Step2 ⟨1, 1⟩ ⟨1, 0⟩) ≠ z2Step2 ⟨1, -1⟩ (z2Conj ⟨1, 0⟩)) ∧
      (z2Iter2 ⟨1, 1⟩ 23 ⟨24, 17⟩ = ⟨24, 17⟩ ∧
        ∀ k, 0 < k → k < 23 → z2Iter2 ⟨1, 1⟩ k ⟨24, 17⟩ ≠ ⟨24, 17⟩) ∧
      (z2Iter2 ⟨1, -1⟩ 4 ⟨-8, 6⟩ = ⟨-8, 6⟩ ∧
        ∀ k, 0 < k → k < 4 → z2Iter2 ⟨1, -1⟩ k ⟨-8, 6⟩ ≠ ⟨-8, 6⟩) ∧
      (∀ k ≥ 1,
        let z₀ := z2Add ⟨-1, 0⟩ (z2Mul (z2Pow z2Sqrt2 k) (z2Pow ⟨1, 1⟩ k))
        ∀ j < k, z2Q (z2IterSqrt2 ⟨1, 1⟩ j z₀) < z2Q (z2IterSqrt2 ⟨1, 1⟩ (j + 1) z₀))) ∧
    -- 4. Full M_2(Z) & UT_2(Z) spectral-radius dichotomy (rho < 2 vs rho > 2)
    ((∀ A : Mat2Int, ∃ k p : ℕ, 1 ≤ p ∧ mat2Iter mat2Uni (k + p) A = mat2Iter mat2Uni k A) ∧
      (∀ A : Mat2Int, ∃ k p : ℕ, 1 ≤ p ∧ mat2Iter mat2Fib (k + p) A = mat2Iter mat2Fib k A) ∧
      (∀ A : Mat2Int, ∃ k p : ℕ, 1 ≤ p ∧ mat2Iter mat2Rot (k + p) A = mat2Iter mat2Rot k A) ∧
      (∀ x y : ℤ, 0 ≤ y → ∀ t : ℕ,
        (3 : ℤ) ^ t * (y + 1) ≤ (2 : ℤ) ^ t * ((mat2Iter mat2UT t ⟨x, y, 0, 1⟩).b + 1)) ∧
      ((mat2Iter mat2UT 34 mat2One).b = 1574801) ∧
      (∀ k ≥ 1,
        let A₀ := mat2Add ⟨-1, 0, 0, 0⟩ (mat2Scale ((2 : ℤ) ^ k) (mat2Pow mat2SL2 k))
        ∀ j < k, (mat2Iter mat2SL2 j A₀).a < (mat2Iter mat2SL2 (j + 1) A₀).a ∧
          (mat2Iter mat2SL2 j A₀).c < (mat2Iter mat2SL2 (j + 1) A₀).c)) :=
  ⟨⟨⟨zphiBall52_length, zphi_neg_phi_and_conj_global_unique_fixed⟩,
    zphi_pos_phi_and_conj_global_five_cycles.1,
    zphi_pos_phi_and_conj_global_five_cycles.2.2.1⟩,
   ⟨z3_units_pm1_global_classification.1,
    z3_hyperbolic_strips_step_invariant.1,
    z3_hyperbolic_strips_step_invariant.2,
    fun k hk => ⟨(z3_hyperbolic_strips_arbitrary_length_escape k hk).1.1,
                 (z3_hyperbolic_strips_arbitrary_length_escape k hk).1.2.2⟩⟩,
   ⟨z2_units_pm1_global_classification.1,
    z2_chiral_galois_asymmetry_certified.1,
    z2_chiral_galois_asymmetry_certified.2.1.2.2.2.2.1,
    z2_chiral_galois_asymmetry_certified.2.2.2.1,
    fun k hk => (z2_supercritical_sqrt2_arbitrary_escape k hk).2⟩,
   ⟨mat2_unipotent_global_contraction.2.2,
    mat2_fibonacci_global_contraction.2.2,
    mat2_rotation_global_contraction.2.2,
    fun x y hy t => (mat2_ut2_unconditional_exponential_blowup.1 x y hy t).2.2.2.1,
    mat2_ut2_unconditional_exponential_blowup.2.2,
    fun k hk => (mat2_sl2_arbitrary_length_escape k hk).2⟩⟩

end MasterCapstone

end RealQuadraticAndMatrixCollatz

end
