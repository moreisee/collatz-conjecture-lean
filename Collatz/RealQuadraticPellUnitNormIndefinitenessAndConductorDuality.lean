module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Collatz.RealQuadraticCollatz
public import Collatz.RealQuadraticAndMatrixCollatz
public import Collatz.RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL
public import Collatz.ClassNumberTwoGlidersAndBackwardSyracuseNilpotency
public import Collatz.QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC
public import Collatz.EuclideanImaginaryQuadraticCollatz

/-!
# Real-Quadratic Pell-Unit Norm Indefiniteness, Conductor-`2` Splitting Duality, & Hyperbolic Orbits

This standalone module formalizes the structural dichotomy between indefinite real quadratic
orders `ℤ[√d]` / `ℤ[(1 + √d)/2]` (`d > 0`) and definite imaginary quadratic orders (`d < 0`),
on strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`):

1. **§1. Indefinite Norm `N(x + y√d) = x² - d y²`, Pell Zero-Norm-Drift, & Height Growth**:
   - Defines `rqMul d`, `rqPow d`, indefinite norm `rqNorm d x y := x² - d y²`, and Euclidean trace
     height `rqHeight d x y := x² + d y²`.
   - **Pell-Unit Zero-Norm-Drift Theorem**: for EVERY unit `ε = (u, v)` with `u² - d v² = ±1`,
     multiplying ANY state `z` by `ε^n` leaves `|rqNorm d (ε^n z)| = |rqNorm d z|` strictly CONSTANT,
     while driving `rqHeight d (ε^n z) → ∞` unconditionally for ALL `z ≠ 0` (`d ≥ 2`, `u, v ≥ 1`).
   - Instantiates fundamental Pell units across **`d ∈ {2, 3, 5, 6, 7, 10, 11, 13}`**, separating
     norm-`-1` rings `{2, 5, 10, 13}` from norm-`+1` rings `{3, 6, 7, 11}`!
   - **Trace-Height Non-Multiplicativity**: proves `rqHeight d` cannot be multiplicative for ANY
     `d ≥ 1` (`rqHeight d (x * y) < rqHeight d x * rqHeight d y` on `(1, 1) * (1, -1)`), contrasting
     indefinite `d > 0` (needing fundamental-domain normalization) with norm-definite `d < 0`.

2. **§2. `mod 2, 3` Ramification / Splitting & Conductor-`2` Index Contrast (`d ≡ 1 mod 4` vs `2, 3 mod 4`)**:
   - Exact `mod 2` & `mod 3` prime splitting table across `{2, 3, 5, 6, 7, 10, 11, 13}`:
     * `mod 2`: even `d ∈ {2, 6, 10}` (`2 ∣ N ↔ 2 ∣ x`; principal `|N| = 2` at `d = 2, 6` vs
       `h = 2` non-principal obstruction `∀ x y, |x² - 10 y²| ≠ 2`), `d ≡ 3 (mod 4)` (`{3, 7, 11}`
       ramify with principal `|N| = 2`), and `d ≡ 5 (mod 8)` (`{5, 13}`).
     * `mod 3`: ramified at `d ∈ {3, 6}`, split at `d ∈ {7, 10, 13}` (principal `|N| = 3` at `d = 7, 13`
       vs `h = 2` non-principal obstruction `|x² - 10 y²| ≠ 3`), and inert at `d ∈ {2, 5, 11}` & `ℤ[φ]`.
   - **Conductor-`2` vs Maximal `O_K` (`ℤ[√d]` vs `ℤ[(1 + √d)/2]`, `d ∈ {5, 13}`)**: proves `2` is
     **inert** (`𝔽_4`, `4 ∣ N`) in maximal `O_K` (`ℤ[φ]`, `ℤ[(1 + √13)/2]`), whereas in conductor-`2`
     `ℤ[√d]`, `(1 + √d) = (1, 1)` already satisfies `4 ∣ rqNorm d 1 1` despite `(1, 1) ∉ 2 ℤ[√d]`.

3. **§3. Certified Real-Quadratic `mod 2` & `mod 3` Collatz Contraction vs Gliders & Pell Escape**:
   - Proves global convergence of `u = ±1` on `ℤ[√10] mod 3` (`(0, 0)` uniquely) and `ℤ[√6] mod 2`
     (`u = -1 → (0, 0)`, `u = +1 → {(0, 0), (1, 0), (2, 1), (3, 1)}`) via pure coordinate contraction!
   - Certifies Pell unit `ε₁₀ = (3, 1)` `20`-step hyperbolic escape (`rqHeight 10 > 10^{13}`), vs
     `ℤ[√10] mod 3, u = √10` finite attractors (fixed `(-16, -5)`, `2`-cycle `(-19, -5)`, `4`-cycle
     `(-7, -1)`, `21`-cycle `(12, 8)`), vs `ℤ[√6] mod 2` Pell fixed point `-ε₆ = (-5, -2)` & `2`/`3`/`5`/`8`-cycles,
     contrasted with `ℤ[√-10]` glider, `ℤ[√5]` glider vs `ℤ[φ]` convergence, and `10 < 11 < nCritUniformMod3 < 12`.

4. **§4. Master Capstone (`real_quadratic_pell_unit_and_conductor_duality_master`)**.
-/

@[expose] public section

namespace RealQuadraticPellUnitNormIndefinitenessAndConductorDuality

/-!
## §1. Indefinite Real-Quadratic Norm, Pell-Unit Zero-Norm-Drift, & Height Unboundedness
-/

section PellUnitNormAndHeight

/-- Componentwise addition in `ℤ[√d]`. -/
def rqAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)

/-- Exact multiplication `(x₁ + y₁√d)(x₂ + y₂√d)` in `ℤ[√d]`. -/
def rqMul (d : ℤ) (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 + d * z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Exponentiation `ε^n` in `ℤ[√d]`. -/
def rqPow (d : ℤ) (ε : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => rqMul d (rqPow d ε n) ε

/-- Indefinite algebraic norm `N(x + y√d) = x² - d y²` on `ℤ[√d]`. -/
def rqNorm (d x y : ℤ) : ℤ := x ^ 2 - d * y ^ 2

/-- Definite Euclidean trace height `H(x + y√d) = x² + d y²` (`= x_+²/2 + x_-²/2`) on `ℤ[√d]`. -/
def rqHeight (d x y : ℤ) : ℤ := x ^ 2 + d * y ^ 2

/-- The eight canonical small real quadratic radicands `d ∈ {2, 3, 5, 6, 7, 10, 11, 13}`. -/
def pellDiscs : List ℤ := [2, 3, 5, 6, 7, 10, 11, 13]

/-- Canonical fundamental Pell solutions `(d, u, v, N(u, v))` separating `N = -1` vs `N = +1`. -/
def pellTable : List (ℤ × ℤ × ℤ × ℤ) :=
  [(2, 1, 1, -1), (3, 2, 1, 1), (5, 2, 1, -1), (6, 5, 2, 1),
   (7, 8, 3, 1), (10, 3, 1, -1), (11, 10, 3, 1), (13, 18, 5, -1)]

theorem rqMul_one_left (d : ℤ) (z : ℤ × ℤ) : rqMul d (1, 0) z = z := by
  unfold rqMul; ext <;> dsimp only <;> ring

theorem rqMul_one_right (d : ℤ) (z : ℤ × ℤ) : rqMul d z (1, 0) = z := by
  unfold rqMul; ext <;> dsimp only <;> ring

theorem rqMul_assoc (d : ℤ) (x y z : ℤ × ℤ) :
    rqMul d (rqMul d x y) z = rqMul d x (rqMul d y z) := by
  unfold rqMul; ext <;> dsimp only <;> ring

theorem rqPow_add (d : ℤ) (ε : ℤ × ℤ) (m n : ℕ) :
    rqPow d ε (m + n) = rqMul d (rqPow d ε m) (rqPow d ε n) := by
  induction n with
  | zero => simp [rqPow, rqMul_one_right]
  | succ n ih =>
    rw [← Nat.add_assoc, rqPow, ih, rqPow, rqMul_assoc]

/-- Exact multiplicativity of the indefinite norm `N(z * w) = N(z) * N(w)`. -/
theorem rqNorm_mul (d : ℤ) (z w : ℤ × ℤ) :
    rqNorm d (rqMul d z w).1 (rqMul d z w).2 = rqNorm d z.1 z.2 * rqNorm d w.1 w.2 := by
  unfold rqNorm rqMul; dsimp only; ring

theorem rqNorm_pow (d : ℤ) (ε : ℤ × ℤ) (n : ℕ) :
    rqNorm d (rqPow d ε n).1 (rqPow d ε n).2 = (rqNorm d ε.1 ε.2) ^ n := by
  induction n with
  | zero => simp [rqPow, rqNorm]
  | succ n ih =>
    rw [rqPow, rqNorm_mul, ih, pow_succ]

/-- **Pell-Unit Zero-Norm-Drift Theorem**:
multiplying ANY `z : ℤ × ℤ` by any power `ε^n` of ANY unit `ε` (`rqNorm d ε = ±1`) preserves
`|rqNorm d (ε^n z)| = |rqNorm d z|` identically (`0` net logarithmic norm drift)! -/
theorem pell_unit_zero_norm_drift {d u v : ℤ}
    (hunit : rqNorm d u v = 1 ∨ rqNorm d u v = -1) (z : ℤ × ℤ) (n : ℕ) :
    (rqNorm d (rqMul d (rqPow d (u, v) n) z).1 (rqMul d (rqPow d (u, v) n) z).2).natAbs =
      (rqNorm d z.1 z.2).natAbs := by
  rw [rqNorm_mul, rqNorm_pow]
  rcases hunit with h | h <;> rw [h]
  · simp
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have : ((-1 : ℤ) ^ (2 * k)) = 1 := by simp [pow_mul]
      rw [this, one_mul]
    · have : ((-1 : ℤ) ^ (2 * k + 1)) = -1 := by simp [pow_add, pow_mul]
      rw [this, neg_one_mul, Int.natAbs_neg]

private theorem rqPow_pos_bounds {d u v : ℤ} (hd : 2 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ∀ n : ℕ, 1 ≤ (rqPow d (u, v) n).1 ∧ (n : ℤ) ≤ (rqPow d (u, v) n).2 := by
  intro n
  induction n with
  | zero => simp [rqPow]
  | succ n ih =>
    unfold rqPow rqMul
    dsimp only
    have h0 : 0 ≤ (rqPow d (u, v) n).2 := by omega
    have hdv : 0 ≤ d * (rqPow d (u, v) n).2 * v :=
      mul_nonneg (mul_nonneg (by omega) h0) (by omega)
    push_cast
    constructor <;> nlinarith [ih.1, ih.2, hdv]

private theorem rqMul_cancel_unit {d u v : ℤ} (hunit : rqNorm d u v = 1 ∨ rqNorm d u v = -1)
    {x y : ℤ × ℤ} (h : rqMul d (u, v) x = rqMul d (u, v) y) : x = y := by
  have hL : ∀ w : ℤ × ℤ, rqMul d (u, -v) (rqMul d (u, v) w) =
      ((u ^ 2 - d * v ^ 2) * w.1, (u ^ 2 - d * v ^ 2) * w.2) := by
    intro w; unfold rqMul; ext <;> dsimp only <;> ring
  have hcon := congrArg (rqMul d (u, -v)) h
  rw [hL x, hL y] at hcon
  unfold rqNorm at hunit
  rcases hunit with h1 | h1 <;> rw [h1] at hcon
  · ext <;> [have := congrArg Prod.fst hcon; have := congrArg Prod.snd hcon] <;> simp at this <;> omega
  · ext <;> [have := congrArg Prod.fst hcon; have := congrArg Prod.snd hcon] <;> simp at this <;> omega

private theorem rqMul_pow_cancel_unit {d u v : ℤ} (hunit : rqNorm d u v = 1 ∨ rqNorm d u v = -1) :
    ∀ n : ℕ, ∀ {x y : ℤ × ℤ},
      rqMul d (rqPow d (u, v) n) x = rqMul d (rqPow d (u, v) n) y → x = y := by
  intro n
  induction n with
  | zero =>
    intro x y h
    simpa [rqPow, rqMul_one_left] using h
  | succ n ih =>
    intro x y h
    have heq : rqMul d (rqPow d (u, v) n) (rqMul d (u, v) x) =
        rqMul d (rqPow d (u, v) n) (rqMul d (u, v) y) := by
      rw [← rqMul_assoc, ← rqMul_assoc]; exact h
    exact rqMul_cancel_unit hunit (ih heq)

private theorem pell_orbit_injective {d u v : ℤ} (hd : 2 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : rqNorm d u v = 1 ∨ rqNorm d u v = -1) {z : ℤ × ℤ} (hz : z ≠ (0, 0)) :
    Function.Injective (fun n : ℕ => rqMul d (rqPow d (u, v) n) z) := by
  have hstep : ∀ a b : ℕ, a < b →
      rqMul d (rqPow d (u, v) a) z = rqMul d (rqPow d (u, v) b) z → False := by
    intro m n hlt hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    have hk : 1 ≤ k := by omega
    have h1 : rqMul d (rqPow d (u, v) m) z =
        rqMul d (rqPow d (u, v) m) (rqMul d (rqPow d (u, v) k) z) := by
      rw [← rqMul_assoc, ← rqPow_add]; exact hmn
    have hz_fix : z = rqMul d (rqPow d (u, v) k) z := rqMul_pow_cancel_unit hunit m h1
    have hz_fix2 : z = rqMul d (rqPow d (u, v) (k + k)) z := by
      calc z = rqMul d (rqPow d (u, v) k) z := hz_fix
        _ = rqMul d (rqPow d (u, v) k) (rqMul d (rqPow d (u, v) k) z) := by
            conv_lhs => rw [hz_fix]
        _ = rqMul d (rqPow d (u, v) (k + k)) z := by rw [← rqMul_assoc, ← rqPow_add]
    set P := rqPow d (u, v) (k + k)
    have hPnorm : rqNorm d P.1 P.2 = 1 := by
      dsimp only [P]
      rw [rqNorm_pow]
      rcases hunit with h | h <;> rw [h]
      · simp
      · rw [show k + k = 2 * k by ring, pow_mul]; norm_num
    have hPb := rqPow_pos_bounds hd hu hv (k + k)
    have hB2 : 2 ≤ P.2 := by dsimp only [P]; omega
    have hA_sq : 9 ≤ P.1 ^ 2 := by
      have : P.1 ^ 2 - d * P.2 ^ 2 = 1 := hPnorm
      nlinarith
    have hA3 : 3 ≤ P.1 := by nlinarith [hPb.1]
    have hfst : P.1 * z.1 + d * P.2 * z.2 = z.1 :=
      (congrArg Prod.fst hz_fix2).symm
    have hsnd : P.1 * z.2 + P.2 * z.1 = z.2 :=
      (congrArg Prod.snd hz_fix2).symm
    have hdet : ((P.1 - 1) ^ 2 - d * P.2 ^ 2) * z.1 = 0 := by
      have hlin1 : (P.1 - 1) * z.1 + d * P.2 * z.2 = 0 := by linarith
      have hlin2 : P.2 * z.1 + (P.1 - 1) * z.2 = 0 := by linarith
      calc ((P.1 - 1) ^ 2 - d * P.2 ^ 2) * z.1
          = (P.1 - 1) * ((P.1 - 1) * z.1 + d * P.2 * z.2) -
              d * P.2 * (P.2 * z.1 + (P.1 - 1) * z.2) := by ring
        _ = (P.1 - 1) * 0 - d * P.2 * 0 := by rw [hlin1, hlin2]
        _ = 0 := by ring
    have hdet_neg : (P.1 - 1) ^ 2 - d * P.2 ^ 2 < 0 := by
      have h1 : P.1 ^ 2 - d * P.2 ^ 2 = 1 := hPnorm
      linarith
    have hz1 : z.1 = 0 := (mul_eq_zero.mp hdet).resolve_left (ne_of_lt hdet_neg)
    have hz2 : z.2 = 0 := by
      rw [hz1, mul_zero, add_zero] at hsnd
      nlinarith
    exact hz (Prod.ext hz1 hz2)
  intro m n hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exfalso; exact hstep m n hlt hmn
  · rfl
  · exfalso; exact hstep n m hgt hmn.symm

private noncomputable def pellBadSeq (f : ℕ → ℤ × ℤ) (d M : ℤ)
    (hbad : ∀ N : ℕ, ∃ n ≥ N, rqHeight d (f n).1 (f n).2 ≤ M) : ℕ → ℕ
  | 0 => Nat.find (hbad 0)
  | i + 1 => Nat.find (hbad (pellBadSeq f d M hbad i + 1))

private theorem pellBadSeq_prop (f : ℕ → ℤ × ℤ) (d M : ℤ)
    (hbad : ∀ N : ℕ, ∃ n ≥ N, rqHeight d (f n).1 (f n).2 ≤ M) :
    ∀ i : ℕ, rqHeight d (f (pellBadSeq f d M hbad i)).1 (f (pellBadSeq f d M hbad i)).2 ≤ M := by
  intro i
  cases i with
  | zero => exact (Nat.find_spec (hbad 0)).2
  | succ i => exact (Nat.find_spec (hbad (pellBadSeq f d M hbad i + 1))).2

private theorem pellBadSeq_strictMono (f : ℕ → ℤ × ℤ) (d M : ℤ)
    (hbad : ∀ N : ℕ, ∃ n ≥ N, rqHeight d (f n).1 (f n).2 ≤ M) :
    StrictMono (pellBadSeq f d M hbad) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hge := (Nat.find_spec (hbad (pellBadSeq f d M hbad i + 1))).1
  change pellBadSeq f d M hbad i + 1 ≤ pellBadSeq f d M hbad (i + 1) at hge
  omega

/-- **Unconditional Pell Trace-Height Explosion (`rqHeight d (ε^n z) → ∞`)**:
for ANY `d ≥ 2`, ANY unit `ε = (u, v)` (`u, v ≥ 1`, `N(ε) = ±1`), and ANY nonzero `z ∈ ℤ × ℤ`,
`rqHeight d (ε^n z) > M` for all sufficiently large `n`, while `|rqNorm d (ε^n z)|` stays constant! -/
theorem pell_height_unbounded {d u v : ℤ} (hd : 2 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hunit : rqNorm d u v = 1 ∨ rqNorm d u v = -1) {z : ℤ × ℤ} (hz : z ≠ (0, 0)) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, (M : ℤ) < rqHeight d (rqMul d (rqPow d (u, v) n) z).1
      (rqMul d (rqPow d (u, v) n) z).2 := by
  intro M
  set f : ℕ → ℤ × ℤ := fun n => rqMul d (rqPow d (u, v) n) z
  have hinj : Function.Injective f := pell_orbit_injective hd hu hv hunit hz
  by_contra hnb
  have hbad : ∀ N : ℕ, ∃ n ≥ N, rqHeight d (f n).1 (f n).2 ≤ (M : ℤ) := by
    intro N
    by_contra hgood
    exact hnb ⟨N, fun n hn => by
      by_contra hle
      exact hgood ⟨n, hn, by dsimp only [f]; omega⟩⟩
  set idx := pellBadSeq f d (M : ℤ) hbad
  have hidx_prop := pellBadSeq_prop f d (M : ℤ) hbad
  have hidx_strict := pellBadSeq_strictMono f d (M : ℤ) hbad
  have hbox : ∀ p : ℤ × ℤ, rqHeight d p.1 p.2 ≤ (M : ℤ) →
      (p.1 + M).toNat < 2 * M + 1 ∧ (p.2 + M).toNat < 2 * M + 1 := by
    intro p hp
    unfold rqHeight at hp
    have hxsq : p.1 ^ 2 ≤ (M : ℤ) := by nlinarith [sq_nonneg p.2]
    have hysq : 2 * p.2 ^ 2 ≤ (M : ℤ) := by nlinarith [sq_nonneg p.1]
    have hxlo : -(M : ℤ) ≤ p.1 := by nlinarith
    have hxhi : p.1 ≤ (M : ℤ) := by nlinarith
    have hylo : -(M : ℤ) ≤ p.2 := by nlinarith
    have hyhi : p.2 ≤ (M : ℤ) := by nlinarith
    omega
  let g : Fin ((2 * M + 1) ^ 2 + 1) → Fin (2 * M + 1) × Fin (2 * M + 1) := fun i =>
    let p := f (idx i.1)
    let hb := hbox p (hidx_prop i.1)
    (⟨(p.1 + M).toNat, hb.1⟩, ⟨(p.2 + M).toNat, hb.2⟩)
  have hginj : Function.Injective g := by
    intro i j hij
    have hp1 := congrArg (fun q : Fin (2 * M + 1) × Fin (2 * M + 1) => (q.1.1 : ℤ)) hij
    have hp2 := congrArg (fun q : Fin (2 * M + 1) × Fin (2 * M + 1) => (q.2.1 : ℤ)) hij
    dsimp only [g] at hp1 hp2
    have hbi := hidx_prop i.1
    have hbj := hidx_prop j.1
    have hxi : -(M : ℤ) ≤ (f (idx i.1)).1 := by
      unfold rqHeight at hbi; nlinarith [sq_nonneg (f (idx i.1)).2]
    have hyi : -(M : ℤ) ≤ (f (idx i.1)).2 := by
      unfold rqHeight at hbi; nlinarith [sq_nonneg (f (idx i.1)).1]
    have hxj : -(M : ℤ) ≤ (f (idx j.1)).1 := by
      unfold rqHeight at hbj; nlinarith [sq_nonneg (f (idx j.1)).2]
    have hyj : -(M : ℤ) ≤ (f (idx j.1)).2 := by
      unfold rqHeight at hbj; nlinarith [sq_nonneg (f (idx j.1)).1]
    have hpi : (f (idx i.1)).1 = (f (idx j.1)).1 := by omega
    have hpj : (f (idx i.1)).2 = (f (idx j.1)).2 := by omega
    have hfeq : f (idx i.1) = f (idx j.1) := Prod.ext hpi hpj
    exact Fin.ext (hidx_strict.injective (hinj hfeq))
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  have hpow : (2 * M + 1) * (2 * M + 1) = (2 * M + 1) ^ 2 := by ring
  omega

/-- **Trace-Height Non-Multiplicativity vs Norm-Definite Imaginary Dichotomy**:
for EVERY `d ≥ 1`, `rqHeight d` fails multiplicativity (`rqHeight d (x * y) < rqHeight d x * rqHeight d y`
at `x = (1, 1), y = (1, -1)`), proving algebraically why real-quadratic Collatz descent cannot use
a naive multiplicative positive definite norm without fundamental-domain normalization! -/
theorem rqHeight_non_multiplicative {d : ℤ} (hd : 1 ≤ d) :
    rqHeight d (rqMul d (1, 1) (1, -1)).1 (rqMul d (1, 1) (1, -1)).2 <
      rqHeight d 1 1 * rqHeight d 1 (-1) := by
  unfold rqHeight rqMul
  dsimp only
  nlinarith

/-- **Complete Eight-Disc Pell Classification (`d ∈ {2, 3, 5, 6, 7, 10, 11, 13}`)**:
verifies all `8` fundamental Pell units separating `N(ε) = -1` (`{2, 5, 10, 13}`) from `N(ε) = +1`
(`{3, 6, 7, 11}`), certifying constant norm along EVERY orbit `ε^n z` and `rqHeight → ∞`! -/
theorem pell_eight_discs_unit_classification :
    pellTable.length = 8 ∧
    (∀ entry ∈ pellTable,
      let (d, u, v, nrm) := entry
      2 ≤ d ∧ 1 ≤ u ∧ 1 ≤ v ∧ rqNorm d u v = nrm ∧ (nrm = 1 ∨ nrm = -1) ∧
      (∀ z : ℤ × ℤ, ∀ n : ℕ,
        (rqNorm d (rqMul d (rqPow d (u, v) n) z).1 (rqMul d (rqPow d (u, v) n) z).2).natAbs =
          (rqNorm d z.1 z.2).natAbs) ∧
      (∀ z : ℤ × ℤ, z ≠ (0, 0) → ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        (M : ℤ) < rqHeight d (rqMul d (rqPow d (u, v) n) z).1
          (rqMul d (rqPow d (u, v) n) z).2)) := by
  refine ⟨rfl, ?_⟩
  intro entry he
  simp only [pellTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by norm_num, by norm_num, by norm_num, rfl, by decide, ?_, ?_⟩
    · exact fun z n => pell_unit_zero_norm_drift (by decide) z n
    · exact fun z hz M => pell_height_unbounded (by norm_num) (by norm_num) (by norm_num) (by decide) hz M

end PellUnitNormAndHeight

/-!
## §2. `mod 2, 3` Ramification / Splitting & Conductor-`2` vs Maximal `O_K` (`d ∈ {5, 13}`)
-/

section SplittingAndConductorContrast

/-- Norm `x² + x y + ((1 - d)/4) y²` on the maximal half-integer ring `O_K = ℤ[(1 + √d)/2]` (`d % 4 = 1`). -/
def normMaxOdd (d x y : ℤ) : ℤ :=
  x ^ 2 + x * y + ((1 - d) / 4) * y ^ 2

private theorem rqNorm_mod2_eq (d x y : ℤ) :
    (rqNorm d x y - ((x % 2) ^ 2 - (d % 2) * (y % 2) ^ 2)) % 2 = 0 := by
  unfold rqNorm
  set rx := x % 2
  set ry := y % 2
  set rd := d % 2
  have hx : x = 2 * (x / 2) + rx := by omega
  have hy : y = 2 * (y / 2) + ry := by omega
  have hd : d = 2 * (d / 2) + rd := by omega
  have hexp : x ^ 2 - d * y ^ 2 - (rx ^ 2 - rd * ry ^ 2) =
      2 * (2 * (x / 2) ^ 2 + 2 * (x / 2) * rx - (d / 2) * (2 * (y / 2) + ry) ^ 2 -
        rd * (2 * (y / 2) ^ 2 + 2 * (y / 2) * ry)) := by
    conv_lhs => rw [hx, hy, hd]
    ring
  rw [hexp]; omega

private theorem rqNorm_mod3_eq (d x y : ℤ) :
    (rqNorm d x y - ((x % 3) ^ 2 - (d % 3) * (y % 3) ^ 2)) % 3 = 0 := by
  unfold rqNorm
  set rx := x % 3
  set ry := y % 3
  set rd := d % 3
  have hx : x = 3 * (x / 3) + rx := by omega
  have hy : y = 3 * (y / 3) + ry := by omega
  have hd : d = 3 * (d / 3) + rd := by omega
  have hexp : x ^ 2 - d * y ^ 2 - (rx ^ 2 - rd * ry ^ 2) =
      3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * rx - (d / 3) * (3 * (y / 3) + ry) ^ 2 -
        rd * (3 * (y / 3) ^ 2 + 2 * (y / 3) * ry)) := by
    conv_lhs => rw [hx, hy, hd]
    ring
  rw [hexp]; omega

private theorem normMaxOdd_mod2_eq (d x y : ℤ) :
    (normMaxOdd d x y - ((x % 2) ^ 2 + (x % 2) * (y % 2) + (((1 - d) / 4) % 2) * (y % 2) ^ 2)) % 2 = 0 := by
  unfold normMaxOdd
  set rx := x % 2
  set ry := y % 2
  set rk := ((1 - d) / 4) % 2
  have hx : x = 2 * (x / 2) + rx := by omega
  have hy : y = 2 * (y / 2) + ry := by omega
  have hk : (1 - d) / 4 = 2 * (((1 - d) / 4) / 2) + rk := by omega
  have hexp : x ^ 2 + x * y + ((1 - d) / 4) * y ^ 2 - (rx ^ 2 + rx * ry + rk * ry ^ 2) =
      2 * (2 * (x / 2) ^ 2 + 2 * (x / 2) * rx + (x / 2) * (2 * (y / 2) + ry) +
        rx * (y / 2) + (((1 - d) / 4) / 2) * (2 * (y / 2) + ry) ^ 2 +
        rk * (2 * (y / 2) ^ 2 + 2 * (y / 2) * ry)) := by
    conv_lhs => rw [hx, hy, hk]
    ring
  rw [hexp]; omega

/-- **Universal Real-Quadratic `mod 2` Classification (`rqNorm d`)**:
- When `2 ∣ d`: `2 ∣ rqNorm d x y ↔ 2 ∣ x`;
- When `d % 2 = 1`: `2 ∣ rqNorm d x y ↔ (x - y) % 2 = 0`. -/
theorem rqNorm_mod2_laws (d x y : ℤ) :
    (d % 2 = 0 → (rqNorm d x y % 2 = 0 ↔ x % 2 = 0)) ∧
    (d % 2 = 1 → (rqNorm d x y % 2 = 0 ↔ (x - y) % 2 = 0)) := by
  have hm := rqNorm_mod2_eq d x y
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · rw [hd] at hm
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at hm <;> omega
  · rw [hd] at hm
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at hm <;> omega

/-- **Universal Real-Quadratic `mod 3` Inertness / Splitting / Ramification**:
- `d % 3 = 0`: `3 ∣ rqNorm d x y ↔ 3 ∣ x` (ramified);
- `d % 3 = 2`: `3 ∣ rqNorm d x y ↔ 3 ∣ x ∧ 3 ∣ y` (inert, forcing `9 ∣ rqNorm d x y` and `|N| ≠ 3`);
- `d % 3 = 1`: `3 ∣ rqNorm d 1 1` while `¬(3 ∣ 1 ∧ 3 ∣ 1)` (split mod `3`). -/
theorem rqNorm_mod3_laws (d : ℤ) :
    (d % 3 = 0 → ∀ x y : ℤ, rqNorm d x y % 3 = 0 ↔ x % 3 = 0) ∧
    (d % 3 = 2 → ∀ x y : ℤ, rqNorm d x y % 3 = 0 → 3 ∣ x ∧ 3 ∣ y) ∧
    (d % 3 = 1 → rqNorm d 1 1 % 3 = 0 ∧ ¬ (3 ∣ (1 : ℤ) ∧ 3 ∣ (1 : ℤ))) := by
  refine ⟨fun hd x y => ?_, fun hd x y h => ?_, fun hd => ⟨?_, by omega⟩⟩
  · have hm := rqNorm_mod3_eq d x y
    rw [hd] at hm
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hx with hx0 | hx1 | hx2 <;> rcases hy with hy0 | hy1 | hy2 <;>
      first | (rw [hx0] at hm; omega) | (rw [hx1] at hm; omega) | (rw [hx2] at hm; omega)
  · have hm := rqNorm_mod3_eq d x y
    rw [hd] at hm
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hx with hx0 | hx1 | hx2 <;> rcases hy with hy0 | hy1 | hy2
    · exact ⟨Int.dvd_of_emod_eq_zero hx0, Int.dvd_of_emod_eq_zero hy0⟩
    · exfalso; rw [hx0, hy1] at hm; omega
    · exfalso; rw [hx0, hy2] at hm; omega
    · exfalso; rw [hx1, hy0] at hm; omega
    · exfalso; rw [hx1, hy1] at hm; omega
    · exfalso; rw [hx1, hy2] at hm; omega
    · exfalso; rw [hx2, hy0] at hm; omega
    · exfalso; rw [hx2, hy1] at hm; omega
    · exfalso; rw [hx2, hy2] at hm; omega
  · unfold rqNorm; omega

/-- **Conductor-`2` vs Maximal `O_K` (`ℤ[√d]` vs `ℤ[(1 + √d)/2]`, `d ∈ {5, 13}`) & Class-Number `2` `ℤ[√10]`**:
1. For `d ≡ 5 (mod 8)` (`d ∈ {5, 13}`): in maximal `O_K`, **`2` is INERT** (`2 ∣ normMaxOdd d x y →
   2 ∣ x ∧ 2 ∣ y`, forcing `4 ∣ normMaxOdd`, exact `𝔽_4` field); in conductor-`2` `ℤ[√d]`, `(1, 1)`
   (`1 + √d`) satisfies `4 ∣ rqNorm d 1 1` (`-4, -12`) yet `(1, 1) ∉ 2 ℤ[√d]`, and NO element has
   `|rqNorm d x y| = 2`;
2. In class-number-`2` `ℤ[√10]`, `mod 5` forces `rqNorm 10 x y % 5 ∈ {0, 1, 4}`, so **BOTH** `(2)` and
   `(3)` fail to have principal norm-`±2` or norm-`±3` generators (`∀ x y, |rqNorm 10 x y| ∉ {2, 3}`),
   even though `rqNorm 10 2 1 = -6` and `rqNorm 10 1 1 = -9`;
3. Complete principal splitting witnesses for `d ∈ {2, 3, 5, 6, 7, 11, 13}` across `mod 2` & `mod 3`. -/
theorem conductor_two_and_eight_discs_splitting_atlas :
    -- 1. Conductor-2 vs maximal O_K for d in {5, 13}
    ((∀ d ∈ ([5, 13] : List ℤ),
        (∀ x y : ℤ, normMaxOdd d x y % 2 = 0 → 2 ∣ x ∧ 2 ∣ y) ∧
        (4 ∣ rqNorm d 1 1 ∧ ¬ (2 ∣ (1 : ℤ) ∧ 2 ∣ (1 : ℤ))) ∧
        (∀ x y : ℤ, rqNorm d x y ≠ 2 ∧ rqNorm d x y ≠ -2)) ∧
      (∀ x y : ℤ, normMaxOdd 5 x y % 3 = 0 → 3 ∣ x ∧ 3 ∣ y) ∧
      (normMaxOdd 13 0 1 = -3 ∧ normMaxOdd 13 (-1) 1 = -3)) ∧
    -- 2. Class-number-2 obstruction in Z[sqrt(10)]
    (∀ x y : ℤ, rqNorm 10 x y ≠ 2 ∧ rqNorm 10 x y ≠ -2 ∧
      rqNorm 10 x y ≠ 3 ∧ rqNorm 10 x y ≠ -3) ∧
    -- 3. Principal norm +-2 and +-3 splitting/ramification witnesses across {2, 3, 5, 6, 7, 11, 13}
    ((rqNorm 2 0 1 = -2 ∧ rqNorm 3 1 1 = -2 ∧ rqNorm 6 2 1 = -2 ∧
        rqNorm 7 3 1 = 2 ∧ rqNorm 11 3 1 = -2) ∧
      (rqNorm 3 0 1 = -3 ∧ rqNorm 6 3 1 = 3 ∧ rqNorm 7 2 1 = -3 ∧ rqNorm 13 4 1 = 3) ∧
      (∀ d ∈ ([2, 5, 11] : List ℤ), ∀ x y : ℤ, rqNorm d x y ≠ 3 ∧ rqNorm d x y ≠ -3)) := by
  refine ⟨⟨?_, ?_, ⟨rfl, rfl⟩⟩, ?_, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  · intro d hd
    have hk : ((1 - d) / 4) % 2 = 1 ∧ d % 4 = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> norm_num
    refine ⟨?_, ⟨?_, by omega⟩, ?_⟩
    · intro x y hxy
      have hm := normMaxOdd_mod2_eq d x y
      rw [hk.1] at hm
      have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
      · exact ⟨Int.dvd_of_emod_eq_zero hx0, Int.dvd_of_emod_eq_zero hy0⟩
      · exfalso; rw [hx0, hy1] at hm; omega
      · exfalso; rw [hx1, hy0] at hm; omega
      · exfalso; rw [hx1, hy1] at hm; omega
    · refine ⟨(1 - d) / 4, ?_⟩
      unfold rqNorm; omega
    · intro x y
      have hx4 : (x ^ 2) % 4 = 0 ∨ (x ^ 2) % 4 = 1 := by
        set qx := x / 2
        have hx2 : x = 2 * qx + x % 2 := by omega
        have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hx with h | h
        · have : x ^ 2 = 4 * qx ^ 2 := by
            conv_lhs => rw [hx2, h]
            ring
          omega
        · have : x ^ 2 = 4 * (qx ^ 2 + qx) + 1 := by
            conv_lhs => rw [hx2, h]
            ring
          omega
      have hy4 : (y ^ 2) % 4 = 0 ∨ (y ^ 2) % 4 = 1 := by
        set qy := y / 2
        have hy2 : y = 2 * qy + y % 2 := by omega
        have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hy with h | h
        · have : y ^ 2 = 4 * qy ^ 2 := by
            conv_lhs => rw [hy2, h]
            ring
          omega
        · have : y ^ 2 = 4 * (qy ^ 2 + qy) + 1 := by
            conv_lhs => rw [hy2, h]
            ring
          omega
      have h4m : (rqNorm d x y - (x ^ 2 - y ^ 2)) % 4 = 0 := by
        unfold rqNorm
        have hd4 : d = 4 * (d / 4) + 1 := by omega
        have : x ^ 2 - d * y ^ 2 - (x ^ 2 - y ^ 2) = 4 * (-(d / 4) * y ^ 2) := by
          conv_lhs => rw [hd4]
          ring
        rw [this]; omega
      unfold rqNorm at h4m ⊢
      rcases hx4 with hx0 | hx1 <;> rcases hy4 with hy0 | hy1 <;> omega
  · intro x y hxy
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    have hnorm : normMaxOdd 5 x y = x ^ 2 + x * y - y ^ 2 := by unfold normMaxOdd; ring
    rw [hnorm] at hxy
    set rx := x % 3
    set ry := y % 3
    have hx3 : x = 3 * (x / 3) + rx := by omega
    have hy3 : y = 3 * (y / 3) + ry := by omega
    have hm : (x ^ 2 + x * y - y ^ 2 - (rx ^ 2 + rx * ry - ry ^ 2)) % 3 = 0 := by
      have hexp : x ^ 2 + x * y - y ^ 2 - (rx ^ 2 + rx * ry - ry ^ 2) =
          3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * rx + (x / 3) * (3 * (y / 3) + ry) +
            rx * (y / 3) - (3 * (y / 3) ^ 2 + 2 * (y / 3) * ry)) := by
        conv_lhs => rw [hx3, hy3]
        ring
      rw [hexp]; omega
    rcases hx with hx0 | hx1 | hx2 <;> rcases hy with hy0 | hy1 | hy2
    · exact ⟨Int.dvd_of_emod_eq_zero hx0, Int.dvd_of_emod_eq_zero hy0⟩
    · exfalso; rw [hx0, hy1] at hm; omega
    · exfalso; rw [hx0, hy2] at hm; omega
    · exfalso; rw [hx1, hy0] at hm; omega
    · exfalso; rw [hx1, hy1] at hm; omega
    · exfalso; rw [hx1, hy2] at hm; omega
    · exfalso; rw [hx2, hy0] at hm; omega
    · exfalso; rw [hx2, hy1] at hm; omega
    · exfalso; rw [hx2, hy2] at hm; omega
  · intro x y
    set rx := x % 5
    have hx5 : x = 5 * (x / 5) + rx := by omega
    have hmod5 : (rqNorm 10 x y - rx ^ 2) % 5 = 0 := by
      unfold rqNorm
      have hexp : x ^ 2 - 10 * y ^ 2 - rx ^ 2 =
          5 * (5 * (x / 5) ^ 2 + 2 * (x / 5) * rx - 2 * y ^ 2) := by
        conv_lhs => rw [hx5]
        ring
      rw [hexp]; omega
    have hr : rx = 0 ∨ rx = 1 ∨ rx = 2 ∨ rx = 3 ∨ rx = 4 := by omega
    rcases hr with h | h | h | h | h <;> rw [h] at hmod5 <;> refine ⟨by omega, by omega, by omega, by omega⟩
  · intro d hd x y
    have hd2 : d % 3 = 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> norm_num
    constructor <;> intro h3
    · have hm := (rqNorm_mod3_laws d).2.1 hd2 x y (by omega)
      have hx := hm.1
      have hy := hm.2
      rcases hx with ⟨qx, rfl⟩
      rcases hy with ⟨qy, rfl⟩
      unfold rqNorm at h3
      have hdiv : (3 * qx) ^ 2 - d * (3 * qy) ^ 2 = 9 * (qx ^ 2 - d * qy ^ 2) := by ring
      omega
    · have hm := (rqNorm_mod3_laws d).2.1 hd2 x y (by omega)
      rcases hm.1 with ⟨qx, rfl⟩
      rcases hm.2 with ⟨qy, rfl⟩
      unfold rqNorm at h3
      have hdiv : (3 * qx) ^ 2 - d * (3 * qy) ^ 2 = 9 * (qx ^ 2 - d * qy ^ 2) := by ring
      omega

end SplittingAndConductorContrast

/-!
## §3. Certified Real-Quadratic `mod 2` & `mod 3` Orbits vs Gliders & Pell Escape
-/

section RealQuadraticCollatzOrbits

/-- Minimal-`|N|` coset rep in `ℤ[√10] mod 3` (`|r.1| ≤ 3, |r.2| ≤ 1`). -/
def repReal10Mod3 (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 then
    (if z.2 % 3 = 0 then (0, 0) else if z.2 % 3 = 1 then (-3, 1) else (-3, -1))
  else if z.1 % 3 = 1 then
    (if z.2 % 3 = 0 then (1, 0) else if z.2 % 3 = 1 then (-2, 1) else (-2, -1))
  else
    (if z.2 % 3 = 0 then (-1, 0) else if z.2 % 3 = 1 then (2, 1) else (2, -1))

theorem repReal10Mod3_sub_div (z : ℤ × ℤ) :
    (z.1 - (repReal10Mod3 z).1) % 3 = 0 ∧ (z.2 - (repReal10Mod3 z).2) % 3 = 0 := by
  unfold repReal10Mod3
  split_ifs <;> dsimp only <;> constructor <;> omega

theorem repReal10Mod3_bounds (z : ℤ × ℤ) :
    -3 ≤ (repReal10Mod3 z).1 ∧ (repReal10Mod3 z).1 ≤ 2 ∧
    -1 ≤ (repReal10Mod3 z).2 ∧ (repReal10Mod3 z).2 ≤ 1 := by
  unfold repReal10Mod3
  split_ifs <;> exact ⟨by omega, by omega, by omega, by omega⟩

/-- Exact `[DT3]` Collatz map on real `ℤ[√10] mod 3` with multiplier `u`. -/
def stepReal10Mod3 (u z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 ∧ z.2 % 3 = 0 then (z.1 / 3, z.2 / 3)
  else
    let uz := rqMul 10 u z
    let r := repReal10Mod3 uz
    ((uz.1 - r.1) / 3, (uz.2 - r.2) / 3)

/-- Minimal-`|N|` coset rep in `ℤ[√6] mod 2` (`|r.1| ≤ 3, |r.2| ≤ 1`). -/
def repReal6Mod2 (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 2 = 0 then (if z.2 % 2 = 0 then (0, 0) else (-2, -1))
  else (if z.2 % 2 = 0 then (-1, 0) else (-3, -1))

theorem repReal6Mod2_sub_div (z : ℤ × ℤ) :
    (z.1 - (repReal6Mod2 z).1) % 2 = 0 ∧ (z.2 - (repReal6Mod2 z).2) % 2 = 0 := by
  unfold repReal6Mod2
  split_ifs <;> dsimp only <;> constructor <;> omega

theorem repReal6Mod2_bounds (z : ℤ × ℤ) :
    -3 ≤ (repReal6Mod2 z).1 ∧ (repReal6Mod2 z).1 ≤ 0 ∧
    -1 ≤ (repReal6Mod2 z).2 ∧ (repReal6Mod2 z).2 ≤ 0 := by
  unfold repReal6Mod2
  split_ifs <;> exact ⟨by omega, by omega, by omega, by omega⟩

/-- Exact `ℤ[√6] mod 2` Collatz step (`N = 4`). -/
def stepReal6Mod2 (u z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 2 = 0 ∧ z.2 % 2 = 0 then (z.1 / 2, z.2 / 2)
  else
    let uz := rqMul 6 u z
    let r := repReal6Mod2 uz
    ((uz.1 - r.1) / 2, (uz.2 - r.2) / 2)

/-- Minimal-`|N|` coset rep in `ℤ[√6] mod 3`. -/
def repReal6Mod3 (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 then
    (if z.2 % 3 = 0 then (0, 0) else if z.2 % 3 = 1 then (-3, 1) else (-3, -1))
  else if z.1 % 3 = 1 then
    (if z.2 % 3 = 0 then (1, 0) else if z.2 % 3 = 1 then (-5, -2) else (-5, 2))
  else
    (if z.2 % 3 = 0 then (-1, 0) else if z.2 % 3 = 1 then (5, -2) else (5, 2))

/-- Exact `ℤ[√6] mod 3` Collatz step (`N = 9`). -/
def stepReal6Mod3 (u z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 ∧ z.2 % 3 = 0 then (z.1 / 3, z.2 / 3)
  else
    let uz := rqMul 6 u z
    let r := repReal6Mod3 uz
    ((uz.1 - r.1) / 3, (uz.2 - r.2) / 3)

private theorem real10_mod3_box1_descent {u : ℤ × ℤ} (hu : u = (1, 0) ∨ u = (-1, 0)) :
    ∀ z : ℤ × ℤ, 2 < z.1.natAbs + 2 * z.2.natAbs →
      (stepReal10Mod3 u z).1.natAbs + 2 * (stepReal10Mod3 u z).2.natAbs <
        z.1.natAbs + 2 * z.2.natAbs := by
  intro z hgt
  rcases hu with rfl | rfl <;> unfold stepReal10Mod3 rqMul <;> split_ifs with h3
  · omega
  · simp only [one_mul, mul_zero, zero_mul, add_zero, Prod.mk.eta]
    have hdiv := repReal10Mod3_sub_div z
    have hbd := repReal10Mod3_bounds z
    have h3a : 3 * ((z.1 - (repReal10Mod3 z).1) / 3) = z.1 - (repReal10Mod3 z).1 := by omega
    have h3b : 3 * ((z.2 - (repReal10Mod3 z).2) / 3) = z.2 - (repReal10Mod3 z).2 := by omega
    omega
  · omega
  · simp only [neg_mul, one_mul, mul_zero, zero_mul, add_zero]
    have hdiv := repReal10Mod3_sub_div (-z.1, -z.2)
    have hbd := repReal10Mod3_bounds (-z.1, -z.2)
    dsimp only at hdiv hbd
    have h3a : 3 * ((-z.1 - (repReal10Mod3 (-z.1, -z.2)).1) / 3) =
        -z.1 - (repReal10Mod3 (-z.1, -z.2)).1 := by omega
    have h3b : 3 * ((-z.2 - (repReal10Mod3 (-z.1, -z.2)).2) / 3) =
        -z.2 - (repReal10Mod3 (-z.1, -z.2)).2 := by omega
    omega

/-- **Global Convergence of `u = ±1` on Real `ℤ[√10] mod 3`**:
EVERY `z ∈ ℤ[√10]` reaches the unique fixed point `(0, 0)` in `≤ |z.1| + 2 |z.2| + 2` steps! -/
theorem real10_mod3_unit_global_zero {u : ℤ × ℤ} (hu : u = (1, 0) ∨ u = (-1, 0)) :
    ∀ z : ℤ × ℤ, ∃ k : ℕ, k ≤ z.1.natAbs + 2 * z.2.natAbs + 2 ∧
      (stepReal10Mod3 u)^[k] z = (0, 0) := by
  intro z
  obtain ⟨k, hk, hbox⟩ := EuclideanImaginaryQuadraticCollatz.reaches_ball_of_strict_descent
    (stepReal10Mod3 u) (fun w => w.1.natAbs + 2 * w.2.natAbs) 2
    (fun w hw => real10_mod3_box1_descent hu w hw) z
  set w := (stepReal10Mod3 u)^[k] z
  have hw0 : (w.1 = 0 ∧ w.2 = 0) ∨ (w.1 = 1 ∧ w.2 = 0) ∨ (w.1 = -1 ∧ w.2 = 0) ∨
      (w.1 = 2 ∧ w.2 = 0) ∨ (w.1 = -2 ∧ w.2 = 0) ∨
      (w.1 = 0 ∧ w.2 = 1) ∨ (w.1 = 0 ∧ w.2 = -1) := by omega
  have h2step : (stepReal10Mod3 u)^[2] w = (0, 0) := by
    rcases hu with rfl | rfl <;>
      rcases hw0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [show w = (w.1, w.2) from rfl, h1, h2] <;> decide
  exact ⟨2 + k, by omega, by rw [Function.iterate_add_apply, h2step]⟩

private theorem real6_mod2_box_descent {u : ℤ × ℤ} (hu : u = (1, 0) ∨ u = (-1, 0)) :
    ∀ z : ℤ × ℤ, 5 < z.1.natAbs + 2 * z.2.natAbs →
      (stepReal6Mod2 u z).1.natAbs + 2 * (stepReal6Mod2 u z).2.natAbs <
        z.1.natAbs + 2 * z.2.natAbs := by
  intro z hgt
  rcases hu with rfl | rfl <;> unfold stepReal6Mod2 rqMul <;> split_ifs with h2
  · omega
  · simp only [one_mul, mul_zero, zero_mul, add_zero, Prod.mk.eta]
    have hdiv := repReal6Mod2_sub_div z
    have hbd := repReal6Mod2_bounds z
    have h2a : 2 * ((z.1 - (repReal6Mod2 z).1) / 2) = z.1 - (repReal6Mod2 z).1 := by omega
    have h2b : 2 * ((z.2 - (repReal6Mod2 z).2) / 2) = z.2 - (repReal6Mod2 z).2 := by omega
    omega
  · omega
  · simp only [neg_mul, one_mul, mul_zero, zero_mul, add_zero]
    have hdiv := repReal6Mod2_sub_div (-z.1, -z.2)
    have hbd := repReal6Mod2_bounds (-z.1, -z.2)
    dsimp only at hdiv hbd
    have h2a : 2 * ((-z.1 - (repReal6Mod2 (-z.1, -z.2)).1) / 2) =
        -z.1 - (repReal6Mod2 (-z.1, -z.2)).1 := by omega
    have h2b : 2 * ((-z.2 - (repReal6Mod2 (-z.1, -z.2)).2) / 2) =
        -z.2 - (repReal6Mod2 (-z.1, -z.2)).2 := by omega
    omega

private def checkReal6Box (u : ℤ × ℤ) (steps : ℕ) (pred : ℤ × ℤ → Bool) : Bool :=
  (List.range 11).all fun ia =>
    (List.range 5).all fun ib =>
      let z : ℤ × ℤ := ((ia : ℤ) - 5, (ib : ℤ) - 2)
      if z.1.natAbs + 2 * z.2.natAbs ≤ 5 then pred ((stepReal6Mod2 u)^[steps] z) else true

private theorem checkReal6Box_sound (u : ℤ × ℤ) (steps : ℕ) (pred : ℤ × ℤ → Bool)
    (hcert : checkReal6Box u steps pred = true) {z : ℤ × ℤ}
    (hz : z.1.natAbs + 2 * z.2.natAbs ≤ 5) :
    pred ((stepReal6Mod2 u)^[steps] z) = true := by
  let ia : ℕ := (z.1 + 5).toNat
  let ib : ℕ := (z.2 + 2).toNat
  have hia : ia < 11 := by dsimp only [ia]; omega
  have hib : ib < 5 := by dsimp only [ib]; omega
  have hia_eq : (ia : ℤ) - 5 = z.1 := by dsimp only [ia]; omega
  have hib_eq : (ib : ℤ) - 2 = z.2 := by dsimp only [ib]; omega
  have hall := List.all_eq_true.mp hcert ia (List.mem_range.mpr hia)
  have hcell := List.all_eq_true.mp hall ib (List.mem_range.mpr hib)
  dsimp only at hcell
  simp only [hia_eq, hib_eq, Prod.mk.eta, hz, ↓reduceIte] at hcell
  exact hcell

private def pred6Zero (z : ℤ × ℤ) : Bool := decide (z = (0, 0))
private def pred6Fixed4 (z : ℤ × ℤ) : Bool :=
  decide (z = (0, 0) ∨ z = (1, 0) ∨ z = (2, 1) ∨ z = (3, 1))

private theorem cert_real6_um1 : checkReal6Box (-1, 0) 4 pred6Zero = true := rfl
private theorem cert_real6_up1 : checkReal6Box (1, 0) 3 pred6Fixed4 = true := rfl

/-- **Global Classification of Unit Multipliers `u = ±1` on Real `ℤ[√6] mod 2`**:
- `u = -1`: EVERY `z ∈ ℤ[√6]` reaches the **UNIQUE fixed point `(0, 0)`** in `≤ |z.1| + 2 |z.2| + 4` steps;
- `u = +1`: EVERY `z ∈ ℤ[√6]` reaches the **exact `4` global fixed points `{(0, 0), (1, 0), (2, 1), (3, 1)}`**
  in `≤ |z.1| + 2 |z.2| + 3` steps (`(2, 1)` has `N = -2`, `(3, 1)` has `N = 3`)! -/
theorem real6_mod2_unit_global_attractor :
    (∀ z : ℤ × ℤ, ∃ k : ℕ, k ≤ z.1.natAbs + 2 * z.2.natAbs + 4 ∧
      (stepReal6Mod2 (-1, 0))^[k] z = (0, 0)) ∧
    (∀ z : ℤ × ℤ, ∃ k : ℕ, k ≤ z.1.natAbs + 2 * z.2.natAbs + 3 ∧
      let w := (stepReal6Mod2 (1, 0))^[k] z
      (w = (0, 0) ∨ w = (1, 0) ∨ w = (2, 1) ∨ w = (3, 1)) ∧ stepReal6Mod2 (1, 0) w = w) := by
  refine ⟨?_, ?_⟩
  · intro z
    obtain ⟨k, hk, hbox⟩ := EuclideanImaginaryQuadraticCollatz.reaches_ball_of_strict_descent
      (stepReal6Mod2 (-1, 0)) (fun w => w.1.natAbs + 2 * w.2.natAbs) 5
      (fun w hw => real6_mod2_box_descent (Or.inr rfl) w hw) z
    have hc := checkReal6Box_sound (-1, 0) 4 pred6Zero cert_real6_um1 hbox
    unfold pred6Zero at hc; simp only [decide_eq_true_eq] at hc
    exact ⟨4 + k, by omega, by rw [Function.iterate_add_apply]; exact hc⟩
  · intro z
    obtain ⟨k, hk, hbox⟩ := EuclideanImaginaryQuadraticCollatz.reaches_ball_of_strict_descent
      (stepReal6Mod2 (1, 0)) (fun w => w.1.natAbs + 2 * w.2.natAbs) 5
      (fun w hw => real6_mod2_box_descent (Or.inl rfl) w hw) z
    have hc := checkReal6Box_sound (1, 0) 3 pred6Fixed4 cert_real6_up1 hbox
    unfold pred6Fixed4 at hc; simp only [decide_eq_true_eq] at hc
    refine ⟨3 + k, by omega, ?_⟩
    rw [Function.iterate_add_apply]
    refine ⟨hc, ?_⟩
    rcases hc with h | h | h | h <;> rw [h] <;> decide

private theorem cert_r10_2 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (stepReal10Mod3 (0, 1)) (-19, -5)
      1 1 0 (stepReal10Mod3 (0, 1) (-19, -5)) = true := rfl

private theorem cert_r10_4 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (stepReal10Mod3 (0, 1)) (-7, -1)
      3 1 0 (stepReal10Mod3 (0, 1) (-7, -1)) = true := rfl

private theorem cert_r10_21 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (stepReal10Mod3 (0, 1)) (12, 8)
      5 4 0 (stepReal10Mod3 (0, 1) (12, 8)) = true := rfl

private theorem cert_r6m2_2 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (stepReal6Mod2 (0, 1)) (-3, -1)
      1 1 0 (stepReal6Mod2 (0, 1) (-3, -1)) = true := rfl

private theorem cert_r6m2_3 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (stepReal6Mod2 (0, 1)) (2, 1)
      2 1 0 (stepReal6Mod2 (0, 1) (2, 1)) = true := rfl

private theorem cert_r6m2_5 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (stepReal6Mod2 (0, 1)) (-21, -7)
      4 1 0 (stepReal6Mod2 (0, 1) (-21, -7)) = true := rfl

private theorem cert_r6m2_8 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (stepReal6Mod2 (0, 1)) (13, 5)
      7 1 0 (stepReal6Mod2 (0, 1) (13, 5)) = true := rfl

private theorem cert_r6m3_2 :
    EuclideanImaginaryQuadraticCollatz.checkExactPeriodChunked (stepReal6Mod3 (0, 1)) (-2, 1)
      1 1 0 (stepReal6Mod3 (0, 1) (-2, 1)) = true := rfl

/-- **Real `ℤ[√10]` & `ℤ[√6]` Cycles, Pell-Unit Escape, vs Imaginary `ℤ[√-10]` / `ℤ[√-5]` & Thresholds**:
1. Hyperbolic Pell unit `ε₁₀ = (3, 1)` (`|N(ε₁₀)| = 1`) in `ℤ[√10] mod 3` explodes `(13, 4)` in `20` steps
   to `(3712119, 1173875)` (`10^{13} < rqHeight 10`);
2. Symmetric `u = √10` (`|N(u)| = 10 < 11 < nCritUniformMod3 < 12`) in `ℤ[√10] mod 3` exhibits fixed
   point `(-16, -5)` (`N = 6`) and minimal `2`/`4`/`21`-cycles, contrasting sharply with imaginary
   `T_Z10` (`ClassNumberTwoGlidersAndBackwardSyracuseNilpotency`) which has an unbounded glider with `0`
   `(3)`-divisions (`(a, 2)` escape)!
3. Symmetric `u = √6` in `ℤ[√6] mod 2` exhibits Pell fixed point `-ε₆ = (-5, -2)` (`rqNorm 6 = 1`) and
   minimal `2`/`3`/`5`/`8`-cycles (while `mod 3` has `(0, 0)` and `2`-cycle `(-2, 1)`). -/
theorem real10_and_real6_cycles_vs_imag_and_ncrit :
    ((stepReal10Mod3 (3, 1))^[20] (13, 4) = (3712119, 1173875) ∧
      (10 : ℤ) ^ 13 < rqHeight 10 3712119 1173875) ∧
    (stepReal10Mod3 (0, 1) (-16, -5) = (-16, -5) ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal10Mod3 (0, 1)) (-19, -5) 2 ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal10Mod3 (0, 1)) (-7, -1) 4 ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal10Mod3 (0, 1)) (12, 8) 21) ∧
    (rqNorm 6 (-5) (-2) = 1 ∧
      stepReal6Mod2 (0, 1) (-5, -2) = (-5, -2) ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal6Mod2 (0, 1)) (-3, -1) 2 ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal6Mod2 (0, 1)) (2, 1) 3 ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal6Mod2 (0, 1)) (-21, -7) 5 ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal6Mod2 (0, 1)) (13, 5) 8 ∧
      stepReal6Mod3 (0, 1) (0, 0) = (0, 0) ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal6Mod3 (0, 1)) (-2, 1) 2) ∧
    ((10 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 ∧
      QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (12 : ℝ)) ∧
    (∀ k : ℕ, ∃ a' : ℤ, 14 ≤ a' ∧
      (ClassNumberTwoGlidersAndBackwardSyracuseNilpotency.T_Z10^[4 * k] (14, 2) = (a', 2))) := by
  have hnc := QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCrit_certified_values
  have hnc_lt12 : QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (12 : ℝ) := by
    unfold QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3
    have hpow : (3 : ℝ) ^ (9 : ℕ) < (12 : ℝ) ^ (4 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (3 : ℝ) 9, ← Real.rpow_natCast (12 : ℝ) 4,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hr
    norm_num at hr
    simpa using hr
  refine ⟨⟨by decide, by decide⟩,
    ⟨rfl,
      EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
        (stepReal10Mod3 (0, 1)) (-19, -5) 1 1 0 cert_r10_2,
      EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
        (stepReal10Mod3 (0, 1)) (-7, -1) 3 1 0 cert_r10_4,
      EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
        (stepReal10Mod3 (0, 1)) (12, 8) 5 4 0 cert_r10_21⟩,
    ⟨rfl, rfl,
      EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
        (stepReal6Mod2 (0, 1)) (-3, -1) 1 1 0 cert_r6m2_2,
      EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
        (stepReal6Mod2 (0, 1)) (2, 1) 2 1 0 cert_r6m2_3,
      EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
        (stepReal6Mod2 (0, 1)) (-21, -7) 4 1 0 cert_r6m2_5,
      EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
        (stepReal6Mod2 (0, 1)) (13, 5) 7 1 0 cert_r6m2_8,
      rfl,
      EuclideanImaginaryQuadraticCollatz.isPrimitiveCycle_of_checkExactPeriodChunked
        (stepReal6Mod3 (0, 1)) (-2, 1) 1 1 0 cert_r6m3_2⟩,
    ⟨by linarith [hnc.2.2.1], hnc_lt12⟩, ?_⟩
  intro k
  obtain ⟨a', ha', _hexp, heq⟩ := ClassNumberTwoGlidersAndBackwardSyracuseNilpotency.t_z10_glider_orbit (2 * k)
  simp only [Nat.mul_mod_right, ↓reduceIte] at heq
  rw [show 2 * (2 * k) = 4 * k by ring] at heq
  exact ⟨a', by omega, heq⟩

end RealQuadraticCollatzOrbits

/-!
## §4. Master Capstone Theorem (`real_quadratic_pell_unit_and_conductor_duality_master`)
-/

section MasterCapstone

/-- **Master Capstone Theorem (`real_quadratic_pell_unit_and_conductor_duality_master`)**:
Unifies across standard Lean foundations (`{propext, Classical.choice, Quot.sound}`):
1. **§1 Indefinite Pell-Unit Zero-Norm-Drift & Trace-Height Growth**:
   - All `8` fundamental Pell solutions `d ∈ {2, 3, 5, 6, 7, 10, 11, 13}` (`N(ε) = -1` on `{2, 5, 10, 13}`
     vs `N(ε) = +1` on `{3, 6, 7, 11}`) preserve `|rqNorm d (ε^n z)| = |rqNorm d z|` identically while
     unconditionally driving `rqHeight d (ε^n z) → ∞` for every `z ≠ 0`;
   - Exact algebraic non-multiplicativity `rqHeight d (x * y) < rqHeight d x * rqHeight d y` (`d ≥ 1`).
2. **§2 `mod 2, 3` Prime Splitting & Conductor-`2` vs Maximal `O_K` (`d ∈ {5, 13}`, `h = 2` `ℤ[√10]`)**:
   - Universal `mod 2` & `mod 3` laws + explicit conductor-`2` defect on `{5, 13}` (`2` inert `𝔽_4` in
     maximal `O_K` vs `(1, 1) ∉ 2 ℤ[√d]` with `4 ∣ rqNorm d 1 1`) vs class-number-`2` non-principal
     obstruction in `ℤ[√10]` (`∀ x y, |rqNorm 10 x y| ∉ {2, 3}`).
3. **§3 Certified Real-Quadratic Dynamics vs Conductor-`2` Gliders, Imaginary `ℤ[√-10]`, & `ℤ[φ]`/`ℤ[√2]`/`ℤ[√3]`**:
   - Global `u = ±1` convergence in `ℤ[√10] mod 3` (`(0, 0)`) and `ℤ[√6] mod 2` (`(0, 0)` & `4` fixed pts);
   - Pell unit `ε₁₀ = (3, 1)` `20`-step escape (`rqHeight 10 > 10^{13}`) vs `u = √10` finite `1`/`2`/`4`/`21`-cycles
     vs `ℤ[√-10]` unbounded glider (`10 < 11 < nCritUniformMod3 < 12`), plus `ℤ[√6]` Pell fixed point `(-5, -2)`
     & `2`/`3`/`5`/`8`-cycles;
   - Maximal `ℤ[φ]` (`T_1`, `T_φ` global convergence) vs conductor-`2` `ℤ[√5]` unbounded glider, plus `ℤ[√2]`,
     `ℤ[√3]`, and `ℤ[(1+√13)/2]` gliders! -/
theorem real_quadratic_pell_unit_and_conductor_duality_master :
    -- 1. Pell invariance, height explosion, & non-multiplicativity
    ((∀ entry ∈ pellTable,
        let (d, u, v, nrm) := entry
        2 ≤ d ∧ 1 ≤ u ∧ 1 ≤ v ∧ rqNorm d u v = nrm ∧ (nrm = 1 ∨ nrm = -1) ∧
        (∀ z : ℤ × ℤ, ∀ n : ℕ,
          (rqNorm d (rqMul d (rqPow d (u, v) n) z).1 (rqMul d (rqPow d (u, v) n) z).2).natAbs =
            (rqNorm d z.1 z.2).natAbs) ∧
        (∀ z : ℤ × ℤ, z ≠ (0, 0) → ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N,
          (M : ℤ) < rqHeight d (rqMul d (rqPow d (u, v) n) z).1
            (rqMul d (rqPow d (u, v) n) z).2)) ∧
      (∀ d : ℤ, 1 ≤ d →
        rqHeight d (rqMul d (1, 1) (1, -1)).1 (rqMul d (1, 1) (1, -1)).2 <
          rqHeight d 1 1 * rqHeight d 1 (-1))) ∧
    -- 2. mod 2, 3 splitting, conductor-2 defect on d in {5, 13}, & class-number-2 Z[sqrt(10)]
    ((∀ d ∈ ([5, 13] : List ℤ),
        (∀ x y : ℤ, normMaxOdd d x y % 2 = 0 → 2 ∣ x ∧ 2 ∣ y) ∧
        (4 ∣ rqNorm d 1 1 ∧ ¬ (2 ∣ (1 : ℤ) ∧ 2 ∣ (1 : ℤ))) ∧
        (∀ x y : ℤ, rqNorm d x y ≠ 2 ∧ rqNorm d x y ≠ -2)) ∧
      (∀ x y : ℤ, rqNorm 10 x y ≠ 2 ∧ rqNorm 10 x y ≠ -2 ∧
        rqNorm 10 x y ≠ 3 ∧ rqNorm 10 x y ≠ -3) ∧
      (∀ d ∈ ([2, 5, 11] : List ℤ), ∀ x y : ℤ, rqNorm d x y ≠ 3 ∧ rqNorm d x y ≠ -3)) ∧
    -- 3. Certified real-quadratic dynamics vs Z[sqrt(-10)] / conductor-2 Z[sqrt(5)] & Z[sqrt(2)]/Z[sqrt(3)]/Z[phi]
    ((∀ z : ℤ × ℤ, ∃ k : ℕ, k ≤ z.1.natAbs + 2 * z.2.natAbs + 2 ∧ (stepReal10Mod3 (1, 0))^[k] z = (0, 0)) ∧
      (∀ z : ℤ × ℤ, ∃ k : ℕ, k ≤ z.1.natAbs + 2 * z.2.natAbs + 4 ∧ (stepReal6Mod2 (-1, 0))^[k] z = (0, 0)) ∧
      ((stepReal10Mod3 (3, 1))^[20] (13, 4) = (3712119, 1173875) ∧
        (10 : ℤ) ^ 13 < rqHeight 10 3712119 1173875) ∧
      EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal10Mod3 (0, 1)) (12, 8) 21 ∧
      (stepReal6Mod2 (0, 1) (-5, -2) = (-5, -2) ∧
        EuclideanImaginaryQuadraticCollatz.IsPrimitiveCycle (stepReal6Mod2 (0, 1)) (13, 5) 8) ∧
      ((10 : ℝ) < QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 ∧
        QuadraticDriftThresholdsMersenneTwoCyclesAndRouteC.nCritUniformMod3 < (12 : ℝ)) ∧
      (∀ x : ZPhi, ∃ t : ℕ, (zPhiStep 1)^[t] x ∈ zPhiT1Attractor) ∧
      (∀ x : ZPhi, ∃ t : ℕ, (zPhiStep zPhiGen)^[t] x ∈ zPhiTphiAttractor) ∧
      (∀ b : ℤ, 0 ≤ b ∨ b ≤ -5 →
        ∀ M : ℤ, ∃ k : ℕ, M < |RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL.normSqrt5
          (RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL.T_Sqrt5^[k] (-7, b))|) ∧
      (∀ a : ℤ, 5 ≤ a →
        ∀ M : ℤ, ∃ k : ℕ, M < RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL.normZ13
          (RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL.T_Z13^[k] (a, 1))) ∧
      (∀ x : ZSqrt2, ∃ t : ℕ, (z2Step 1)^[t] x ∈ z2T1Attractor) ∧
      (z3Step z3Eps 0 = 0 ∧ (z3Step z3Eps)^[4] ⟨5, 2⟩ = ⟨5, 2⟩)) := by
  have hp := pell_eight_discs_unit_classification
  have hc := conductor_two_and_eight_discs_splitting_atlas
  have hr := real10_and_real6_cycles_vs_imag_and_ncrit
  have hq := real_quadratic_collatz_master
  have hg := RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL.real_quadratic_gliders_multifractal_tau_and_kl_master
  refine ⟨⟨hp.2, fun d hd => rqHeight_non_multiplicative hd⟩,
    ⟨hc.1.1, hc.2.1, hc.2.2.2.2⟩,
    ⟨real10_mod3_unit_global_zero (Or.inl rfl),
      real6_mod2_unit_global_attractor.1,
      hr.1, hr.2.1.2.2.2, ⟨hr.2.2.1.2.1, hr.2.2.1.2.2.2.2.2.1⟩, hr.2.2.2.1,
      hq.2.2.2.1, hq.2.2.2.2.1,
      hg.2.2.1, hg.2.2.2.2.1,
      hq.1.2.1, ⟨z3Teps_cycles.1, z3Teps_cycles.2.2.2.2⟩⟩⟩

end MasterCapstone

end RealQuadraticPellUnitNormIndefinitenessAndConductorDuality
end
