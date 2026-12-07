module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PowModTotient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 Wave 24: Universal All-Odd-`m` `2`-Term Telescoped `L^2` Identity (`[LP1A]`/`[LP1B]`),
# Exact Law of Total Covariance (`[LQ1]`), Multi-Level Wavelet-Martingale ANOVA (`[LR1]`),
# Exact `L = 2, q = 2` Bellman `ρ_+(2, 2) = 9/7` Theorem, & Formal Barrier #39 (`[LP1C]`)

100% pure deep Wall-1 theory (ZERO `ℂ`, ZERO `exp`, ZERO `Collatz/` deps, pure targeted Mathlib):
1. **Section 1 (`[LP1A]` + `[LP1B]` Universal All-Odd-`m ≥ 3` `2`-Term Telescoped `L^2` Identity & Odd-`m ≥ 5` Supercritical Explosion)**:
   - Explicit `m`-adic Syracuse transfer operator `mSyrStep m v_min N` & density `mSyrDens m v_min N` for **EVERY odd `m ≥ 3`**
     and EVERY `v_min : ℕ`, coinciding identically with Tao's `3`-adic `syrStepLR` / `syrDensR` at `m = 3`;
   - Exact all-odd-`m ≥ 3` `L^2` identity:
     `E[h_{N+1}^2] = (m / 3) * E[h_N^2] + (2 * m / 3) * E[1_{A_m} h_{N+1}(2u) h_N(ψ_m(u))]`;
   - **Exact `m = 3` Positive `shellL2` Cross-Correlation Identity (`∀ v_min, N ≥ 1`)**:
     `shellL2R v_min N = 2 * E[1_A h_{N+1}(2u) h_N(ψ(u))] = (4/3) * E_{ℤ_3^×}[1_B h_{N+1}(2u) h_N(ψ(u))] = (4/9) * E_B[h_{N+1}(2u) h_N(ψ(u))] > 0`;
   - **Unconditional Odd-`m ≥ 5` Supercritical Exponential `L^2` Explosion (`5x + 1` floor `(5/3)^N`!)**:
     `∀ m ≥ 5` odd, `∀ v_min, N`: `E[(mSyrDens m v_min N)^2] ≥ (m / 3 : ℝ) ^ N`.
2. **Section 2 (`[LQ1]` Exact Law of Total Covariance `shellL2^{(v_min)}(N + 1) = 10/21 + (4/9) Cov_within^{(v_min)}(N + 1)`)**:
   - Exact closed-form level-`1` and level-`2` densities and mod-`9` strata means for **EVERY `v_min : ℕ`**:
     * Even `v_min`: `μ_X = 9/14, μ_Y = 3/2, base = 3/7, Cov_between = +3/28` ⇒ `3/7 + (4/9)(3/28) = 10/21`;
     * Odd `v_min`: `μ_X = 13/14, μ_Y = 3/2, base = 13/21, Cov_between = -9/28` ⇒ `13/21 + (4/9)(-9/28) = 10/21`;
   - **Universal Exact Law of Total Covariance (`∀ v_min : ℕ, ∀ N ≥ 1`)**:
     `shellL2R v_min N = 10/21 + (4/9) * covWithin v_min N` and `covB v_min N = covBetween v_min N + covWithin v_min N`;
   - **1-Line Wall-1 Negative-Association Reduction**: `covWithin ≤ C ⇒ shellL2 ≤ 10/21 + (4/9) C` and linear `L^2` growth (`covWithin ≤ 0 ⇒ shellL2 ≤ 10/21`).
3. **Section 3 (`[LR1]` Universal Exact Multi-Level Wavelet-Martingale ANOVA & `L^2(B)` Energy Identity)**:
   - Exact martingale orthogonality on EVERY stratum `c ∈ {1, 2}` and EVERY `N ≥ 1`:
     `covStratum v_min N c = ∑ k ∈ Finset.range (N - 1), waveletCrossCovStratum v_min (k + 1) c`,
     `covWithin v_min N = ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1)`,
     **`shellL2R v_min N = 10/21 + (4/9) * ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1)`** (`N`-independent increments!);
   - Exact `[LR1]` `L^2(B)` energy identity `waveletVarY v_min k = (3/2) * shellL2R v_min k`,
     `waveletVarX v_min k ≤ (9/2) * shellL2R v_min (k + 1)`, exact Cauchy-Schwarz bound, & sharpened prefix-sum Wall-1 reduction!
4. **Section 4 (`[LQ1]` + `[LR1]` Exact `N = 3` (`mod 27`) Closed-Form Rational Theorem & `V ≥ 2` Positive-Covariance Falsification)**:
   - `SHIFT (v_min = 0)`: `c_{3,1} = +2664/67963`, `c_{3,2} = -7134/67963`, `covWithin = c_3 = -2235/67963 < 0`, `shellL2 = 31370/67963 < 10/21`, `covB > 0`;
   - `TRUE (v_min = 1)`: `c_{3,1} = +4050/67963`, `c_{3,2} = -8520/67963`, `covWithin = c_3 = -2235/67963 < 0`, `shellL2 = 31370/67963 < 10/21`, `covB < 0`
     (exact `SHIFT = TRUE` coincidence despite strictly distinct `mod 9` splits & opposite `Cov_B` signs!);
   - `V ≥ 2 (v_min = 2)`: `c_{3,1} = +20616/67963`, `c_{3,2} = +474/67963`, `covWithin = c_3 = +555/3577 > 0`, `shellL2 = 1950/3577 > 10/21`, `covB > 0`
     (brutal falsification of naive `Cov_B ≤ 0` & `Cov_within ≤ 0`!).
5. **Section 5 (`[LP1A]` Exact `L = 2, q = 2` Bellman `ρ_+(2, 2) = 9/7` Theorem FOR ALL `v_min : ℕ`)**:
   - Exact level-`2` fiber second-moment ratio `fiberAvgR 1 (h_2^2) w = (9/7) * h_1(w)^2` (`∀ v_min, ∀ w : ZMod 3`);
   - Exact fixed point `bellmanL2Q2 v_min (9/7) (h_2^2) = h_2^2`, feasibility `∀ ρ ≥ 9/7`, and strict infeasibility
     of ANY strictly positive `y > 0` for ALL `0 < ρ < 9/7` (`ρ_+(2, 2) = 9/7` identically across all `v_min : ℕ`!).
6. **Section 6 (`[LP1C]` Formal Barrier #39 — Universal Fixed-`L` Martingale-Jensen Obstruction)**:
   - For EVERY `v_min : ℕ`, EVERY `L ≥ 1`, EVERY `k : ℕ`, EVERY nonnegative weight `α_L : ZMod (3 ^ L) → ℝ`, and EVERY `q ≥ 1`:
     `E[α_L(π_L u) * h_{L+k+1}(u)^q] ≥ E[α_L(π_L u) * h_{L+k}(π_{L+k} u)^q]`,
     with **STRICT INEQUALITY `>`** whenever `q > 1` and `α_L` is strictly positive on `3 ∤ z` (`ρ_+(L, q) > 1` ALWAYS!).
7. **Section 7**: Unified Wave 24 Master Capstone.
-/

@[expose] public section

namespace WallOnePositiveShellCrossCorrelationTotalCovarianceAndBellmanBarrier39

open scoped BigOperators

/-!
## Section 0: Shared `m`-Adic & `3`-Adic Ring, Transfer Operators, and Fiber Projections
-/

private lemma three_pow_pos (N : ℕ) : 0 < 3 ^ N := pow_pos (by decide : 0 < 3) N

private instance instNeZeroThreePow (N : ℕ) : NeZero (3 ^ N) :=
  ⟨Nat.ne_of_gt (three_pow_pos N)⟩

private lemma m_pow_pos {m : ℕ} (hm : 3 ≤ m) (N : ℕ) : 0 < m ^ N :=
  pow_pos (by omega) N

private lemma coprime_two_of_odd {m : ℕ} (hodd : m % 2 = 1) : Nat.Coprime 2 m := by
  rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hodd

private lemma isUnit_two_zmodM {m : ℕ} (hodd : m % 2 = 1) (N : ℕ) : IsUnit (2 : ZMod (m ^ N)) := by
  simpa using (ZMod.isUnit_iff_coprime 2 (m ^ N)).mpr ((coprime_two_of_odd hodd).pow_right N)

/-- Modular inverse `2⁻¹` in `ZMod (m ^ N)` for odd `m`. -/
noncomputable def inv2M (m N : ℕ) (hodd : m % 2 = 1) : ZMod (m ^ N) :=
  ((ZMod.isUnit_iff_coprime 2 (m ^ N)).mpr ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).pow_right N)).unit.inv

private lemma two_mul_inv2M {m : ℕ} (hodd : m % 2 = 1) (N : ℕ) :
    (2 : ZMod (m ^ N)) * inv2M m N hodd = 1 := by
  unfold inv2M
  have hu : IsUnit (2 : ZMod (m ^ N)) :=
    (ZMod.isUnit_iff_coprime 2 (m ^ N)).mpr ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).pow_right N)
  have h := hu.unit.val_inv
  rwa [hu.unit_spec] at h

private lemma inv2M_mul_two {m : ℕ} (hodd : m % 2 = 1) (N : ℕ) :
    inv2M m N hodd * (2 : ZMod (m ^ N)) = 1 := by
  rw [mul_comm, two_mul_inv2M]

/-- Branch-`0` `m`-adic embedding `x ↦ 2^{-v_min} (m x + 1)` from `ZMod (m ^ N)` into `ZMod (m ^ (N + 1))`. -/
noncomputable def mBranchEmb (m v_min N : ℕ) (hodd : m % 2 = 1) (x : ZMod (m ^ N)) : ZMod (m ^ (N + 1)) :=
  inv2M m (N + 1) hodd ^ v_min * ((m * x.val + 1 : ℕ) : ZMod (m ^ (N + 1)))

/-- Active branch-`0` source term `(m / 2) * 1_{2^{v_min} y ≡ 1 mod m} * f((2^{v_min} y - 1)/m)`. -/
noncomputable def mSource (m v_min N : ℕ) (f : ZMod (m ^ N) → ℝ) (y : ZMod (m ^ (N + 1))) : ℝ :=
  if (2 ^ v_min * y.val) % m = 1 then
    ((m : ℝ) / 2) * f ((((2 : ZMod (m ^ (N + 1))) ^ v_min * y - 1).val / m : ℕ) : ZMod (m ^ N))
  else 0

/-- Exact `m`-adic Syracuse transfer operator `(I - (1/2) R_2)^{-1} ∘ mSource` for every odd `m ≥ 3`. -/
noncomputable def mSyrStep (m v_min N : ℕ) (f : ZMod (m ^ N) → ℝ) (y : ZMod (m ^ (N + 1))) : ℝ :=
  let P : ℕ := Nat.totient (m ^ (N + 1))
  (1 - (1 / 2 : ℝ) ^ P)⁻¹ *
    ∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ r * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ r * y)

/-- Iterated `m`-adic Syracuse density `h_N^{(m, v_min)}` (`h_0 ≡ 1`, `h_{N+1} = mSyrStep h_N`). -/
noncomputable def mSyrDens (m v_min : ℕ) : (N : ℕ) → ZMod (m ^ N) → ℝ
  | 0 => fun _ => 1
  | N + 1 => mSyrStep m v_min N (mSyrDens m v_min N)

/-- The `3`-adic affine `T_4` map `y ↦ 4 y + 1` on `ZMod (3 ^ N)`. -/
def t4Map (N : ℕ) (y : ZMod (3 ^ N)) : ZMod (3 ^ N) := 4 * y + 1

/-- Real-valued `3`-adic isometry lift `E_{v_min}` (`3/2` on branch `v_min`, `3/4` on `v_min + 1`). -/
noncomputable def liftER (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 / 2 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 / 4 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- Exact real resolvent `(I - (1/4) T_4)^{-1}` on `ZMod (3 ^ N)`. -/
noncomputable def resolventFR (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)

/-- Real-valued one-step `3`-adic Syracuse transfer operator `ℒ_{v_min} = E_{v_min} ∘ F`. -/
noncomputable def syrStepLR (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ (N + 1)) → ℝ :=
  liftER v_min N (resolventFR N f)

/-- Tao's real-valued `3`-adic Syracuse density `h_N^{(v_min)}` (`h_0 ≡ 1`, `h_{N+1} = ℒ_{v_min} h_N`). -/
noncomputable def syrDensR (v_min : ℕ) : (N : ℕ) → ZMod (3 ^ N) → ℝ
  | 0 => fun _ => 1
  | N + 1 => syrStepLR v_min N (syrDensR v_min N)

/-- `3`-adic branch embedding `x ↦ 2^{-(v_min + b)} (3 x + 1)` into `ZMod (3 ^ (N + 1))`. -/
noncomputable def branchEmb3 (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  inv2M 3 (N + 1) (by decide) ^ (v_min + b.val) * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))

/-- Canonical ring projection `ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N)`. -/
def projMod (N : ℕ) : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N) :=
  ZMod.castHom (by rw [pow_succ']; exact dvd_mul_left (3 ^ N) 3) (ZMod (3 ^ N))

/-- Canonical multi-level ring projection `ZMod (3 ^ (L + k)) →+* ZMod (3 ^ L)`. -/
def projModUp (L k : ℕ) : ZMod (3 ^ (L + k)) →+* ZMod (3 ^ L) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_add_right L k)) (ZMod (3 ^ L))

/-- Conditional expectation (fiber average) `P_N : (ZMod (3 ^ (N + 1)) → ℝ) → (ZMod (3 ^ N) → ℝ)`. -/
noncomputable def fiberAvgR (N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (1 / 3 : ℝ) *
    (g ((x.val : ℕ) : ZMod (3 ^ (N + 1))) +
      g (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
      g (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))))

/-- Iterated conditional expectation `P_L : (ZMod (3 ^ (L + k)) → ℝ) → (ZMod (3 ^ L) → ℝ)`. -/
noncomputable def iterFiberAvg (L : ℕ) : (k : ℕ) → (ZMod (3 ^ (L + k)) → ℝ) → (ZMod (3 ^ L) → ℝ)
  | 0, g => g
  | k + 1, g => iterFiberAvg L k (fiberAvgR (L + k) g)

/-- Exact shell `L^2` increment `shellL2R v_min N = E[(h_{N+1} - h_N ∘ π_N)^2]`. -/
noncomputable def shellL2R (v_min N : ℕ) : ℝ :=
  (3 ^ (N + 1) : ℝ)⁻¹ *
    ∑ u : ZMod (3 ^ (N + 1)), (syrDensR v_min (N + 1) u - syrDensR v_min N (projMod N u)) ^ 2

-- Core m-adic arithmetic helpers:
private lemma two_pow_totient_eq_one {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (N : ℕ) :
    (2 : ZMod (m ^ (N + 1))) ^ Nat.totient (m ^ (N + 1)) = 1 := by
  have h1lt : 1 < m ^ (N + 1) := by
    have : m ^ 1 ≤ m ^ (N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at this; omega
  have hcop : Nat.Coprime 2 (m ^ (N + 1)) := (coprime_two_of_odd hodd).pow_right (N + 1)
  have hmod := Nat.pow_totient_mod_eq_one h1lt hcop
  have hcast : ((2 ^ Nat.totient (m ^ (N + 1)) : ℕ) : ZMod (m ^ (N + 1))) =
      (((2 ^ Nat.totient (m ^ (N + 1)) % m ^ (N + 1) : ℕ) : ZMod (m ^ (N + 1)))) :=
    (ZMod.natCast_mod _ _).symm
  rw [hmod, Nat.cast_one] at hcast
  simpa using hcast

private lemma totient_m_pow_pos {m : ℕ} (hm : 3 ≤ m) (N : ℕ) : 0 < Nat.totient (m ^ (N + 1)) :=
  Nat.totient_pos.mpr (m_pow_pos hm (N + 1))

private lemma mSyrStep_eq {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (v_min N : ℕ)
    (f : ZMod (m ^ N) → ℝ) (y : ZMod (m ^ (N + 1))) :
    mSyrStep m v_min N f y - (1 / 2 : ℝ) * mSyrStep m v_min N f (2 * y) = mSource m v_min N f y := by
  unfold mSyrStep
  set P : ℕ := Nat.totient (m ^ (N + 1))
  have hPpos : 0 < P := totient_m_pow_pos hm N
  have hq_ne : (1 - (1 / 2 : ℝ) ^ P) ≠ 0 := by
    have : (1 / 2 : ℝ) ^ P < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hPpos)
    linarith
  have hshift :
      (∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ r * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ r * y)) -
      (1 / 2 : ℝ) * (∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ r * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ r * (2 * y))) =
      (1 - (1 / 2 : ℝ) ^ P) * mSource m v_min N f y := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : ℕ,
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ r * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ r * (2 * y))) =
        (1 / 2 : ℝ) ^ (r + 1) * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ (r + 1) * y) := by
      intro r
      rw [pow_succ' (1 / 2 : ℝ) r, pow_succ (2 : ZMod (m ^ (N + 1))) r]; ring_nf
    simp_rw [hterm]
    have hsplit1 : ∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ r * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ r * y) =
        mSource m v_min N f y +
          ∑ r ∈ Finset.range (P - 1), (1 / 2 : ℝ) ^ (r + 1) * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ (r + 1) * y) := by
      conv_lhs => rw [show P = (P - 1) + 1 by omega, Finset.sum_range_succ']
      simp [add_comm]
    have hsplit2 : ∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 1) * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ (r + 1) * y) =
        (∑ r ∈ Finset.range (P - 1), (1 / 2 : ℝ) ^ (r + 1) * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ (r + 1) * y)) +
        (1 / 2 : ℝ) ^ P * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ P * y) := by
      conv_lhs => rw [show P = (P - 1) + 1 by omega, Finset.sum_range_succ]
      rw [show (P - 1) + 1 = P by omega]
    rw [hsplit1, hsplit2, two_pow_totient_eq_one hm hodd N, one_mul]; ring
  dsimp only
  have hfac :
      (1 - (1 / 2 : ℝ) ^ P)⁻¹ * (∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ r * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ r * y)) -
      (1 / 2 : ℝ) * ((1 - (1 / 2 : ℝ) ^ P)⁻¹ * (∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ r * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ r * (2 * y)))) =
      (1 - (1 / 2 : ℝ) ^ P)⁻¹ *
        ((∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ r * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ r * y)) -
         (1 / 2 : ℝ) * (∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ r * mSource m v_min N f ((2 : ZMod (m ^ (N + 1))) ^ r * (2 * y)))) := by ring
  rw [hfac, hshift, inv_mul_cancel_left₀ hq_ne]

private lemma one_sub_half_R2_inj_m {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (N : ℕ)
    (d : ZMod (m ^ (N + 1)) → ℝ)
    (hd : ∀ y : ZMod (m ^ (N + 1)), d y = (1 / 2 : ℝ) * d (2 * y)) :
    ∀ y : ZMod (m ^ (N + 1)), d y = 0 := by
  have hiter : ∀ k : ℕ, ∀ y : ZMod (m ^ (N + 1)),
      d y = (1 / 2 : ℝ) ^ k * d ((2 : ZMod (m ^ (N + 1))) ^ k * y) := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ihk =>
      intro y
      rw [pow_succ' (1 / 2 : ℝ) k, mul_assoc, pow_succ (2 : ZMod (m ^ (N + 1))) k, mul_assoc,
        ← ihk (2 * y), ← hd y]
  intro y
  have hPpos : 0 < Nat.totient (m ^ (N + 1)) := totient_m_pow_pos hm N
  have hper := hiter (Nat.totient (m ^ (N + 1))) y
  rw [two_pow_totient_eq_one hm hodd N, one_mul] at hper
  have hlt : (1 / 2 : ℝ) ^ Nat.totient (m ^ (N + 1)) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hPpos)
  nlinarith

private lemma mSyrStep_unique {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (v_min N : ℕ)
    (f : ZMod (m ^ N) → ℝ) (h : ZMod (m ^ (N + 1)) → ℝ)
    (hh : ∀ y : ZMod (m ^ (N + 1)), h y - (1 / 2 : ℝ) * h (2 * y) = mSource m v_min N f y) :
    h = mSyrStep m v_min N f := by
  funext y
  have hd : ∀ z : ZMod (m ^ (N + 1)),
      (h z - mSyrStep m v_min N f z) = (1 / 2 : ℝ) * (h (2 * z) - mSyrStep m v_min N f (2 * z)) := by
    intro z
    have h1 := hh z; have h2 := mSyrStep_eq hm hodd v_min N f z; linarith
  exact sub_eq_zero.mp (one_sub_half_R2_inj_m hm hodd N _ hd y)

private lemma mSyrStep_nonneg {m : ℕ} (hm : 3 ≤ m) (v_min N : ℕ) (f : ZMod (m ^ N) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (y : ZMod (m ^ (N + 1))) : 0 ≤ mSyrStep m v_min N f y := by
  unfold mSyrStep
  have hPpos : 0 < Nat.totient (m ^ (N + 1)) := totient_m_pow_pos hm N
  have h1m : 0 < 1 - (1 / 2 : ℝ) ^ Nat.totient (m ^ (N + 1)) := by
    have : (1 / 2 : ℝ) ^ Nat.totient (m ^ (N + 1)) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hPpos)
    linarith
  apply mul_nonneg (inv_nonneg.mpr h1m.le)
  apply Finset.sum_nonneg; intro r _
  apply mul_nonneg (by positivity)
  unfold mSource; split_ifs
  · exact mul_nonneg (by positivity) (hf _)
  · exact le_rfl

private lemma mSyrDens_nonneg {m : ℕ} (hm : 3 ≤ m) (v_min N : ℕ) (u : ZMod (m ^ N)) :
    0 ≤ mSyrDens m v_min N u := by
  induction N with
  | zero => simp [mSyrDens]
  | succ N ih => exact mSyrStep_nonneg hm v_min N (mSyrDens m v_min N) ih u

private lemma mBranchEmb_val_lt {m : ℕ} (hm : 3 ≤ m) (N : ℕ) (x : ZMod (m ^ N)) :
    m * x.val + 1 < m ^ (N + 1) := by
  have : NeZero (m ^ N) := ⟨Nat.ne_of_gt (m_pow_pos hm N)⟩
  have hlt := x.val_lt
  have hpow : m ^ (N + 1) = m * m ^ N := pow_succ' m N
  nlinarith

private lemma two_pow_mul_mBranchEmb {m : ℕ} (hodd : m % 2 = 1) (v_min N : ℕ) (x : ZMod (m ^ N)) :
    (2 : ZMod (m ^ (N + 1))) ^ v_min * mBranchEmb m v_min N hodd x =
      ((m * x.val + 1 : ℕ) : ZMod (m ^ (N + 1))) := by
  unfold mBranchEmb
  rw [← mul_assoc, ← mul_pow, two_mul_inv2M hodd, one_pow, one_mul]

private lemma val_mod_m_eq_mul_mod_m {m : ℕ} (hm : 3 ≤ m) (N k : ℕ) (y : ZMod (m ^ (N + 1))) :
    ((2 : ZMod (m ^ (N + 1))) ^ k * y).val % m = (2 ^ k * y.val) % m := by
  have : NeZero (m ^ (N + 1)) := ⟨Nat.ne_of_gt (m_pow_pos hm (N + 1))⟩
  have h : (2 : ZMod (m ^ (N + 1))) ^ k * y = ((2 ^ k * y.val : ℕ) : ZMod (m ^ (N + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    push_cast; rfl
  rw [h, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self m (Nat.succ_ne_zero N))]

private lemma mBranchEmb_mod_m {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (v_min N : ℕ) (x : ZMod (m ^ N)) :
    (2 ^ v_min * (mBranchEmb m v_min N hodd x).val) % m = 1 := by
  have : NeZero (m ^ (N + 1)) := ⟨Nat.ne_of_gt (m_pow_pos hm (N + 1))⟩
  rw [← val_mod_m_eq_mul_mod_m hm N v_min, two_pow_mul_mBranchEmb hodd, ZMod.val_natCast,
    Nat.mod_eq_of_lt (mBranchEmb_val_lt hm N x)]
  rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

private lemma mSource_mBranchEmb {m : ℕ} (hm : 3 ≤ m) (hodd : m % 2 = 1) (v_min N : ℕ)
    (f : ZMod (m ^ N) → ℝ) (x : ZMod (m ^ N)) :
    mSource m v_min N f (mBranchEmb m v_min N hodd x) = ((m : ℝ) / 2) * f x := by
  have : NeZero (m ^ N) := ⟨Nat.ne_of_gt (m_pow_pos hm N)⟩
  have : NeZero (m ^ (N + 1)) := ⟨Nat.ne_of_gt (m_pow_pos hm (N + 1))⟩
  unfold mSource
  rw [mBranchEmb_mod_m hm hodd v_min N x]; simp only [↓reduceIte]
  rw [two_pow_mul_mBranchEmb hodd]
  have hsub : ((m * x.val + 1 : ℕ) : ZMod (m ^ (N + 1))) - 1 = ((m * x.val : ℕ) : ZMod (m ^ (N + 1))) := by
    push_cast; ring
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := mBranchEmb_val_lt hm N x; omega),
    Nat.mul_div_right _ (by omega), ZMod.natCast_zmod_val]

private lemma mBranchEmb_bij_active {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : m % 2 = 1) (v_min N : ℕ)
    (g : ZMod (m ^ (N + 1)) → ℝ)
    (hg0 : ∀ y : ZMod (m ^ (N + 1)), (2 ^ v_min * y.val) % m ≠ 1 → g y = 0) :
    ∑ y : ZMod (m ^ (N + 1)), g y = ∑ x : ZMod (m ^ N), g (mBranchEmb m v_min N hodd x) := by
  have hfilt : ∑ y : ZMod (m ^ (N + 1)), g y =
      ∑ y ∈ Finset.univ.filter (fun y : ZMod (m ^ (N + 1)) => (2 ^ v_min * y.val) % m = 1), g y := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : ZMod (m ^ (N + 1)) => (2 ^ v_min * y.val) % m = 1) g]
    have hz : ∑ y ∈ Finset.univ.filter (fun y : ZMod (m ^ (N + 1)) => ¬ (2 ^ v_min * y.val) % m = 1), g y = 0 :=
      Finset.sum_eq_zero fun y hy => hg0 y (Finset.mem_filter.mp hy).2
    rw [hz, add_zero]
  rw [hfilt]
  refine (Finset.sum_bij (fun (x : ZMod (m ^ N)) _ => mBranchEmb m v_min N hodd x) ?_ ?_ ?_ ?_).symm
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mBranchEmb_mod_m hm hodd v_min N x⟩
  · intro a _ b _ heq
    have hmul := congrArg (fun z => (2 : ZMod (m ^ (N + 1))) ^ v_min * z) heq
    rw [two_pow_mul_mBranchEmb hodd, two_pow_mul_mBranchEmb hodd] at hmul
    have hv := congrArg ZMod.val hmul
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mBranchEmb_val_lt hm N a),
      Nat.mod_eq_of_lt (mBranchEmb_val_lt hm N b)] at hv
    exact ZMod.val_injective (m ^ N) (by nlinarith)
  · intro y hy
    have hmod1 : (2 ^ v_min * y.val) % m = 1 := (Finset.mem_filter.mp hy).2
    set A : ZMod (m ^ (N + 1)) := (2 : ZMod (m ^ (N + 1))) ^ v_min * y
    have hAmod : A.val % m = 1 := by
      dsimp only [A]; rw [val_mod_m_eq_mul_mod_m hm N v_min y, hmod1]
    have hAlt : A.val < m ^ (N + 1) := A.val_lt
    have hq_lt : (A.val - 1) / m < m ^ N := by
      have hpow : m ^ (N + 1) = m * m ^ N := pow_succ' m N
      exact Nat.div_lt_of_lt_mul (by omega)
    let x : ZMod (m ^ N) := (((A.val - 1) / m : ℕ) : ZMod (m ^ N))
    refine ⟨x, Finset.mem_univ _, ?_⟩
    apply ((isUnit_two_zmodM hodd (N + 1)).pow v_min).mul_left_cancel
    rw [two_pow_mul_mBranchEmb hodd]
    have hxval : x.val = (A.val - 1) / m := by
      dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
    have hdiv : m * ((A.val - 1) / m) + 1 = A.val := by
      have hApos : 1 ≤ A.val := by
        by_contra h0
        have hAz : A.val = 0 := by omega
        rw [hAz, Nat.zero_mod] at hAmod; omega
      have hsub_eq : A.val - 1 = m * (A.val / m) := by
        have := (Nat.div_add_mod A.val m).symm; rw [hAmod] at this; omega
      have hm_dvd : m ∣ (A.val - 1) := ⟨A.val / m, hsub_eq⟩
      have := Nat.mul_div_cancel' hm_dvd
      omega
    rw [hxval, hdiv, ZMod.natCast_zmod_val]
  · intro _ _; rfl

-- 3-adic T_4 orbit & resolvent helpers (mirroring Wave 23 in pure ℝ):
private lemma four_pow_three_pow_sub_one_exact (k : ℕ) :
    3 ^ (k + 1) ∣ 4 ^ (3 ^ k) - 1 ∧ ¬ (3 ^ (k + 2) ∣ 4 ^ (3 ^ k) - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨hd, hnd⟩
    rcases hd with ⟨u, hu⟩
    have hge1 : 1 ≤ 4 ^ (3 ^ k) := Nat.one_le_pow _ _ (by decide)
    have h4eq : 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u := by omega
    have hu_mod : u % 3 ≠ 0 := by
      intro hu0; rcases Nat.dvd_of_mod_eq_zero hu0 with ⟨v, hv⟩
      apply hnd; refine ⟨v, ?_⟩; rw [hu, hv, pow_succ (3 : ℕ) (k + 1)]; ring
    have hcube : 4 ^ (3 ^ (k + 1)) - 1 =
        3 ^ (k + 2) * (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) := by
      have hpow : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by rw [← pow_mul, ← pow_succ]
      rw [hpow, h4eq]
      have h3k1 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
      have hexp : (1 + 3 ^ (k + 1) * u) ^ 3 =
          1 + 3 ^ (k + 2) * (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) := by
        have h3cube : (3 ^ (k + 1)) ^ 3 = (3 * 3 ^ (k + 1)) * 3 ^ (2 * k + 1) := by
          rw [← pow_mul, ← pow_succ', ← pow_add]; congr 1; omega
        calc
          (1 + 3 ^ (k + 1) * u) ^ 3
              = 1 + (3 * 3 ^ (k + 1)) * u + (3 * 3 ^ (k + 1)) * (3 ^ (k + 1) * u ^ 2) +
                (3 ^ (k + 1)) ^ 3 * u ^ 3 := by ring
          _ = 1 + (3 * 3 ^ (k + 1)) * u + (3 * 3 ^ (k + 1)) * (3 ^ (k + 1) * u ^ 2) +
                (3 * 3 ^ (k + 1)) * (3 ^ (2 * k + 1) * u ^ 3) := by rw [h3cube]; ring
          _ = 1 + 3 ^ (k + 2) * (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) := by
                rw [← h3k1]; ring
      omega
    constructor
    · exact ⟨u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2), hcube⟩
    · intro hdiv
      rw [hcube, pow_succ (3 : ℕ) (k + 2)] at hdiv
      have h3dvd : 3 ∣ u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2) :=
        (Nat.mul_dvd_mul_iff_left (three_pow_pos (k + 2))).mp hdiv
      have h3u1 : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
      have h3u2 : 3 ∣ 3 ^ (2 * k + 1) := dvd_pow_self 3 (by omega)
      have hmod1 : (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2) % 3 = 1 := by
        rcases h3u1 with ⟨a, ha⟩; rcases h3u2 with ⟨b, hb⟩
        rw [ha, hb, show 1 + 3 * a * u + 3 * b * u ^ 2 = 1 + 3 * (a * u + b * u ^ 2) by ring]; omega
      have hmul0 : (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd h3dvd
      rw [Nat.mul_mod, hmod1] at hmul0; omega

private lemma three_pow_dvd_four_pow_sub_one_iff (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    3 ^ N ∣ 4 ^ m - 1 ↔ 3 ^ (N - 1) ∣ m := by
  constructor
  · intro hdvd
    induction N generalizing m with
    | zero => omega
    | succ N ih =>
      rcases N with _ | N
      · simp
      · have hN1 : 1 ≤ N + 1 := by omega
        have hd_prev : 3 ^ (N + 1) ∣ 4 ^ m - 1 :=
          dvd_trans (by rw [pow_succ (3 : ℕ) (N + 1)]; exact dvd_mul_right (3 ^ (N + 1)) 3) hdvd
        rcases ih hN1 m hd_prev with ⟨q, rfl⟩
        have hbase := four_pow_three_pow_sub_one_exact N
        rcases hbase.1 with ⟨u, hu⟩
        have hu_mod : u % 3 ≠ 0 := by
          intro h0; rcases Nat.dvd_of_mod_eq_zero h0 with ⟨v, hv⟩
          apply hbase.2; refine ⟨v, ?_⟩; rw [hu, hv, pow_succ (3 : ℕ) (N + 1)]; ring
        have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
        have h4eq : 4 ^ (3 ^ N) = 1 + 3 ^ (N + 1) * u := by omega
        have hmod_step : ∀ r : ℕ,
            ((4 ^ (3 ^ N) : ZMod (3 ^ (N + 2))) ^ r) =
              1 + ((r * u * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) := by
          intro r; induction r with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ (4 ^ (3 ^ N) : ZMod (3 ^ (N + 2))) r, ihr]
            have h4z : (4 ^ (3 ^ N) : ZMod (3 ^ (N + 2))) =
                1 + ((u * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) := by
              have hcast : ((4 ^ (3 ^ N) : ℕ) : ZMod (3 ^ (N + 2))) =
                  ((1 + 3 ^ (N + 1) * u : ℕ) : ZMod (3 ^ (N + 2))) := by rw [h4eq]
              push_cast at hcast ⊢; linear_combination hcast
            rw [h4z]
            have hsq : ((3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) *
                ((3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) = 0 := by
              rw [← Nat.cast_mul]; apply (ZMod.natCast_eq_zero_iff _ _).mpr
              rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
            push_cast at hsq ⊢
            linear_combination (r : ZMod (3 ^ (N + 2))) * (u : ZMod (3 ^ (N + 2))) ^ 2 * hsq
        have hq0 : ((q * u * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) = 0 := by
          have h4mq : (4 ^ (3 ^ N * q) : ZMod (3 ^ (N + 2))) = 1 := by
            have hge2 : 1 ≤ 4 ^ (3 ^ N * q) := Nat.one_le_pow _ _ (by decide)
            have h0 : ((4 ^ (3 ^ N * q) - 1 : ℕ) : ZMod (3 ^ (N + 2))) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
            rw [Nat.cast_sub hge2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
            exact sub_eq_zero.mp h0
          have h1 := hmod_step q
          rw [← pow_mul, h4mq] at h1; linear_combination -h1
        have hdiv_qu : 3 ^ (N + 2) ∣ q * u * 3 ^ (N + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hq0
        rw [pow_succ (3 : ℕ) (N + 1), mul_comm (3 ^ (N + 1)) 3] at hdiv_qu
        have h3qu : 3 ∣ q * u := (Nat.mul_dvd_mul_iff_right (three_pow_pos (N + 1))).mp hdiv_qu
        have h3q : 3 ∣ q := by
          rcases Nat.prime_three.dvd_mul.mp h3qu with hq3 | hu3
          · exact hq3
          · exact absurd (Nat.mod_eq_zero_of_dvd hu3) hu_mod
        rcases h3q with ⟨c, rfl⟩
        simp only [Nat.add_sub_cancel]
        exact ⟨c, by rw [pow_succ (3 : ℕ) N]; ring⟩
  · rintro ⟨q, rfl⟩
    have hbase := (four_pow_three_pow_sub_one_exact (N - 1)).1
    rw [Nat.sub_add_cancel hN] at hbase
    have hge : 1 ≤ 4 ^ (3 ^ (N - 1)) := Nat.one_le_pow _ _ (by decide)
    have h1 : (4 ^ (3 ^ (N - 1)) : ZMod (3 ^ N)) = 1 := by
      have h0 : ((4 ^ (3 ^ (N - 1)) - 1 : ℕ) : ZMod (3 ^ N)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hbase
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have hge2 : 1 ≤ 4 ^ (3 ^ (N - 1) * q) := Nat.one_le_pow _ _ (by decide)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hge2, Nat.cast_pow, Nat.cast_ofNat, pow_mul, h1, one_pow,
      Nat.cast_one, sub_self]

private lemma t4Map_iterate_closed (N m : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map N)^[m] y = (4 : ZMod (3 ^ N)) ^ m * y + (((4 ^ m - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]; unfold t4Map
    have h3dvd : 3 ∣ 4 ^ m - 1 := by
      have hge : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by decide)
      have hmod : 4 ^ m % 3 = 1 := by rw [Nat.pow_mod]; simp
      omega
    have hrec : (4 ^ (m + 1) - 1) / 3 = 4 * ((4 ^ m - 1) / 3) + 1 := by
      have h1 : 4 ^ m - 1 = 3 * ((4 ^ m - 1) / 3) := (Nat.mul_div_cancel' h3dvd).symm
      have hge : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by decide)
      have h4m : 4 ^ (m + 1) - 1 = 3 * (4 * ((4 ^ m - 1) / 3) + 1) := by rw [pow_succ']; omega
      rw [h4m, Nat.mul_div_right _ (by decide)]
    rw [hrec, pow_succ']; push_cast; ring

private lemma t4Map_iterate_three_pow (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map N)^[3 ^ N] y = y := by
  rw [t4Map_iterate_closed]
  rcases (four_pow_three_pow_sub_one_exact N).1 with ⟨u, hu⟩
  have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
  have h4eq : (4 : ZMod (3 ^ N)) ^ (3 ^ N) = 1 := by
    have hdN : 3 ^ N ∣ 4 ^ (3 ^ N) - 1 := ⟨3 * u, by rw [hu, pow_succ']; ring⟩
    have h0 : ((4 ^ (3 ^ N) - 1 : ℕ) : ZMod (3 ^ N)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdN
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hdiv : ((4 ^ (3 ^ N) - 1) / 3 : ℕ) = 3 ^ N * u := by
    rw [hu, pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
  rw [h4eq, one_mul, hdiv, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private lemma t4Map_bijective (N : ℕ) : Function.Bijective (t4Map N) := by
  have h4u : IsUnit (4 : ZMod (3 ^ N)) := by
    simpa using (ZMod.isUnit_iff_coprime 4 (3 ^ N)).mpr ((by decide : Nat.Coprime 4 3).pow_right N)
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z => h4u.unit.inv * (z - 1), ?_, ?_⟩
  · intro y; dsimp only; unfold t4Map
    rw [add_sub_cancel_right, ← mul_assoc, show h4u.unit.inv * 4 = 1 by
      have h := h4u.unit.inv_val; rwa [h4u.unit_spec] at h, one_mul]
  · intro z; dsimp only; unfold t4Map
    rw [← mul_assoc, show (4 : ZMod (3 ^ N)) * h4u.unit.inv = 1 by
      have h := h4u.unit.val_inv; rwa [h4u.unit_spec] at h, one_mul, sub_add_cancel]

private lemma t4Map_orbit_surjective (N : ℕ) (x : ZMod (3 ^ N)) :
    Function.Surjective (fun t : Fin (3 ^ N) => (t4Map N)^[t.val] x) := by
  have hbij0 : Function.Bijective (fun t : Fin (3 ^ N) => (t4Map N)^[t.val] (0 : ZMod (3 ^ N))) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, ZMod.card]⟩
    intro a b hab
    have hle_imp : ∀ i j : Fin (3 ^ N), i.val ≤ j.val →
        (t4Map N)^[i.val] 0 = (t4Map N)^[j.val] 0 → i = j := by
      intro i j hij heq
      have hdiff : (t4Map N)^[j.val - i.val] 0 = 0 := by
        have h1 : (t4Map N)^[i.val] ((t4Map N)^[j.val - i.val] 0) = (t4Map N)^[i.val] 0 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij]; exact heq.symm
        exact ((t4Map_bijective N).1.iterate i.val) h1
      rw [t4Map_iterate_closed, mul_zero, zero_add] at hdiff
      have hdvd : 3 ^ N ∣ (4 ^ (j.val - i.val) - 1) / 3 := (ZMod.natCast_eq_zero_iff _ _).mp hdiff
      have hdvd1 : 3 ^ (N + 1) ∣ 4 ^ (j.val - i.val) - 1 := by
        have h3 : 3 ∣ 4 ^ (j.val - i.val) - 1 := by
          have hge : 1 ≤ 4 ^ (j.val - i.val) := Nat.one_le_pow _ _ (by decide)
          have hmod : 4 ^ (j.val - i.val) % 3 = 1 := by rw [Nat.pow_mod]; simp
          omega
        rcases hdvd with ⟨q, hq⟩; refine ⟨q, ?_⟩
        have hmul := Nat.mul_div_cancel' h3; rw [hq] at hmul; rw [pow_succ']; linarith
      have hdvdN : 3 ^ N ∣ j.val - i.val := by
        simpa using (three_pow_dvd_four_pow_sub_one_iff (N + 1) (by omega) (j.val - i.val)).mp hdvd1
      have hlt : j.val - i.val < 3 ^ N := by have := j.isLt; omega
      have hzero : j.val - i.val = 0 := by
        by_contra hne; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvdN; omega
      exact Fin.ext (by omega)
    rcases le_total a.val b.val with h | h
    · exact hle_imp a b h hab
    · exact (hle_imp b a h hab.symm).symm
  intro y
  rcases hbij0.2 x with ⟨tx, htx⟩
  rcases hbij0.2 y with ⟨ty, hty⟩
  let d : ℕ := (3 ^ N + ty.val - tx.val) % 3 ^ N
  refine ⟨⟨d, Nat.mod_lt _ (three_pow_pos N)⟩, ?_⟩
  dsimp only
  rw [← htx, ← hty, ← Function.iterate_add_apply]
  have hper : ∀ m : ℕ, (t4Map N)^[m] (0 : ZMod (3 ^ N)) = (t4Map N)^[m % 3 ^ N] 0 := fun m => by
    have hdiv : m = m % 3 ^ N + 3 ^ N * (m / 3 ^ N) := by have := Nat.div_add_mod m (3 ^ N); linarith
    have hq : ∀ q : ℕ, (t4Map N)^[3 ^ N * q] (0 : ZMod (3 ^ N)) = 0 := fun q => by
      induction q with
      | zero => rfl
      | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, t4Map_iterate_three_pow, ihq]
    conv_lhs => rw [hdiv, Function.iterate_add_apply, hq]
  rw [hper (d + tx.val)]
  have hmod : (d + tx.val) % 3 ^ N = ty.val := by
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show 3 ^ N + ty.val - tx.val + tx.val = 3 ^ N + ty.val by have := tx.isLt; omega,
      Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ty.isLt]
  rw [hmod]

private lemma resolventFR_eq (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventFR N f x - (1 / 4 : ℝ) * resolventFR N f (t4Map N x) = f x := by
  unfold resolventFR
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  have hne : 1 - (1 / 4 : ℝ) ^ (3 ^ N) ≠ 0 := by linarith
  have hshift :
      (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) -
      (1 / 4 : ℝ) * (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x))) =
      (1 - (1 / 4 : ℝ) ^ (3 ^ N)) * f x := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : ℕ,
        (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x))) =
        (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map N)^[r + 1] x) := fun r => by
      rw [pow_succ' (1 / 4 : ℝ) r, Function.iterate_succ_apply]; ring
    simp_rw [hterm]
    have hsp1 : ∀ (M : ℕ) (a : ℕ → ℝ), 0 < M →
        ∑ r ∈ Finset.range M, a r = a 0 + ∑ r ∈ Finset.range (M - 1), a (r + 1) := by
      intro M a hM; conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
      simp [add_comm]
    have hsp2 : ∀ (M : ℕ) (a : ℕ → ℝ), 0 < M →
        ∑ r ∈ Finset.range M, a (r + 1) = (∑ r ∈ Finset.range (M - 1), a (r + 1)) + a M := by
      intro M a hM; conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
      rw [show (M - 1) + 1 = M by omega]
    have h1 := hsp1 (3 ^ N) (fun r => (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) (three_pow_pos N)
    have h2 := hsp2 (3 ^ N) (fun r => (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) (three_pow_pos N)
    simp only [pow_zero, one_mul, Function.iterate_zero_apply] at h1
    rw [h1, h2, t4Map_iterate_three_pow]; ring
  have hfac :
      (1 - (1 / 4 : ℝ) ^ 3 ^ N)⁻¹ * (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) -
      (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ 3 ^ N)⁻¹ * (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x)))) =
      (1 - (1 / 4 : ℝ) ^ 3 ^ N)⁻¹ *
        ((∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) -
         (1 / 4 : ℝ) * (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x)))) := by ring
  rw [hfac, hshift, inv_mul_cancel_left₀ hne]

private lemma resolventFR_unique (N : ℕ) (f u : ZMod (3 ^ N) → ℝ)
    (hu : ∀ x : ZMod (3 ^ N), u x - (1 / 4 : ℝ) * u (t4Map N x) = f x) :
    u = resolventFR N f := by
  funext x
  let d : ZMod (3 ^ N) → ℝ := fun y => u y - resolventFR N f y
  have hd : ∀ y : ZMod (3 ^ N), d y = (1 / 4 : ℝ) * d (t4Map N y) := by
    intro y; dsimp only [d]; have h1 := hu y; have h2 := resolventFR_eq N f y; linarith
  have hiter : ∀ k : ℕ, ∀ y : ZMod (3 ^ N), d y = (1 / 4 : ℝ) ^ k * d ((t4Map N)^[k] y) := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ihk => intro y; rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ← ihk (t4Map N y), ← hd y]
  have hper := hiter (3 ^ N) x
  rw [t4Map_iterate_three_pow] at hper
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  have hd0 : d x = 0 := by nlinarith
  exact sub_eq_zero.mp hd0

private lemma resolventFR_pos (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (hf0 : ∀ z, 0 ≤ f z)
    (hpos : ∃ z, 0 < f z) (x : ZMod (3 ^ N)) : 0 < resolventFR N f x := by
  unfold resolventFR
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  apply mul_pos (inv_pos.mpr (by linarith))
  rcases hpos with ⟨z, hz⟩
  rcases t4Map_orbit_surjective N x z with ⟨t, ht⟩
  have hle := Finset.single_le_sum
    (f := fun r => (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x))
    (fun r _ => mul_nonneg (by positivity) (hf0 _)) (Finset.mem_range.mpr t.isLt)
  dsimp only at ht
  rw [ht] at hle
  have htpos : 0 < (1 / 4 : ℝ) ^ t.val * f z := mul_pos (by positivity) hz
  linarith

private lemma branchEmb3_eq_mBranchEmb (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    branchEmb3 v_min N 0 x = mBranchEmb 3 v_min N (by decide) x := by
  unfold branchEmb3 mBranchEmb; simp

private lemma two_pow_mul_branchEmb3 (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * branchEmb3 v_min N b x =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold branchEmb3
  rw [← mul_assoc, ← mul_pow, two_mul_inv2M (by decide), one_pow, one_mul]

private lemma branchEmb3_mod3_zero (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ v_min * (branchEmb3 v_min N 0 x).val) % 3 = 1 ∧ (branchEmb3 v_min N 0 x).val % 3 ≠ 0 := by
  have hm1 : (2 ^ v_min * (branchEmb3 v_min N 0 x).val) % 3 = 1 := by
    rw [branchEmb3_eq_mBranchEmb]; exact mBranchEmb_mod_m (by decide) (by decide) v_min N x
  refine ⟨hm1, ?_⟩
  intro h0; have : (2 ^ v_min * (branchEmb3 v_min N 0 x).val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
  omega

private lemma branchEmb3_mod3_one (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ v_min * (branchEmb3 v_min N 1 x).val) % 3 = 2 ∧ (branchEmb3 v_min N 1 x).val % 3 ≠ 0 := by
  set y := branchEmb3 v_min N 1 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb3 v_min N 1 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (mBranchEmb_val_lt (by decide) N x)]
  have hm1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
    rw [← val_mod_m_eq_mul_mod_m (by decide) N (v_min + 1) y, hval]; omega
  have hm2 : (2 ^ v_min * y.val) % 3 = 2 := by
    have : (2 ^ (v_min + 1) * y.val) % 3 = (2 * ((2 ^ v_min * y.val) % 3)) % 3 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod]
    omega
  refine ⟨hm2, ?_⟩
  intro h0; have : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
  omega

private lemma liftER_branchEmb3_zero (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER v_min N f (branchEmb3 v_min N 0 x) = (3 / 2 : ℝ) * f x := by
  set y := branchEmb3 v_min N 0 x
  rcases branchEmb3_mod3_zero v_min N x with ⟨hm1, hne0⟩
  change (2 ^ v_min * y.val) % 3 = 1 at hm1
  change y.val % 3 ≠ 0 at hne0
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb3 v_min N 0 x
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val = 3 * x.val := by
    rw [hmul, show ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) by
      push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := mBranchEmb_val_lt (by decide) N x; omega)]
  unfold liftER; simp only [hne0, hm1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma liftER_branchEmb3_one (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER v_min N f (branchEmb3 v_min N 1 x) = (3 / 4 : ℝ) * f x := by
  set y := branchEmb3 v_min N 1 x
  rcases branchEmb3_mod3_one v_min N x with ⟨hm2, hne0⟩
  change (2 ^ v_min * y.val) % 3 = 2 at hm2
  change y.val % 3 ≠ 0 at hne0
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb3 v_min N 1 x
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val = 3 * x.val := by
    rw [hmul, show ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) by
      push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := mBranchEmb_val_lt (by decide) N x; omega)]
  unfold liftER
  have hne1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by omega
  simp only [hne0, hne1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma two_mul_branchEmb3_zero (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) * branchEmb3 v_min N 0 x = branchEmb3 v_min N 1 (t4Map N x) := by
  unfold branchEmb3; simp only [Fin.val_zero, add_zero, Fin.val_one]
  have hval : ((3 * (t4Map N x).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
      4 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    have ht4 : t4Map N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
      unfold t4Map
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      push_cast; rfl
    have hmul3 : 3 * (t4Map N x).val = (3 * (4 * x.val + 1)) % 3 ^ (N + 1) := by
      rw [ht4, ZMod.val_natCast, pow_succ', Nat.mul_mod_mul_left]
    have hcast3 : ((3 * (t4Map N x).val : ℕ) : ZMod (3 ^ (N + 1))) =
        ((3 * (4 * x.val + 1) : ℕ) : ZMod (3 ^ (N + 1))) := by rw [hmul3, ZMod.natCast_mod]
    calc
      ((3 * (t4Map N x).val + 1 : ℕ) : ZMod (3 ^ (N + 1)))
          = ((3 * (t4Map N x).val : ℕ) : ZMod (3 ^ (N + 1))) + 1 := by push_cast; rfl
      _ = ((3 * (4 * x.val + 1) : ℕ) : ZMod (3 ^ (N + 1))) + 1 := by rw [hcast3]
      _ = 4 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
  rw [hval, pow_succ (inv2M 3 (N + 1) (by decide)) v_min]
  have hinv := inv2M_mul_two (by decide : 3 % 2 = 1) (N + 1)
  calc
    (2 : ZMod (3 ^ (N + 1))) * (inv2M 3 (N + 1) (by decide) ^ v_min * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))
        = inv2M 3 (N + 1) (by decide) ^ v_min * (1 * (2 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))) := by ring
    _ = inv2M 3 (N + 1) (by decide) ^ v_min * ((inv2M 3 (N + 1) (by decide) * 2) * (2 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))) := by
          rw [hinv]
    _ = inv2M 3 (N + 1) (by decide) ^ v_min * inv2M 3 (N + 1) (by decide) * (4 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) := by ring

private lemma two_mul_branchEmb3_one (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) * branchEmb3 v_min N 1 x = branchEmb3 v_min N 0 x := by
  unfold branchEmb3; simp only [Fin.val_zero, add_zero, Fin.val_one]
  rw [pow_succ (inv2M 3 (N + 1) (by decide)) v_min]
  have hinv := two_mul_inv2M (by decide : 3 % 2 = 1) (N + 1)
  calc
    (2 : ZMod (3 ^ (N + 1))) * (inv2M 3 (N + 1) (by decide) ^ v_min * inv2M 3 (N + 1) (by decide) * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))
        = inv2M 3 (N + 1) (by decide) ^ v_min * (2 * inv2M 3 (N + 1) (by decide)) * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by ring
    _ = inv2M 3 (N + 1) (by decide) ^ v_min * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by rw [hinv, mul_one]

private lemma syrStepLR_eq_mSyrStep (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    syrStepLR v_min N f = mSyrStep 3 v_min N f := by
  apply mSyrStep_unique (by decide) (by decide) v_min N f (syrStepLR v_min N f)
  intro y
  by_cases hy0 : y.val % 3 = 0
  · have h2y0 : (2 * y).val % 3 = 0 := by
      have h := val_mod_m_eq_mul_mod_m (by decide : 3 ≤ 3) N 1 y
      simp only [pow_one] at h; rw [h, Nat.mul_mod, hy0]
    have hnot1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by rw [Nat.mul_mod, hy0]; simp
    unfold syrStepLR liftER mSource
    simp only [hy0, h2y0, hnot1, ↓reduceIte]; ring
  · by_cases hm1 : (2 ^ v_min * y.val) % 3 = 1
    · set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
      have hAmod : A.val % 3 = 1 := by
        dsimp only [A]; rw [val_mod_m_eq_mul_mod_m (by decide) N v_min y, hm1]
      have hq_lt : (A.val - 1) / 3 < 3 ^ N := by
        have hlt := A.val_lt; have hp : 3 ^ (N + 1) = 3 ^ N * 3 := pow_succ 3 N
        exact Nat.div_lt_of_lt_mul (by omega)
      let x : ZMod (3 ^ N) := (((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N))
      have hy_eq : branchEmb3 v_min N 0 x = y := by
        apply ((isUnit_two_zmodM (by decide : 3 % 2 = 1) (N + 1)).pow v_min).mul_left_cancel
        rw [show branchEmb3 v_min N 0 x = mBranchEmb 3 v_min N (by decide) x from branchEmb3_eq_mBranchEmb v_min N x,
          two_pow_mul_mBranchEmb]
        have hxval : x.val = (A.val - 1) / 3 := by dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
        have hdiv : 3 * ((A.val - 1) / 3) + 1 = A.val := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega : (A.val - 1) % 3 = 0)); omega
        rw [hxval, hdiv, ZMod.natCast_zmod_val]
      rw [← hy_eq]; unfold syrStepLR
      rw [two_mul_branchEmb3_zero, liftER_branchEmb3_zero, liftER_branchEmb3_one,
        branchEmb3_eq_mBranchEmb, mSource_mBranchEmb (by decide) (by decide)]
      have hres := resolventFR_eq N f x; linarith
    · have hm1' : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
        have h2pow : ∀ n : ℕ, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := fun n => by
          induction n with
          | zero => left; rfl
          | succ n ihn => rw [pow_succ', Nat.mul_mod]; rcases ihn with h1 | h1 <;> simp [h1]
        have hprod : (2 ^ v_min * y.val) % 3 = 2 := by
          rw [Nat.mul_mod] at hm1 ⊢; rcases h2pow v_min with h1 | h2
          · rw [h1] at hm1 ⊢; omega
          · rw [h2] at hm1 ⊢; omega
        rw [pow_succ', mul_assoc, Nat.mul_mod, hprod]
      set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y
      have hAmod : A.val % 3 = 1 := by
        dsimp only [A]; rw [val_mod_m_eq_mul_mod_m (by decide) N (v_min + 1) y, hm1']
      have hq_lt : (A.val - 1) / 3 < 3 ^ N := by
        have hlt := A.val_lt; have hp : 3 ^ (N + 1) = 3 ^ N * 3 := pow_succ 3 N
        exact Nat.div_lt_of_lt_mul (by omega)
      let x : ZMod (3 ^ N) := (((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N))
      have hy_eq : branchEmb3 v_min N 1 x = y := by
        apply ((isUnit_two_zmodM (by decide : 3 % 2 = 1) (N + 1)).pow (v_min + 1)).mul_left_cancel
        have h2 := two_pow_mul_branchEmb3 v_min N 1 x; simp only [Fin.val_one] at h2; rw [h2]
        have hxval : x.val = (A.val - 1) / 3 := by dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
        have hdiv : 3 * ((A.val - 1) / 3) + 1 = A.val := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega : (A.val - 1) % 3 = 0)); omega
        rw [hxval, hdiv, ZMod.natCast_zmod_val]
      unfold mSource; simp only [hm1, ↓reduceIte]
      rw [← hy_eq]; unfold syrStepLR
      rw [two_mul_branchEmb3_one, liftER_branchEmb3_one, liftER_branchEmb3_zero]; ring

private lemma syrDensR_eq_mSyrDens (v_min N : ℕ) : syrDensR v_min N = mSyrDens 3 v_min N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [syrDensR, mSyrDens, syrStepLR_eq_mSyrStep, ih]

private lemma syrDensR_nonneg (v_min N : ℕ) (u : ZMod (3 ^ N)) : 0 ≤ syrDensR v_min N u := by
  rw [syrDensR_eq_mSyrDens]; exact mSyrDens_nonneg (by decide) v_min N u

private lemma syrDensR_zero_on_mul3 (v_min N : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ N)) (hu : u.val % 3 = 0) :
    syrDensR v_min N u = 0 := by
  rcases N with _ | N
  · omega
  · simp only [syrDensR, syrStepLR, liftER, hu, ↓reduceIte]

private lemma syrDensR_pos_on_units (v_min N : ℕ) (u : ZMod (3 ^ N)) (hu : 1 ≤ N → u.val % 3 ≠ 0) :
    0 < syrDensR v_min N u := by
  induction N with
  | zero => simp [syrDensR]
  | succ N ih =>
    have hpos_ex : ∃ z : ZMod (3 ^ N), 0 < syrDensR v_min N z := by
      rcases N with _ | N
      · exact ⟨0, by simp [syrDensR]⟩
      · refine ⟨1, ih 1 ?_⟩
        intro _
        have h1ne : 3 ^ (N + 1) ≠ 1 := by
          have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        rw [ZMod.val_one'' h1ne]; decide
    have hres_pos : ∀ x : ZMod (3 ^ N), 0 < resolventFR N (syrDensR v_min N) x :=
      resolventFR_pos N (syrDensR v_min N) (syrDensR_nonneg v_min N) hpos_ex
    simp only [syrDensR, syrStepLR, liftER]
    have hu0 : u.val % 3 ≠ 0 := hu (by omega)
    simp only [hu0, ↓reduceIte]
    split_ifs
    · exact mul_pos (by norm_num) (hres_pos _)
    · exact mul_pos (by norm_num) (hres_pos _)

private lemma zmod_three_pow_zero_eq_zero (x : ZMod (3 ^ 0)) : x = 0 :=
  ZMod.val_injective 1 (by have := x.val_lt; rw [ZMod.val_zero]; omega)

-- Exact closed-form level-1 density for EVERY v_min : ℕ!
private lemma syrDensR_one_eval (v_min : ℕ) :
    syrDensR v_min 1 0 = 0 ∧
    (v_min % 2 = 0 → syrDensR v_min 1 1 = 2 ∧ syrDensR v_min 1 2 = 1) ∧
    (v_min % 2 = 1 → syrDensR v_min 1 1 = 1 ∧ syrDensR v_min 1 2 = 2) := by
  have hres0 : ∀ a : ZMod (3 ^ 0), resolventFR 0 (fun _ => (1 : ℝ)) a = (4 / 3 : ℝ) := fun a => by
    rw [zmod_three_pow_zero_eq_zero a]; unfold resolventFR; simp; norm_num
  have h0 : syrDensR v_min 1 0 = 0 := syrDensR_zero_on_mul3 v_min 1 le_rfl 0 (by decide)
  have h2pow : ∀ n : ℕ, (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
    intro n; induction n with
    | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ n ihn =>
      constructor
      · intro he; rw [pow_succ', Nat.mul_mod, ihn.2 (by omega)]
      · intro ho; rw [pow_succ', Nat.mul_mod, ihn.1 (by omega)]
  refine ⟨h0, ?_, ?_⟩
  · intro he
    have h21 : 2 ^ v_min % 3 = 1 := (h2pow v_min).1 he
    constructor
    · change liftER v_min 0 (resolventFR 0 (fun _ => 1)) 1 = 2
      unfold liftER
      have h1 : (1 : ZMod (3 ^ 1)).val = 1 := by decide
      rw [h1]; simp only [mul_one, h21, show ¬ ((1 : ℕ) % 3 = 0) by decide, ↓reduceIte]
      rw [hres0]; norm_num
    · change liftER v_min 0 (resolventFR 0 (fun _ => 1)) 2 = 1
      unfold liftER
      have h2 : (2 : ZMod (3 ^ 1)).val = 2 := by decide
      rw [h2]
      have hm2 : (2 ^ v_min * 2) % 3 = 2 := by rw [Nat.mul_mod, h21]
      simp only [show ¬ ((2 : ℕ) % 3 = 0) by decide, show ¬ ((2 ^ v_min * 2) % 3 = 1) by omega, ↓reduceIte]
      rw [hres0]; norm_num
  · intro ho
    have h22 : 2 ^ v_min % 3 = 2 := (h2pow v_min).2 ho
    constructor
    · change liftER v_min 0 (resolventFR 0 (fun _ => 1)) 1 = 1
      unfold liftER
      have h1 : (1 : ZMod (3 ^ 1)).val = 1 := by decide
      rw [h1]
      simp only [mul_one, show ¬ ((1 : ℕ) % 3 = 0) by decide, show ¬ (2 ^ v_min % 3 = 1) by omega, ↓reduceIte]
      rw [hres0]; norm_num
    · change liftER v_min 0 (resolventFR 0 (fun _ => 1)) 2 = 2
      unfold liftER
      have h2 : (2 : ZMod (3 ^ 1)).val = 2 := by decide
      rw [h2]
      have hm1 : (2 ^ v_min * 2) % 3 = 1 := by rw [Nat.mul_mod, h22]
      simp only [show ¬ ((2 : ℕ) % 3 = 0) by decide, hm1, ↓reduceIte]
      rw [hres0]; norm_num

-- Projection commutation & martingale consistency for ALL v_min : ℕ!
private lemma fiberSumR_shift_mul (N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) (z : ZMod (3 ^ (N + 1)))
    (a : ℕ) (ha : a % 3 ≠ 0) :
    g z + g (z + ((a * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
      g (z + ((2 * a * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
    g (((projMod N z).val : ℕ) : ZMod (3 ^ (N + 1))) +
      g ((((projMod N z).val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
      g ((((projMod N z).val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
  set r : ℕ := z.val % 3 ^ N
  set q : ℕ := z.val / 3 ^ N
  have hproj_val : (projMod N z).val = r := by
    have hz : projMod N z = (z.val : ZMod (3 ^ N)) := by
      unfold projMod; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
    rw [hz, ZMod.val_natCast]
  have hq_lt : q < 3 := by
    have hlt : z.val < 3 ^ N * 3 := by
      have := z.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N; omega
    exact Nat.div_lt_of_lt_mul hlt
  have hz_eq : z = ((r : ℕ) : ZMod (3 ^ (N + 1))) + ((q * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
    have hdiv : z.val = r + q * 3 ^ N := by have := (Nat.div_add_mod z.val (3 ^ N)).symm; dsimp only [r, q]; linarith
    rw [show z = ((z.val : ℕ) : ZMod (3 ^ (N + 1))) from (ZMod.natCast_zmod_val z).symm, hdiv]
    push_cast; ring
  have hmod3_shift : ∀ m : ℕ, ((m * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
      (((m % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
    intro m
    have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have h3N : ((3 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) = 0 := by rw [← pow_succ', ZMod.natCast_self]
    conv_lhs => rw [hdiv]
    calc
      (((3 * (m / 3) + m % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))
          = (((m / 3 : ℕ) : ZMod (3 ^ (N + 1))) * ((3 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
            (((m % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
      _ = (((m % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by rw [h3N, mul_zero, zero_add]
  have hterm : ∀ m : ℕ,
      ((r : ℕ) : ZMod (3 ^ (N + 1))) + ((q * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) +
        ((m * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
      ((r : ℕ) : ZMod (3 ^ (N + 1))) + ((((q + m) % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
    intro m
    have hadd : ((q * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) + ((m * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
        (((q + m) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
    rw [add_assoc, hadd, hmod3_shift]
  rw [hproj_val]; conv_lhs => rw [hz_eq]
  rw [hterm a, hterm (2 * a)]
  have hq0 : ((r : ℕ) : ZMod (3 ^ (N + 1))) + ((q * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
      ((r : ℕ) : ZMod (3 ^ (N + 1))) + ((((q % 3) * 3 ^ N : ℕ)) : ZMod (3 ^ (N + 1))) := by
    rw [Nat.mod_eq_of_lt hq_lt]
  rw [hq0]
  have hcast1 : (((r + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
      ((r : ℕ) : ZMod (3 ^ (N + 1))) + ((1 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
  have hcast2 : (((r + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
      ((r : ℕ) : ZMod (3 ^ (N + 1))) + ((2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
  have hcast0 : ((r : ℕ) : ZMod (3 ^ (N + 1))) =
      ((r : ℕ) : ZMod (3 ^ (N + 1))) + ((0 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by simp
  rw [hcast1, hcast2]; conv_rhs => rw [hcast0]
  have hqa : (q + a) % 3 = (q + a % 3) % 3 := by omega
  have hq2a : (q + 2 * a) % 3 = (q + 2 * (a % 3)) % 3 := by omega
  rw [hqa, hq2a]
  have hq_c : q = 0 ∨ q = 1 ∨ q = 2 := by
    have : ∀ n : ℕ, n < 3 → n = 0 ∨ n = 1 ∨ n = 2 := fun n hn => by omega
    exact this q hq_lt
  have ha_c : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hq_c with hq | hq | hq <;> rcases ha_c with ha' | ha' <;>
    simp only [hq, ha'] <;> norm_num <;> ring

private lemma fiberAvgR_syrStepLR_comm (v_min N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) :
    fiberAvgR (N + 1) (syrStepLR v_min (N + 1) f) = syrStepLR v_min N (fiberAvgR N f) := by
  -- Use uniqueness of (I - (1/2) R_2) on ZMod (3 ^ (N + 1))!
  conv_rhs => rw [syrStepLR_eq_mSyrStep]
  apply mSyrStep_unique (by decide) (by decide) v_min N (fiberAvgR N f)
  intro y
  have hstep : ∀ j : ℕ,
      syrStepLR v_min (N + 1) f (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) -
        (1 / 2 : ℝ) * syrStepLR v_min (N + 1) f (2 * (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))) =
      mSource 3 v_min (N + 1) f (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) := fun j => by
    rw [syrStepLR_eq_mSyrStep]; exact mSyrStep_eq (by decide) (by decide) v_min (N + 1) f _
  have h2_shift : ∀ j : ℕ,
      (2 : ZMod (3 ^ (N + 2))) * (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) =
      (2 : ZMod (3 ^ (N + 2))) * ((y.val : ℕ) : ZMod (3 ^ (N + 2))) +
        ((j * 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) := by
    intro j; push_cast; ring
  have hproj2 : projMod (N + 1) ((2 : ZMod (3 ^ (N + 2))) * ((y.val : ℕ) : ZMod (3 ^ (N + 2)))) = 2 * y := by
    unfold projMod; rw [map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val]
  have hsum2 :
      syrStepLR v_min (N + 1) f (2 * ((y.val : ℕ) : ZMod (3 ^ (N + 2)))) +
        syrStepLR v_min (N + 1) f (2 * (((y.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))) +
        syrStepLR v_min (N + 1) f (2 * (((y.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))) =
      syrStepLR v_min (N + 1) f (((2 * y).val : ℕ) : ZMod (3 ^ (N + 2))) +
        syrStepLR v_min (N + 1) f ((((2 * y).val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) +
        syrStepLR v_min (N + 1) f ((((2 * y).val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) := by
    have h1 := h2_shift 1; simp only [one_mul] at h1
    have h2 := h2_shift 2
    rw [h1, h2]
    have hsh := fiberSumR_shift_mul (N + 1) (syrStepLR v_min (N + 1) f)
      ((2 : ZMod (3 ^ (N + 2))) * ((y.val : ℕ) : ZMod (3 ^ (N + 2)))) 2 (by decide)
    rw [hproj2] at hsh; exact hsh
  have hsrc :
      (1 / 3 : ℝ) *
        (mSource 3 v_min (N + 1) f ((y.val : ℕ) : ZMod (3 ^ (N + 2))) +
          mSource 3 v_min (N + 1) f (((y.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) +
          mSource 3 v_min (N + 1) f (((y.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))) =
      mSource 3 v_min N (fiberAvgR N f) y := by
    have hy_mod : ∀ j : ℕ, (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))).val % 3 = y.val % 3 := by
      intro j
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)),
        Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))]
      omega
    have hm_eq : ∀ j : ℕ, (2 ^ v_min * (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))).val) % 3 =
        (2 ^ v_min * y.val) % 3 := fun j => by rw [Nat.mul_mod, hy_mod j, ← Nat.mul_mod]
    by_cases hm1 : (2 ^ v_min * y.val) % 3 = 1
    · unfold mSource
      have hm0' : (2 ^ v_min * (((y.val : ℕ) : ZMod (3 ^ (N + 2)))).val) % 3 = 1 := by
        simpa only [zero_mul, add_zero] using (hm_eq 0).trans hm1
      have hm1' : (2 ^ v_min * ((((y.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val) % 3 = 1 := by
        simpa only [one_mul] using (hm_eq 1).trans hm1
      have hm2' : (2 ^ v_min * ((((y.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val) % 3 = 1 :=
        (hm_eq 2).trans hm1
      simp only [hm0', hm1', hm2', hm1, ↓reduceIte]
      set W : ℕ → ZMod (3 ^ (N + 2)) := fun j =>
        (2 : ZMod (3 ^ (N + 2))) ^ v_min * (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) - 1
      have hW_div3 : ∀ j : ℕ, (W j).val % 3 = 0 := by
        intro j; dsimp only [W]
        have hval1 : ((2 : ZMod (3 ^ (N + 2))) ^ v_min *
            (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val % 3 = 1 := by
          rw [val_mod_m_eq_mul_mod_m (by decide) (N + 1) v_min, hm_eq j, hm1]
        set A : ZMod (3 ^ (N + 2)) :=
          (2 : ZMod (3 ^ (N + 2))) ^ v_min * (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))
        have hsub : (A - 1).val = A.val - 1 := by
          have hA : A - 1 = ((A.val - 1 : ℕ) : ZMod (3 ^ (N + 2))) := by
            rw [Nat.cast_sub (by omega : 1 ≤ A.val), ZMod.natCast_zmod_val, Nat.cast_one]
          rw [hA, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := A.val_lt; omega)]
        rw [hsub]; omega
      have hW_eq : ∀ j : ℕ, (((W j).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
          (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) + ((j * 2 ^ v_min * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
        intro j
        have hmul3 : ((3 * ((W j).val / 3) : ℕ) : ZMod (3 ^ (N + 2))) =
            ((3 * ((W 0).val / 3) + 3 * (j * 2 ^ v_min * 3 ^ N) : ℕ) : ZMod (3 ^ (N + 2))) := by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hW_div3 j)),
            Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hW_div3 0)),
            Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          dsimp only [W]
          have hpow : 3 * (j * 2 ^ v_min * 3 ^ N) = 2 ^ v_min * (j * 3 ^ (N + 1)) := by rw [pow_succ']; ring
          rw [hpow]; push_cast; ring
        have hZ : (((((3 * ((W j).val / 3) : ℕ) : ℤ) - ((3 * ((W 0).val / 3) + 3 * (j * 2 ^ v_min * 3 ^ N) : ℕ) : ℤ) : ℤ)) : ZMod (3 ^ (N + 2))) = 0 := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact sub_eq_zero.mpr hmul3
        have hdvdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
        have hfac : ((3 * ((W j).val / 3) : ℕ) : ℤ) - ((3 * ((W 0).val / 3) + 3 * (j * 2 ^ v_min * 3 ^ N) : ℕ) : ℤ) =
            3 * (((((W j).val / 3 : ℕ) : ℤ) - ((((W 0).val / 3 + j * 2 ^ v_min * 3 ^ N : ℕ) : ℤ)))) := by push_cast; ring
        have hpowZ : ((3 ^ (N + 2) : ℕ) : ℤ) = 3 * ((3 ^ (N + 1) : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
        rw [hpowZ, hfac] at hdvdZ
        have hdvdN1 := (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp hdvdZ
        have hZ1 : ((((((W j).val / 3 : ℕ) : ℤ) - ((((W 0).val / 3 + j * 2 ^ v_min * 3 ^ N : ℕ) : ℤ)) : ℤ)) : ZMod (3 ^ (N + 1))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdN1
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add] at hZ1
        exact sub_eq_zero.mp hZ1
      have hproj_W0 : projMod N ((((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))) =
          ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
        set Wlo : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1
        have hWlo_div3 : Wlo.val % 3 = 0 := by
          dsimp only [Wlo]
          have hval1 : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val % 3 = 1 := by
            rw [val_mod_m_eq_mul_mod_m (by decide) N v_min y, hm1]
          set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
          have hsub : (A - 1).val = A.val - 1 := by
            have hA : A - 1 = ((A.val - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
              rw [Nat.cast_sub (by omega : 1 ≤ A.val), ZMod.natCast_zmod_val, Nat.cast_one]
            rw [hA, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := A.val_lt; omega)]
          rw [hsub]; omega
        have hproj_eq : projMod (N + 1) (W 0) = Wlo := by
          dsimp only [W, Wlo]; unfold projMod
          simp only [zero_mul, add_zero, map_sub, map_mul, map_pow, map_ofNat, map_one, map_natCast,
            ZMod.natCast_zmod_val]
        have hmul3 : ((3 * ((W 0).val / 3) : ℕ) : ZMod (3 ^ (N + 1))) =
            ((3 * (Wlo.val / 3) : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hW_div3 0)),
            Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hWlo_div3), ZMod.natCast_zmod_val]
          have : (((W 0).val : ℕ) : ZMod (3 ^ (N + 1))) = projMod (N + 1) (W 0) := by
            unfold projMod; conv_rhs => rw [← ZMod.natCast_zmod_val (W 0)]; rw [map_natCast]
          rw [this, hproj_eq]
        have hZ : (((((3 * ((W 0).val / 3) : ℕ) : ℤ) - ((3 * (Wlo.val / 3) : ℕ) : ℤ) : ℤ)) : ZMod (3 ^ (N + 1))) = 0 := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact sub_eq_zero.mpr hmul3
        have hdvdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
        have hfac : ((3 * ((W 0).val / 3) : ℕ) : ℤ) - ((3 * (Wlo.val / 3) : ℕ) : ℤ) =
            3 * ((((W 0).val / 3 : ℕ) : ℤ) - ((Wlo.val / 3 : ℕ) : ℤ)) := by push_cast; ring
        have hpowZ : ((3 ^ (N + 1) : ℕ) : ℤ) = 3 * ((3 ^ N : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
        rw [hpowZ, hfac] at hdvdZ
        have hdvdN := (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp hdvdZ
        have hZ0 : ((((((W 0).val / 3 : ℕ) : ℤ) - ((Wlo.val / 3 : ℕ) : ℤ) : ℤ)) : ZMod (3 ^ N)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdN
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hZ0
        unfold projMod; rw [map_natCast]; exact sub_eq_zero.mp hZ0
      have hW0_eq : ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * ((y.val : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
          (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) := by dsimp only [W]; simp only [zero_mul, add_zero]
      have hW1_0 : ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * (((y.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
          (((W 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) := by dsimp only [W]; simp only [one_mul]
      have hW2_0 : ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * (((y.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
          (((W 2).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) := rfl
      have ha_ne0 : 2 ^ v_min % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod] at hm1; omega
      have hsh := fiberSumR_shift_mul N f (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) (2 ^ v_min) ha_ne0
      rw [hproj_W0] at hsh
      have hW1 := hW_eq 1; simp only [one_mul] at hW1
      have hW2 := hW_eq 2
      unfold fiberAvgR
      rw [hW0_eq, hW1_0, hW2_0, hW1, hW2]
      have h3r : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3r]
      calc (1 / 3 : ℝ) *
            ((3 / 2 : ℝ) * f (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) +
             (3 / 2 : ℝ) * f ((((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) + ((2 ^ v_min * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
             (3 / 2 : ℝ) * f ((((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) + ((2 * 2 ^ v_min * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))))
          = (1 / 2 : ℝ) *
            (f (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) +
             f ((((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) + ((2 ^ v_min * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
             f ((((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) + ((2 * 2 ^ v_min * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by ring
        _ = (1 / 2 : ℝ) *
            (f (((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val : ZMod (3 ^ (N + 1))) +
             f ((((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) +
             f ((((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
              rw [hsh]
        _ = (3 / 2 : ℝ) * ((1 / 3 : ℝ) *
            (f (((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val : ZMod (3 ^ (N + 1))) +
             f ((((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) +
             f ((((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by ring
    · unfold mSource
      have hm0' : (2 ^ v_min * (((y.val : ℕ) : ZMod (3 ^ (N + 2)))).val) % 3 ≠ 1 := by
        have h0 := hm_eq 0; simp only [zero_mul, add_zero] at h0
        intro h; exact hm1 (h0.symm.trans h)
      have hm1' : (2 ^ v_min * ((((y.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val) % 3 ≠ 1 := by
        have h1 := hm_eq 1; simp only [one_mul] at h1
        intro h; exact hm1 (h1.symm.trans h)
      have hm2' : (2 ^ v_min * ((((y.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val) % 3 ≠ 1 := by
        intro h; exact hm1 ((hm_eq 2).symm.trans h)
      simp only [hm0', hm1', hm2', hm1, ↓reduceIte]; ring
  rw [← hsrc]
  unfold fiberAvgR
  have h0 := hstep 0; simp only [zero_mul, add_zero] at h0
  have h1 := hstep 1; simp only [one_mul] at h1
  have h2 := hstep 2
  linarith [h0, h1, h2, hsum2]

private lemma fiberAvgR_syrDensR (v_min N : ℕ) :
    fiberAvgR N (syrDensR v_min (N + 1)) = syrDensR v_min N := by
  induction N with
  | zero =>
    funext x; rw [zmod_three_pow_zero_eq_zero x]
    unfold fiberAvgR
    simp only [ZMod.val_zero, pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rcases syrDensR_one_eval v_min with ⟨h0, he, ho⟩
    change (1 / 3 : ℝ) * (syrDensR v_min 1 0 + syrDensR v_min 1 1 + syrDensR v_min 1 2) = 1
    by_cases hp : v_min % 2 = 0
    · rcases he hp with ⟨h1, h2⟩; rw [h0, h1, h2]; norm_num
    · rcases ho (by omega) with ⟨h1, h2⟩; rw [h0, h1, h2]; norm_num
  | succ N ih =>
    change fiberAvgR (N + 1) (syrStepLR v_min (N + 1) (syrDensR v_min (N + 1))) = syrStepLR v_min N (syrDensR v_min N)
    rw [fiberAvgR_syrStepLR_comm v_min N (syrDensR v_min (N + 1)), ih]

private lemma iterFiberAvg_syrDensR (v_min L k : ℕ) :
    iterFiberAvg L k (syrDensR v_min (L + k)) = syrDensR v_min L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterFiberAvg L k (fiberAvgR (L + k) (syrDensR v_min (L + k + 1))) = syrDensR v_min L
    rw [fiberAvgR_syrDensR v_min (L + k), ih]

private lemma sum_fiber_decomp (N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), g y =
      ∑ x : ZMod (3 ^ N),
        (g ((x.val : ℕ) : ZMod (3 ^ (N + 1))) +
          g (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
          g (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by
  let emb : Fin 3 × ZMod (3 ^ N) → ZMod (3 ^ (N + 1)) :=
    fun p => (((p.2.val + p.1.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))
  have hemb_bij : Function.Bijective emb := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hlt_a : a.2.val + a.1.val * 3 ^ N < 3 ^ (N + 1) := by
        have := a.2.val_lt; have := a.1.isLt; rw [pow_succ']; nlinarith
      have hlt_b : b.2.val + b.1.val * 3 ^ N < 3 ^ (N + 1) := by
        have := b.2.val_lt; have := b.1.isLt; rw [pow_succ']; nlinarith
      have hv := congrArg ZMod.val hab
      dsimp only [emb] at hv
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hv
      have h1 : a.1 = b.1 := by apply Fin.ext; have := a.2.val_lt; have := b.2.val_lt; nlinarith
      have h2 : a.2 = b.2 := by
        apply ZMod.val_injective (3 ^ N); have h1v : a.1.val = b.1.val := congrArg Fin.val h1; rw [h1v] at hv; omega
      exact Prod.ext h1 h2
    · intro y
      have hq : y.val / 3 ^ N < 3 := by
        have hlt : y.val < 3 ^ N * 3 := by
          have := y.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N; omega
        exact Nat.div_lt_of_lt_mul hlt
      refine ⟨(⟨y.val / 3 ^ N, hq⟩, ((y.val % 3 ^ N : ℕ) : ZMod (3 ^ N))), ?_⟩
      dsimp only [emb]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (three_pow_pos N)),
        show y.val % 3 ^ N + y.val / 3 ^ N * 3 ^ N = y.val by
          have := Nat.div_add_mod y.val (3 ^ N); linarith, ZMod.natCast_zmod_val]
  rw [← Fintype.sum_bijective emb hemb_bij (fun p => g (emb p)) g (fun _ => rfl),
    Fintype.sum_prod_type, Fin.sum_univ_three]
  dsimp only [emb]
  simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul, Fin.val_two,
    ← Finset.sum_add_distrib]

private lemma projMod_lift (N : ℕ) (x : ZMod (3 ^ N)) (j : ℕ) :
    projMod N (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := by
  unfold projMod
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]

private lemma shellL2R_eq_diff_sq (v_min N : ℕ) :
    shellL2R v_min N =
      (3 ^ (N + 1) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ (N + 1)), syrDensR v_min (N + 1) u ^ 2 -
      (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), syrDensR v_min N x ^ 2 := by
  unfold shellL2R
  rw [sum_fiber_decomp N (fun u => (syrDensR v_min (N + 1) u - syrDensR v_min N (projMod N u)) ^ 2),
    sum_fiber_decomp N (fun u => syrDensR v_min (N + 1) u ^ 2)]
  have hfib : ∀ x : ZMod (3 ^ N),
      (syrDensR v_min (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1))) - syrDensR v_min N (projMod N ((x.val : ℕ) : ZMod (3 ^ (N + 1))))) ^ 2 +
      (syrDensR v_min (N + 1) (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) - syrDensR v_min N (projMod N (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))))) ^ 2 +
      (syrDensR v_min (N + 1) (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) - syrDensR v_min N (projMod N (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))))) ^ 2 =
      (syrDensR v_min (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1))) ^ 2 +
        syrDensR v_min (N + 1) (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) ^ 2 +
        syrDensR v_min (N + 1) (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) ^ 2) -
      3 * syrDensR v_min N x ^ 2 := by
    intro x
    have hp0 : projMod N ((x.val : ℕ) : ZMod (3 ^ (N + 1))) = x := by
      simpa only [zero_mul, add_zero] using projMod_lift N x 0
    have hp1 : projMod N (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := by
      simpa only [one_mul] using projMod_lift N x 1
    have hp2 : projMod N (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := projMod_lift N x 2
    rw [hp0, hp1, hp2]
    have havg := congrFun (fiberAvgR_syrDensR v_min N) x
    unfold fiberAvgR at havg
    rw [← havg]; ring
  simp_rw [hfib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
  congr 1
  rw [pow_succ' (3 : ℝ) N]
  have h3ne : (3 ^ N : ℝ) ≠ 0 := by positivity
  field_simp [h3ne]

/-!
## Section 1: `[LP1A]` + `[LP1B]` Universal All-Odd-`m ≥ 3` `2`-Term Telescoped `L^2` Identity,
## Exact Positive `shellL2` Cross-Correlation Identity, & Unconditional Odd-`m ≥ 5` Supercritical Explosion
-/

/-- **Theorem 1.1 (`[LP1A]` + `[LP1B]`): Universal All-Odd-`m ≥ 3` `2`-Term Telescoped `L^2` Identity,
Exact `m = 3` Positive `shellL2` Cross-Correlation Identity (`∀ v_min, N ≥ 1`), & Unconditional Odd-`m ≥ 5`
Supercritical Exponential `L^2` Explosion (`5x + 1` floor `(5/3)^N`)**:
1. **Exact All-Odd-`m ≥ 3` `2`-Term Telescoping Law (`∀ m ≥ 3` odd, `v_min, N, f, y`)**:
   `mSyrStep m v_min N f y - (1/2) mSyrStep m v_min N f (2 y) = mSource m v_min N f y`, and `syrDensR v_min N = mSyrDens 3 v_min N`;
2. **Exact All-Odd-`m ≥ 3` `L^2` Transfer Identity**:
   `E[(mSyrStep m v_min N f)^2] = (m/3) * E[f^2] + (2m/3) * m^{-(N+1)} ∑_x h(2 · mBranchEmb x) * f(x)`;
3. **Exact `m = 3` Positive `shellL2` Cross-Correlation Identity (`∀ v_min, N ≥ 1`)**:
   `shellL2R v_min N = (4/9) * (2 · 3^{N-1})⁻¹ ∑_{3 ∤ x} h_{N+1}(2 · branchEmb3 x) * h_N(x) > 0`;
4. **Unconditional Odd-`m ≥ 5` Supercritical Exponential `L^2` Explosion (`5x + 1` ⇒ `(5/3)^N`!)**:
   `∀ m ≥ 5` odd, `∀ v_min, N`, `((m ^ N : ℕ) : ℝ)⁻¹ ∑ u, (mSyrDens m v_min N u)^2 ≥ (m / 3 : ℝ) ^ N`! -/
theorem exact_all_odd_m_two_term_telescoped_l2_identity_and_supercritical_explosion :
    -- (1) Exact All-Odd-m ≥ 3 2-Term Telescoping Law & Agreement with Tao's 3-Adic Density:
    ((∀ {m : ℕ}, 3 ≤ m → m % 2 = 1 → ∀ (v_min N : ℕ) (f : ZMod (m ^ N) → ℝ) (y : ZMod (m ^ (N + 1))),
        mSyrStep m v_min N f y - (1 / 2 : ℝ) * mSyrStep m v_min N f (2 * y) = mSource m v_min N f y) ∧
      (∀ (v_min N : ℕ), syrDensR v_min N = mSyrDens 3 v_min N)) ∧
    -- (2) Exact All-Odd-m ≥ 3 L^2 Transfer Identity:
    (∀ {m : ℕ} [NeZero m], 3 ≤ m → ∀ (hodd : m % 2 = 1) (v_min N : ℕ) (f : ZMod (m ^ N) → ℝ),
      let h := mSyrStep m v_min N f
      ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (m ^ (N + 1)), h y ^ 2 =
        ((m : ℝ) / 3) * (((m ^ N : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (m ^ N), f x ^ 2) +
        (2 * (m : ℝ) / 3) * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
          ∑ x : ZMod (m ^ N), h (2 * mBranchEmb m v_min N hodd x) * f x)) ∧
    -- (3) Exact m = 3 Positive shellL2 Cross-Correlation Identity & Strict Positivity (∀ v_min, N ≥ 1):
    (∀ (v_min N : ℕ), 1 ≤ N →
      shellL2R v_min N =
        (4 / 9 : ℝ) * (((2 * 3 ^ (N - 1) : ℕ) : ℝ)⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 ≠ 0),
            syrDensR v_min (N + 1) (2 * branchEmb3 v_min N 0 x) * syrDensR v_min N x) ∧
      0 < shellL2R v_min N) ∧
    -- (4) Unconditional Odd-m ≥ 5 Supercritical Exponential L^2 Explosion (5x + 1 Floor (5/3)^N!):
    (∀ {m : ℕ} [NeZero m], 5 ≤ m → m % 2 = 1 → ∀ (v_min N : ℕ),
      ((m : ℝ) / 3) ^ N ≤ ((m ^ N : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (m ^ N), mSyrDens m v_min N u ^ 2) := by
  have hl2_all : ∀ {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : m % 2 = 1) (v_min N : ℕ) (f : ZMod (m ^ N) → ℝ),
      let h := mSyrStep m v_min N f
      ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (m ^ (N + 1)), h y ^ 2 =
        ((m : ℝ) / 3) * (((m ^ N : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (m ^ N), f x ^ 2) +
        (2 * (m : ℝ) / 3) * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
          ∑ x : ZMod (m ^ N), h (2 * mBranchEmb m v_min N hodd x) * f x) := by
    intro m _ hm hodd v_min N f h
    have hsq : ∀ y : ZMod (m ^ (N + 1)),
        h y ^ 2 = (1 / 4 : ℝ) * h (2 * y) ^ 2 + mSource m v_min N f y ^ 2 +
          h (2 * y) * mSource m v_min N f y := by
      intro y
      have heq : h y = (1 / 2 : ℝ) * h (2 * y) + mSource m v_min N f y := by
        have := mSyrStep_eq hm hodd v_min N f y; linarith
      rw [heq]; ring
    have hsum_sq : ∑ y : ZMod (m ^ (N + 1)), h y ^ 2 =
        (1 / 4 : ℝ) * (∑ y : ZMod (m ^ (N + 1)), h (2 * y) ^ 2) +
        (∑ y : ZMod (m ^ (N + 1)), mSource m v_min N f y ^ 2) +
        (∑ y : ZMod (m ^ (N + 1)), h (2 * y) * mSource m v_min N f y) := by
      rw [Finset.sum_congr rfl fun y _ => hsq y,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hbij2 : Function.Bijective (fun y : ZMod (m ^ (N + 1)) => (2 : ZMod (m ^ (N + 1))) * y) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun z => inv2M m (N + 1) hodd * z, ?_, ?_⟩
      · intro y; dsimp only; rw [← mul_assoc, inv2M_mul_two hodd, one_mul]
      · intro z; dsimp only; rw [← mul_assoc, two_mul_inv2M hodd, one_mul]
    have hsum2 : ∑ y : ZMod (m ^ (N + 1)), h (2 * y) ^ 2 = ∑ y : ZMod (m ^ (N + 1)), h y ^ 2 :=
      Fintype.sum_bijective _ hbij2 _ _ (fun _ => rfl)
    have hsum_src2 : ∑ y : ZMod (m ^ (N + 1)), mSource m v_min N f y ^ 2 =
        (((m : ℝ) / 2) ^ 2) * ∑ x : ZMod (m ^ N), f x ^ 2 := by
      rw [mBranchEmb_bij_active hm hodd v_min N _ (fun y hy => by unfold mSource; simp [hy])]
      simp_rw [mSource_mBranchEmb hm hodd, mul_pow, ← Finset.mul_sum]
    have hsum_cross : ∑ y : ZMod (m ^ (N + 1)), h (2 * y) * mSource m v_min N f y =
        ((m : ℝ) / 2) * ∑ x : ZMod (m ^ N), h (2 * mBranchEmb m v_min N hodd x) * f x := by
      rw [mBranchEmb_bij_active hm hodd v_min N _ (fun y hy => by unfold mSource; simp [hy])]
      have hpt : ∀ x : ZMod (m ^ N),
          h (2 * mBranchEmb m v_min N hodd x) * mSource m v_min N f (mBranchEmb m v_min N hodd x) =
          ((m : ℝ) / 2) * (h (2 * mBranchEmb m v_min N hodd x) * f x) := fun x => by
        rw [mSource_mBranchEmb hm hodd]; ring
      simp_rw [hpt, ← Finset.mul_sum]
    rw [hsum2, hsum_src2, hsum_cross] at hsum_sq
    have h34 : ∑ y : ZMod (m ^ (N + 1)), h y ^ 2 =
        ((m : ℝ) ^ 2 / 3) * (∑ x : ZMod (m ^ N), f x ^ 2) +
        (2 * (m : ℝ) / 3) * (∑ x : ZMod (m ^ N), h (2 * mBranchEmb m v_min N hodd x) * f x) := by
      linarith
    have hpowR : ((m ^ (N + 1) : ℕ) : ℝ) = (m : ℝ) * ((m ^ N : ℕ) : ℝ) := by
      rw [pow_succ', Nat.cast_mul]
    rw [h34, hpowR]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hmp_ne : ((m ^ N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (m_pow_pos hm N)
    field_simp [hm_ne, hmp_ne]
  refine ⟨⟨fun hm hodd => mSyrStep_eq hm hodd, syrDensR_eq_mSyrDens⟩, hl2_all, ?_, ?_⟩
  · -- (3) Exact m = 3 Positive shellL2 Cross-Correlation Identity & Strict Positivity!
    intro v_min N hN
    have h3id := hl2_all (by decide : 3 ≤ 3) (by decide : 3 % 2 = 1) v_min N (syrDensR v_min N)
    dsimp only at h3id
    rw [← syrStepLR_eq_mSyrStep] at h3id
    have hdiff := shellL2R_eq_diff_sq v_min N
    have hsum_filt :
        ∑ x : ZMod (3 ^ N), syrDensR v_min (N + 1) (2 * mBranchEmb 3 v_min N (by decide) x) * syrDensR v_min N x =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 ≠ 0),
          syrDensR v_min (N + 1) (2 * branchEmb3 v_min N 0 x) * syrDensR v_min N x := by
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : ZMod (3 ^ N) => x.val % 3 ≠ 0)
        (fun x => syrDensR v_min (N + 1) (2 * mBranchEmb 3 v_min N (by decide) x) * syrDensR v_min N x)).symm
      have hz : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => ¬ x.val % 3 ≠ 0),
          syrDensR v_min (N + 1) (2 * mBranchEmb 3 v_min N (by decide) x) * syrDensR v_min N x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [syrDensR_zero_on_mul3 v_min N hN x (not_not.mp (Finset.mem_filter.mp hx).2), mul_zero]
      rw [hsp, hz, add_zero]
      apply Finset.sum_congr rfl; intro x _; rw [branchEmb3_eq_mBranchEmb]
    have hEq : shellL2R v_min N =
        (4 / 9 : ℝ) * (((2 * 3 ^ (N - 1) : ℕ) : ℝ)⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 ≠ 0),
            syrDensR v_min (N + 1) (2 * branchEmb3 v_min N 0 x) * syrDensR v_min N x) := by
      rw [hdiff]
      have h3cast1 : ((3 ^ (N + 1) : ℕ) : ℝ) = (3 ^ (N + 1) : ℝ) := by push_cast; rfl
      have h3cast0 : ((3 ^ N : ℕ) : ℝ) = (3 ^ N : ℝ) := by push_cast; rfl
      rw [h3cast1, h3cast0] at h3id
      change ((3 ^ (N + 1) : ℝ)⁻¹ * ∑ u, syrStepLR v_min N (syrDensR v_min N) u ^ 2) - _ = _
      rw [h3id, show ((3 : ℕ) : ℝ) / 3 = 1 by norm_num, one_mul, add_sub_cancel_left]
      have hsum_cast : (∑ x : ZMod (3 ^ N), syrStepLR v_min N (syrDensR v_min N) (2 * mBranchEmb 3 v_min N (by decide) x) * syrDensR v_min N x) =
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 ≠ 0),
            syrDensR v_min (N + 1) (2 * branchEmb3 v_min N 0 x) * syrDensR v_min N x := hsum_filt
      rw [hsum_cast]
      have hpow : 3 ^ (N + 1) = 9 * 3 ^ (N - 1) := by
        have h1 : N + 1 = 2 + (N - 1) := by omega
        rw [h1, pow_add]; norm_num
      have hpowR : (3 ^ (N + 1) : ℝ) = 9 * (3 ^ (N - 1) : ℝ) := by exact_mod_cast hpow
      have h3ne : (3 ^ (N - 1) : ℝ) ≠ 0 := by positivity
      rw [hpowR, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h3ne]; ring
    refine ⟨hEq, ?_⟩
    rw [hEq]
    apply mul_pos (by norm_num)
    apply mul_pos (inv_pos.mpr (by exact_mod_cast (show 0 < 2 * 3 ^ (N - 1) by have := three_pow_pos (N - 1); omega)))
    have h1ne : 3 ^ N ≠ 1 := by have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN; omega
    have h1mem : (1 : ZMod (3 ^ N)) ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_one'' h1ne]; decide⟩
    have hle := Finset.single_le_sum
      (f := fun x => syrDensR v_min (N + 1) (2 * branchEmb3 v_min N 0 x) * syrDensR v_min N x)
      (fun x _ => mul_nonneg (syrDensR_nonneg v_min (N + 1) _) (syrDensR_nonneg v_min N _)) h1mem
    have h2b_ne0 : (2 * branchEmb3 v_min N 0 (1 : ZMod (3 ^ N))).val % 3 ≠ 0 := by
      rw [two_mul_branchEmb3_zero]; exact (branchEmb3_mod3_one v_min N _).2
    have hpos1 : 0 < syrDensR v_min (N + 1) (2 * branchEmb3 v_min N 0 1) * syrDensR v_min N 1 :=
      mul_pos (syrDensR_pos_on_units v_min (N + 1) _ (fun _ => h2b_ne0))
        (syrDensR_pos_on_units v_min N 1 (fun _ => by rw [ZMod.val_one'' h1ne]; decide))
    linarith
  · -- (4) Unconditional Odd-m ≥ 5 Supercritical Exponential L^2 Explosion!
    intro m _ hm5 hodd v_min N
    have hm3 : 3 ≤ m := by omega
    induction N with
    | zero =>
      simp only [pow_zero, Nat.cast_one, inv_one, mSyrDens, one_pow,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, le_rfl]
    | succ N ih =>
      have hid := hl2_all hm3 hodd v_min N (mSyrDens m v_min N)
      dsimp only at hid
      change _ ≤ ((m ^ (N + 1) : ℕ) : ℝ)⁻¹ * ∑ u, mSyrStep m v_min N (mSyrDens m v_min N) u ^ 2
      rw [hid]
      have hcross_nn : 0 ≤ (2 * (m : ℝ) / 3) * (((m ^ (N + 1) : ℕ) : ℝ)⁻¹ *
          ∑ x : ZMod (m ^ N), mSyrStep m v_min N (mSyrDens m v_min N) (2 * mBranchEmb m v_min N hodd x) * mSyrDens m v_min N x) := by
        apply mul_nonneg (by positivity)
        apply mul_nonneg (inv_nonneg.mpr (by positivity))
        apply Finset.sum_nonneg; intro x _
        exact mul_nonneg (mSyrStep_nonneg hm3 v_min N _ (mSyrDens_nonneg hm3 v_min N) _) (mSyrDens_nonneg hm3 v_min N x)
      have hstep : ((m : ℝ) / 3) ^ (N + 1) ≤ ((m : ℝ) / 3) * (((m ^ N : ℕ) : ℝ)⁻¹ * ∑ u, mSyrDens m v_min N u ^ 2) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih (by positivity)
      linarith

/-!
## Section 2: `[LQ1]` Universal All-`v_min`, All-`N ≥ 1` Exact Law of Total Covariance
## (`shellL2R v_min N = 10/21 + (4/9) * covWithin v_min N`) & `1`-Line Wall-1 Reduction
-/

/-- Active branch-`0` `X`-observable `h_{N+1}(2 · branchEmb3 v_min N 0 x)` indexed by `x : ZMod (3 ^ N)`. -/
noncomputable def obsX (v_min N : ℕ) (x : ZMod (3 ^ N)) : ℝ :=
  syrDensR v_min (N + 1) (2 * branchEmb3 v_min N 0 x)

/-- Active branch-`0` `Y`-observable `h_N(x)` indexed by `x : ZMod (3 ^ N)`. -/
noncomputable def obsY (v_min N : ℕ) (x : ZMod (3 ^ N)) : ℝ :=
  syrDensR v_min N x

/-- Stratum `S_c(N) = {x : ZMod (3 ^ N) | x.val % 3 = c}` (`c ∈ {1, 2}`). -/
def stratumSet (N c : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 = c)

/-- Total active unit set `S_act(N) = {x : ZMod (3 ^ N) | x.val % 3 ≠ 0}`. -/
def activeUnitSet (N : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 ≠ 0)

/-- Stratum mean of `obsX` on `{x : x.val % 3 = c}` (`N ≥ 1`). -/
noncomputable def meanXStratum (v_min N c : ℕ) : ℝ :=
  ((3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * ∑ x ∈ stratumSet N c, obsX v_min N x

/-- Stratum mean of `obsY` on `{x : x.val % 3 = c}` (`N ≥ 1`). -/
noncomputable def meanYStratum (v_min N c : ℕ) : ℝ :=
  ((3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * ∑ x ∈ stratumSet N c, obsY v_min N x

/-- Total active mean of `obsX` on `S_act(N)`. -/
noncomputable def meanXAct (v_min N : ℕ) : ℝ :=
  ((2 * 3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet N, obsX v_min N x

/-- Total active mean of `obsY` on `S_act(N)`. -/
noncomputable def meanYAct (v_min N : ℕ) : ℝ :=
  ((2 * 3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet N, obsY v_min N x

/-- Within-stratum covariance `Cov_c(X, Y)` on `{x : x.val % 3 = c}`. -/
noncomputable def covStratum (v_min N c : ℕ) : ℝ :=
  ((3 ^ (N - 1) : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ stratumSet N c, (obsX v_min N x - meanXStratum v_min N c) * (obsY v_min N x - meanYStratum v_min N c)

/-- Average within-stratum covariance `Cov_within = (1/2) (Cov_1 + Cov_2)` (`[LQ1]`). -/
noncomputable def covWithin (v_min N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (covStratum v_min N 1 + covStratum v_min N 2)

/-- Between-stratum covariance `Cov_between = (1/4) (μ_{X,1} - μ_{X,2}) (μ_{Y,1} - μ_{Y,2})` (`[LQ1]`). -/
noncomputable def covBetween (v_min N : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (meanXStratum v_min N 1 - meanXStratum v_min N 2) *
    (meanYStratum v_min N 1 - meanYStratum v_min N 2)

/-- Total active covariance `Cov_B(X, Y)` on `S_act(N)` (`[LQ1]`). -/
noncomputable def covB (v_min N : ℕ) : ℝ :=
  ((2 * 3 ^ (N - 1) : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet N, (obsX v_min N x - meanXAct v_min N) * (obsY v_min N x - meanYAct v_min N)

private lemma zmod3_cases (w : ZMod (3 ^ 1)) : w = 0 ∨ w = 1 ∨ w = 2 := by
  have h : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by have := w.val_lt; omega
  rcases h with h | h | h
  · left; exact ZMod.val_injective (3 ^ 1) (by rw [h]; decide)
  · right; left; exact ZMod.val_injective (3 ^ 1) (by rw [h]; decide)
  · right; right; exact ZMod.val_injective (3 ^ 1) (by rw [h]; decide)

private lemma zmod9_cases (y : ZMod (3 ^ 2)) :
    y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 := by
  have h : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 ∨
      y.val = 5 ∨ y.val = 6 ∨ y.val = 7 ∨ y.val = 8 := by have := y.val_lt; omega
  rcases h with h | h | h | h | h | h | h | h | h
  · left; exact ZMod.val_injective (3 ^ 2) (by rw [h]; decide)
  · right; left; exact ZMod.val_injective (3 ^ 2) (by rw [h]; decide)
  · right; right; left; exact ZMod.val_injective (3 ^ 2) (by rw [h]; decide)
  · right; right; right; left; exact ZMod.val_injective (3 ^ 2) (by rw [h]; decide)
  · right; right; right; right; left; exact ZMod.val_injective (3 ^ 2) (by rw [h]; decide)
  · right; right; right; right; right; left; exact ZMod.val_injective (3 ^ 2) (by rw [h]; decide)
  · right; right; right; right; right; right; left; exact ZMod.val_injective (3 ^ 2) (by rw [h]; decide)
  · right; right; right; right; right; right; right; left; exact ZMod.val_injective (3 ^ 2) (by rw [h]; decide)
  · right; right; right; right; right; right; right; right; exact ZMod.val_injective (3 ^ 2) (by rw [h]; decide)

private lemma resolventFR_one_eval (v_min : ℕ) :
    (v_min % 2 = 0 →
      resolventFR 1 (syrDensR v_min 1) 0 = 4 / 7 ∧
      resolventFR 1 (syrDensR v_min 1) 1 = 16 / 7 ∧
      resolventFR 1 (syrDensR v_min 1) 2 = 8 / 7) ∧
    (v_min % 2 = 1 →
      resolventFR 1 (syrDensR v_min 1) 0 = 8 / 21 ∧
      resolventFR 1 (syrDensR v_min 1) 1 = 32 / 21 ∧
      resolventFR 1 (syrDensR v_min 1) 2 = 44 / 21) := by
  rcases syrDensR_one_eval v_min with ⟨h0, he, ho⟩
  constructor
  · intro hev
    rcases he hev with ⟨h1, h2⟩
    let u : ZMod (3 ^ 1) → ℝ := fun x => if x = 0 then 4 / 7 else if x = 1 then 16 / 7 else 8 / 7
    have hu : u = resolventFR 1 (syrDensR v_min 1) := by
      apply resolventFR_unique 1 (syrDensR v_min 1) u
      intro x
      have ht0 : t4Map 1 0 = 1 := by decide
      have ht1 : t4Map 1 1 = 2 := by decide
      have ht2 : t4Map 1 2 = 0 := by decide
      rcases zmod3_cases x with rfl | rfl | rfl
      · rw [ht0, h0]; dsimp only [u]; simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, ↓reduceIte]; norm_num
      · rw [ht1, h1]; dsimp only [u]
        simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
          show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
      · rw [ht2, h2]; dsimp only [u]
        simp only [show (2 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
    rw [← hu]; dsimp only [u]
    simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
      show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
  · intro hod
    rcases ho hod with ⟨h1, h2⟩
    let u : ZMod (3 ^ 1) → ℝ := fun x => if x = 0 then 8 / 21 else if x = 1 then 32 / 21 else 44 / 21
    have hu : u = resolventFR 1 (syrDensR v_min 1) := by
      apply resolventFR_unique 1 (syrDensR v_min 1) u
      intro x
      have ht0 : t4Map 1 0 = 1 := by decide
      have ht1 : t4Map 1 1 = 2 := by decide
      have ht2 : t4Map 1 2 = 0 := by decide
      rcases zmod3_cases x with rfl | rfl | rfl
      · rw [ht0, h0]; dsimp only [u]; simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, ↓reduceIte]; norm_num
      · rw [ht1, h1]; dsimp only [u]
        simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
          show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
      · rw [ht2, h2]; dsimp only [u]
        simp only [show (2 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
    rw [← hu]; dsimp only [u]
    simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
      show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num

private lemma obsX_level_one_eval (v_min : ℕ) :
    (v_min % 2 = 0 → obsX v_min 1 1 = 6 / 7 ∧ obsX v_min 1 2 = 3 / 7) ∧
    (v_min % 2 = 1 → obsX v_min 1 1 = 11 / 7 ∧ obsX v_min 1 2 = 2 / 7) := by
  have hpt : ∀ x : ZMod (3 ^ 1), obsX v_min 1 x = (3 / 4 : ℝ) * resolventFR 1 (syrDensR v_min 1) (t4Map 1 x) := by
    intro x; unfold obsX; change syrStepLR v_min 1 (syrDensR v_min 1) (2 * branchEmb3 v_min 1 0 x) = _
    unfold syrStepLR; rw [two_mul_branchEmb3_zero, liftER_branchEmb3_one]
  rcases resolventFR_one_eval v_min with ⟨he, ho⟩
  have ht1 : t4Map 1 1 = 2 := by decide
  have ht2 : t4Map 1 2 = 0 := by decide
  constructor
  · intro hev; rcases he hev with ⟨u0, _, u2⟩
    rw [hpt 1, hpt 2, ht1, ht2, u2, u0]; norm_num
  · intro hod; rcases ho hod with ⟨u0, _, u2⟩
    rw [hpt 1, hpt 2, ht1, ht2, u2, u0]; norm_num

private lemma sum_projModUp_fiber (L k : ℕ) (g : ZMod (3 ^ (L + k)) → ℝ) (z : ZMod (3 ^ L)) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (L + k)) => projModUp L k x = z), g x =
      (3 ^ k : ℝ) * iterFiberAvg L k g z := by
  induction k with
  | zero =>
    have hproj : ∀ x : ZMod (3 ^ (L + 0)), projModUp L 0 x = x := fun x => by
      unfold projModUp; simp
    simp_rw [hproj]
    simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
    simp [iterFiberAvg]
  | succ k ih =>
    let F : ZMod (3 ^ (L + k + 1)) → ℝ := fun x =>
      if projModUp L (k + 1) x = z then g x else 0
    have hrew : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (L + (k + 1))) => projModUp L (k + 1) x = z), g x =
        ∑ x : ZMod (3 ^ (L + k + 1)), F x := by
      rw [Finset.sum_filter]; rfl
    rw [hrew, sum_fiber_decomp (L + k) F]
    have hcomp : ∀ (x : ZMod (3 ^ (L + k))) (j : ℕ),
        projModUp L (k + 1) (((x.val + j * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) = projModUp L k x := by
      intro x j
      have h1 : projModUp L (k + 1) = (projModUp L k).comp (projMod (L + k)) := by
        ext; simp [projModUp, projMod]
      rw [h1, RingHom.comp_apply, projMod_lift]
    have hpt : ∀ x : ZMod (3 ^ (L + k)),
        F ((x.val : ℕ) : ZMod (3 ^ (L + k + 1))) +
          F (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) +
          F (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) =
        if projModUp L k x = z then 3 * fiberAvgR (L + k) g x else 0 := by
      intro x; dsimp only [F]
      have hc0 : projModUp L (k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1))) = projModUp L k x := by
        simpa only [zero_mul, add_zero] using hcomp x 0
      have hc1 : projModUp L (k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) = projModUp L k x := by
        simpa only [one_mul] using hcomp x 1
      have hc2 := hcomp x 2
      rw [hc0, hc1, hc2]; unfold fiberAvgR; split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_filter, ← Finset.mul_sum]
    rw [ih (fiberAvgR (L + k) g), pow_succ']
    change 3 * ((3 ^ k : ℝ) * iterFiberAvg L k (fiberAvgR (L + k) g) z) =
      3 * (3 ^ k : ℝ) * iterFiberAvg L k (fiberAvgR (L + k) g) z
    ring

private lemma card_stratumSet (N : ℕ) (hN : 1 ≤ N) (c : ℕ) (hc : c < 3) :
    (stratumSet N c).card = 3 ^ (N - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 1 + k := ⟨N - 1, by omega⟩
  rw [show 1 + k - 1 = k by omega]
  have hfilt : stratumSet (1 + k) c =
      Finset.univ.filter (fun x : ZMod (3 ^ (1 + k)) => projModUp 1 k x = (c : ZMod (3 ^ 1))) := by
    ext x; simp only [stratumSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp : (projModUp 1 k x).val = x.val % 3 := by
      have : projModUp 1 k x = (x.val : ZMod (3 ^ 1)) := by
        unfold projModUp; conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
      rw [this, ZMod.val_natCast, pow_one]
    constructor
    · intro h; apply ZMod.val_injective (3 ^ 1); rw [hp, ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt hc, h]
    · intro h; have := congrArg ZMod.val h; rw [hp, ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt hc] at this; exact this
  have hsum := sum_projModUp_fiber 1 k (fun _ => (1 : ℝ)) (c : ZMod (3 ^ 1))
  have hiter1 : ∀ j : ℕ, iterFiberAvg 1 j (fun _ : ZMod (3 ^ (1 + j)) => (1 : ℝ)) = fun _ => 1 := by
    intro j; induction j with
    | zero => rfl
    | succ j ihj =>
      change iterFiberAvg 1 j (fiberAvgR (1 + j) (fun _ => 1)) = _
      have hf1 : fiberAvgR (1 + j) (fun _ => (1 : ℝ)) = fun _ => 1 := by
        funext _; unfold fiberAvgR; norm_num
      rw [hf1, ihj]
  rw [hiter1 k, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one, ← hfilt] at hsum
  exact_mod_cast hsum

private lemma obsX_eq_three_quarters_resolvent (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    obsX v_min N x = (3 / 4 : ℝ) * resolventFR N (syrDensR v_min N) (t4Map N x) := by
  unfold obsX; change syrStepLR v_min N (syrDensR v_min N) (2 * branchEmb3 v_min N 0 x) = _
  unfold syrStepLR; rw [two_mul_branchEmb3_zero, liftER_branchEmb3_one]

private lemma fiberAvgR_resolventFR (N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) :
    fiberAvgR N (resolventFR (N + 1) f) = resolventFR N (fiberAvgR N f) := by
  apply resolventFR_unique N (fiberAvgR N f)
  intro x; unfold fiberAvgR
  set u := resolventFR (N + 1) f
  have hstep : ∀ j : ℕ,
      u (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) -
        (1 / 4 : ℝ) * u (t4Map (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) =
      f (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := fun j => resolventFR_eq (N + 1) f _
  have ht4_shift : ∀ j : ℕ,
      t4Map (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
        t4Map (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1))) + ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
    intro j; unfold t4Map
    have h3N : ((3 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) = 0 := by rw [← pow_succ', ZMod.natCast_self]
    have h4j : (4 : ZMod (3 ^ (N + 1))) * ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
        ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
      have : (4 : ZMod (3 ^ (N + 1))) * ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) -
          ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
          ((j : ℕ) : ZMod (3 ^ (N + 1))) * ((3 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
      rw [h3N, mul_zero] at this; exact sub_eq_zero.mp this
    push_cast at h4j ⊢; linear_combination h4j
  have hproj_t4 : projMod N (t4Map (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1)))) = t4Map N x := by
    unfold t4Map projMod; rw [map_add, map_mul, map_ofNat, map_one, map_natCast, ZMod.natCast_zmod_val]
  have hsum_t4 :
      u (t4Map (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1)))) +
        u (t4Map (N + 1) (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) +
        u (t4Map (N + 1) (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) =
      u (((t4Map N x).val : ℕ) : ZMod (3 ^ (N + 1))) +
        u ((((t4Map N x).val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
        u ((((t4Map N x).val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
    have h1 := ht4_shift 1; simp only [one_mul] at h1
    have h2 := ht4_shift 2; rw [h1, h2]
    have hsh := fiberSumR_shift_mul N u (t4Map (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1)))) 1 (by decide)
    simp only [one_mul, mul_one, hproj_t4] at hsh; exact hsh
  have h0 := hstep 0; simp only [zero_mul, add_zero] at h0
  have h1 := hstep 1; simp only [one_mul] at h1
  have h2 := hstep 2
  linarith

private lemma fiberAvgR_obsX (v_min N : ℕ) :
    fiberAvgR N (obsX v_min (N + 1)) = obsX v_min N := by
  funext x
  rw [obsX_eq_three_quarters_resolvent v_min N x]
  unfold fiberAvgR
  simp_rw [obsX_eq_three_quarters_resolvent v_min (N + 1)]
  set u := resolventFR (N + 1) (syrDensR v_min (N + 1))
  have ht4_shift : ∀ j : ℕ,
      t4Map (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
        t4Map (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1))) + ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
    intro j; unfold t4Map
    have h3N : ((3 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) = 0 := by rw [← pow_succ', ZMod.natCast_self]
    have h4j : (4 : ZMod (3 ^ (N + 1))) * ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
        ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
      have : (4 : ZMod (3 ^ (N + 1))) * ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) -
          ((j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
          ((j : ℕ) : ZMod (3 ^ (N + 1))) * ((3 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
      rw [h3N, mul_zero] at this; exact sub_eq_zero.mp this
    push_cast at h4j ⊢; linear_combination h4j
  have hproj_t4 : projMod N (t4Map (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1)))) = t4Map N x := by
    unfold t4Map projMod; rw [map_add, map_mul, map_ofNat, map_one, map_natCast, ZMod.natCast_zmod_val]
  have hsum_t4 :
      u (t4Map (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1)))) +
        u (t4Map (N + 1) (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) +
        u (t4Map (N + 1) (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) =
      u (((t4Map N x).val : ℕ) : ZMod (3 ^ (N + 1))) +
        u ((((t4Map N x).val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
        u ((((t4Map N x).val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
    have h1 := ht4_shift 1; simp only [one_mul] at h1
    have h2 := ht4_shift 2; rw [h1, h2]
    have hsh := fiberSumR_shift_mul N u (t4Map (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1)))) 1 (by decide)
    simp only [one_mul, mul_one, hproj_t4] at hsh; exact hsh
  have hfavg_u : fiberAvgR N u (t4Map N x) = resolventFR N (syrDensR v_min N) (t4Map N x) := by
    dsimp only [u]; rw [fiberAvgR_resolventFR, fiberAvgR_syrDensR]
  unfold fiberAvgR at hfavg_u
  linarith

private lemma iterFiberAvg_obsX (v_min k : ℕ) :
    iterFiberAvg 1 k (obsX v_min (1 + k)) = obsX v_min 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterFiberAvg 1 k (fiberAvgR (1 + k) (obsX v_min (1 + k + 1))) = obsX v_min 1
    rw [fiberAvgR_obsX v_min (1 + k), ih]

private lemma mean_strata_universal (v_min N : ℕ) (hN : 1 ≤ N) :
    (meanXStratum v_min N 1 = obsX v_min 1 1 ∧ meanXStratum v_min N 2 = obsX v_min 1 2) ∧
    (meanYStratum v_min N 1 = syrDensR v_min 1 1 ∧ meanYStratum v_min N 2 = syrDensR v_min 1 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 1 + k := ⟨N - 1, by omega⟩
  have hfilt : ∀ c : ℕ, c < 3 →
      stratumSet (1 + k) c =
        Finset.univ.filter (fun x : ZMod (3 ^ (1 + k)) => projModUp 1 k x = (c : ZMod (3 ^ 1))) := by
    intro c hc; ext x; simp only [stratumSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp : (projModUp 1 k x).val = x.val % 3 := by
      have : projModUp 1 k x = (x.val : ZMod (3 ^ 1)) := by
        unfold projModUp; conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
      rw [this, ZMod.val_natCast, pow_one]
    constructor
    · intro h; apply ZMod.val_injective (3 ^ 1); rw [hp, ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt hc, h]
    · intro h; have := congrArg ZMod.val h; rw [hp, ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt hc] at this; exact this
  have hX : ∀ c : ℕ, c < 3 → meanXStratum v_min (1 + k) c = obsX v_min 1 (c : ZMod (3 ^ 1)) := by
    intro c hc; unfold meanXStratum
    rw [show 1 + k - 1 = k by omega, hfilt c hc, sum_projModUp_fiber 1 k (obsX v_min (1 + k)) (c : ZMod (3 ^ 1)),
      iterFiberAvg_obsX v_min k, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel_left₀ (by positivity : (3 ^ k : ℝ) ≠ 0)]
  have hY : ∀ c : ℕ, c < 3 → meanYStratum v_min (1 + k) c = syrDensR v_min 1 (c : ZMod (3 ^ 1)) := by
    intro c hc; unfold meanYStratum obsY
    rw [show 1 + k - 1 = k by omega, hfilt c hc, sum_projModUp_fiber 1 k (syrDensR v_min (1 + k)) (c : ZMod (3 ^ 1)),
      iterFiberAvg_syrDensR v_min 1 k, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel_left₀ (by positivity : (3 ^ k : ℝ) ≠ 0)]
  refine ⟨⟨by simpa using hX 1 (by decide), by simpa using hX 2 (by decide)⟩,
    ⟨by simpa using hY 1 (by decide), by simpa using hY 2 (by decide)⟩⟩

private lemma activeUnitSet_eq_union (N : ℕ) :
    activeUnitSet N = stratumSet N 1 ∪ stratumSet N 2 ∧ Disjoint (stratumSet N 1) (stratumSet N 2) := by
  constructor
  · ext x; simp only [activeUnitSet, stratumSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [stratumSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega

/-- **Theorem 2.1 (`[LQ1]`): Universal All-`v_min`, All-`N ≥ 1` Exact Law of Total Covariance
`shellL2R v_min N = 10/21 + (4/9) * covWithin v_min N` & `1`-Line Wall-1 Reduction**:
1. **Exact All-`N ≥ 1` Strata Means, Base, & Between-Stratum Covariance (`∀ v_min : ℕ`)**:
   - Even `v_min`: `meanXAct = 9/14`, `meanYAct = 3/2`, `(4/9) * meanXAct * meanYAct = 3/7`, `covBetween = +3/28`;
   - Odd `v_min`: `meanXAct = 13/14`, `meanYAct = 3/2`, `(4/9) * meanXAct * meanYAct = 13/21`, `covBetween = -9/28`;
2. **Exact Universal Law of Total Covariance (`∀ v_min : ℕ, ∀ N ≥ 1`)**:
   - `covB v_min N = covBetween v_min N + covWithin v_min N`;
   - `shellL2R v_min N = (10 / 21 : ℝ) + (4 / 9 : ℝ) * covWithin v_min N` IDENTICALLY!
3. **`1`-Line Wall-1 Negative-Association / Bounded-Within-Covariance Reduction**:
   - If `∀ N ≥ 1, covWithin v_min N ≤ C`, then `∀ N ≥ 1, shellL2R v_min N ≤ 10/21 + (4/9) * C` AND
     `(3 ^ N : ℝ)⁻¹ ∑ u, syrDensR v_min N u ^ 2 ≤ 5/3 + (10/21 + (4/9) * C) * ((N - 1 : ℕ) : ℝ)`
     (in particular `covWithin ≤ 0 ⇒ shellL2 ≤ 10/21`)! -/
theorem exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction :
    -- (1) Exact All-N ≥ 1 Means, Base, & Between-Stratum Covariance (Even vs Odd v_min):
    (∀ (v_min N : ℕ), 1 ≤ N →
      (v_min % 2 = 0 →
        meanXAct v_min N = 9 / 14 ∧ meanYAct v_min N = 3 / 2 ∧
        (4 / 9 : ℝ) * meanXAct v_min N * meanYAct v_min N = 3 / 7 ∧
        covBetween v_min N = 3 / 28) ∧
      (v_min % 2 = 1 →
        meanXAct v_min N = 13 / 14 ∧ meanYAct v_min N = 3 / 2 ∧
        (4 / 9 : ℝ) * meanXAct v_min N * meanYAct v_min N = 13 / 21 ∧
        covBetween v_min N = -(9 / 28))) ∧
    -- (2) Universal Exact Law of Total Covariance & 10/21 Shell Identity (ALL v_min, ALL N ≥ 1!):
    (∀ (v_min N : ℕ), 1 ≤ N →
      covB v_min N = covBetween v_min N + covWithin v_min N ∧
      shellL2R v_min N = (10 / 21 : ℝ) + (4 / 9 : ℝ) * covWithin v_min N) ∧
    -- (3) 1-Line Wall-1 Negative-Association Reduction:
    (∀ (v_min : ℕ) (C : ℝ), (∀ N : ℕ, 1 ≤ N → covWithin v_min N ≤ C) →
      (∀ N : ℕ, 1 ≤ N → shellL2R v_min N ≤ (10 / 21 : ℝ) + (4 / 9 : ℝ) * C) ∧
      (∀ N : ℕ, 1 ≤ N →
        (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR v_min N u ^ 2 ≤
          (5 / 3 : ℝ) + ((10 / 21 : ℝ) + (4 / 9 : ℝ) * C) * ((N - 1 : ℕ) : ℝ))) := by
  have hmeans : ∀ (v_min N : ℕ), 1 ≤ N →
      meanXAct v_min N = (1 / 2 : ℝ) * (meanXStratum v_min N 1 + meanXStratum v_min N 2) ∧
      meanYAct v_min N = (1 / 2 : ℝ) * (meanYStratum v_min N 1 + meanYStratum v_min N 2) := by
    intro v_min N _
    rcases activeUnitSet_eq_union N with ⟨hun, hdisj⟩
    have h3ne : (3 ^ (N - 1) : ℝ) ≠ 0 := by positivity
    constructor
    · unfold meanXAct meanXStratum; rw [hun, Finset.sum_union hdisj, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h3ne]
    · unfold meanYAct meanYStratum; rw [hun, Finset.sum_union hdisj, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h3ne]
  have hpart1 : ∀ (v_min N : ℕ), 1 ≤ N →
      (v_min % 2 = 0 →
        meanXAct v_min N = 9 / 14 ∧ meanYAct v_min N = 3 / 2 ∧
        (4 / 9 : ℝ) * meanXAct v_min N * meanYAct v_min N = 3 / 7 ∧
        covBetween v_min N = 3 / 28) ∧
      (v_min % 2 = 1 →
        meanXAct v_min N = 13 / 14 ∧ meanYAct v_min N = 3 / 2 ∧
        (4 / 9 : ℝ) * meanXAct v_min N * meanYAct v_min N = 13 / 21 ∧
        covBetween v_min N = -(9 / 28)) := by
    intro v_min N hN
    rcases mean_strata_universal v_min N hN with ⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩
    rcases hmeans v_min N hN with ⟨hmX, hmY⟩
    rcases obsX_level_one_eval v_min with ⟨hXe, hXo⟩
    rcases syrDensR_one_eval v_min with ⟨_, hYe, hYo⟩
    constructor
    · intro hev
      rcases hXe hev with ⟨x1, x2⟩; rcases hYe hev with ⟨y1, y2⟩
      rw [x1] at hX1; rw [x2] at hX2; rw [y1] at hY1; rw [y2] at hY2
      rw [hX1, hX2] at hmX; rw [hY1, hY2] at hmY
      unfold covBetween; rw [hX1, hX2, hY1, hY2, hmX, hmY]; norm_num
    · intro hod
      rcases hXo hod with ⟨x1, x2⟩; rcases hYo hod with ⟨y1, y2⟩
      rw [x1] at hX1; rw [x2] at hX2; rw [y1] at hY1; rw [y2] at hY2
      rw [hX1, hX2] at hmX; rw [hY1, hY2] at hmY
      unfold covBetween; rw [hX1, hX2, hY1, hY2, hmX, hmY]; norm_num
  have hpart2 : ∀ (v_min N : ℕ), 1 ≤ N →
      covB v_min N = covBetween v_min N + covWithin v_min N ∧
      shellL2R v_min N = (10 / 21 : ℝ) + (4 / 9 : ℝ) * covWithin v_min N := by
    intro v_min N hN
    rcases activeUnitSet_eq_union N with ⟨hun, hdisj⟩
    rcases hmeans v_min N hN with ⟨hmX, hmY⟩
    have hcard : ∀ c : ℕ, c < 3 → ((stratumSet N c).card : ℝ) = (3 ^ (N - 1) : ℝ) := fun c hc => by
      exact_mod_cast card_stratumSet N hN c hc
    have h3ne : (3 ^ (N - 1) : ℝ) ≠ 0 := by positivity
    -- Algebraic covariance expansion on each stratum c ∈ {1, 2}:
    have hcov_exp : ∀ c : ℕ, c < 3 →
        covStratum v_min N c =
          ((3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * (∑ x ∈ stratumSet N c, obsX v_min N x * obsY v_min N x) -
          meanXStratum v_min N c * meanYStratum v_min N c := by
      intro c hc; unfold covStratum
      have hpt : ∀ x : ZMod (3 ^ N),
          (obsX v_min N x - meanXStratum v_min N c) * (obsY v_min N x - meanYStratum v_min N c) =
          obsX v_min N x * obsY v_min N x - meanXStratum v_min N c * obsY v_min N x -
            meanYStratum v_min N c * obsX v_min N x + meanXStratum v_min N c * meanYStratum v_min N c :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcard c hc]
      have hsumX : ∑ x ∈ stratumSet N c, obsX v_min N x = (3 ^ (N - 1) : ℝ) * meanXStratum v_min N c := by
        unfold meanXStratum; rw [Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel_left₀ h3ne]
      have hsumY : ∑ x ∈ stratumSet N c, obsY v_min N x = (3 ^ (N - 1) : ℝ) * meanYStratum v_min N c := by
        unfold meanYStratum; rw [Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel_left₀ h3ne]
      rw [hsumX, hsumY, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h3ne]; ring
    have hcovB_exp : covB v_min N =
        ((2 * 3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * (∑ x ∈ activeUnitSet N, obsX v_min N x * obsY v_min N x) -
        meanXAct v_min N * meanYAct v_min N := by
      unfold covB
      have hcardA : ((activeUnitSet N).card : ℝ) = 2 * (3 ^ (N - 1) : ℝ) := by
        rw [hun, Finset.card_union_of_disjoint hdisj, Nat.cast_add, hcard 1 (by decide), hcard 2 (by decide)]; ring
      have hpt : ∀ x : ZMod (3 ^ N),
          (obsX v_min N x - meanXAct v_min N) * (obsY v_min N x - meanYAct v_min N) =
          obsX v_min N x * obsY v_min N x - meanXAct v_min N * obsY v_min N x -
            meanYAct v_min N * obsX v_min N x + meanXAct v_min N * meanYAct v_min N :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcardA]
      have h23ne : (2 * (3 ^ (N - 1) : ℝ)) ≠ 0 := by positivity
      have hsumX : ∑ x ∈ activeUnitSet N, obsX v_min N x = 2 * (3 ^ (N - 1) : ℝ) * meanXAct v_min N := by
        unfold meanXAct; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel_left₀ h23ne]
      have hsumY : ∑ x ∈ activeUnitSet N, obsY v_min N x = 2 * (3 ^ (N - 1) : ℝ) * meanYAct v_min N := by
        unfold meanYAct; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel_left₀ h23ne]
      rw [hsumX, hsumY, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h3ne]; ring
    have hE_XY : ((2 * 3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * (∑ x ∈ activeUnitSet N, obsX v_min N x * obsY v_min N x) =
        (1 / 2 : ℝ) * (((3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * (∑ x ∈ stratumSet N 1, obsX v_min N x * obsY v_min N x) +
          ((3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * (∑ x ∈ stratumSet N 2, obsX v_min N x * obsY v_min N x)) := by
      rw [hun, Finset.sum_union hdisj, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h3ne]
    have hlaw : covB v_min N = covBetween v_min N + covWithin v_min N := by
      unfold covWithin covBetween
      rw [hcovB_exp, hcov_exp 1 (by decide), hcov_exp 2 (by decide), hE_XY, hmX, hmY]; ring
    refine ⟨hlaw, ?_⟩
    have hsh := (exact_all_odd_m_two_term_telescoped_l2_identity_and_supercritical_explosion.2.2.1 v_min N hN).1
    have hsh_eq : shellL2R v_min N =
        (4 / 9 : ℝ) * (meanXAct v_min N * meanYAct v_min N + covBetween v_min N + covWithin v_min N) := by
      rw [hsh]; change (4 / 9 : ℝ) * (((2 * 3 ^ (N - 1) : ℕ) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet N, obsX v_min N x * obsY v_min N x) = _
      linarith [hcovB_exp, hlaw]
    rw [hsh_eq]
    rcases hpart1 v_min N hN with ⟨he, ho⟩
    by_cases hp : v_min % 2 = 0
    · rcases he hp with ⟨_, _, hbase, hbet⟩; linarith
    · rcases ho (by omega) with ⟨_, _, hbase, hbet⟩; linarith
  refine ⟨hpart1, hpart2, ?_⟩
  · -- (3) 1-Line Wall-1 Negative-Association Reduction!
    intro v_min C hC
    have hsh_ub : ∀ N : ℕ, 1 ≤ N → shellL2R v_min N ≤ (10 / 21 : ℝ) + (4 / 9 : ℝ) * C := by
      intro N hN
      rw [(hpart2 v_min N hN).2]
      have := hC N hN; linarith
    refine ⟨hsh_ub, ?_⟩
    intro N hN
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 1 := ⟨N - 1, by omega⟩
    induction k with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, pow_one]
      have hsum3 : ∑ u : ZMod (3 ^ 1), syrDensR v_min 1 u ^ 2 =
          syrDensR v_min 1 0 ^ 2 + syrDensR v_min 1 1 ^ 2 + syrDensR v_min 1 2 ^ 2 := by
        change ∑ u : Fin 3, syrDensR v_min 1 u ^ 2 = _; rw [Fin.sum_univ_three]; rfl
      rw [hsum3]
      rcases syrDensR_one_eval v_min with ⟨h0, he, ho⟩
      by_cases hp : v_min % 2 = 0
      · rcases he hp with ⟨h1, h2⟩; rw [h0, h1, h2]; norm_num
      · rcases ho (by omega) with ⟨h1, h2⟩; rw [h0, h1, h2]; norm_num
    | succ k ihk =>
      have hdiff := shellL2R_eq_diff_sq v_min (k + 1)
      have hstep := hsh_ub (k + 1) (by omega)
      have hih := ihk (by omega)
      have hcast : (((k + 1 + 1 - 1 : ℕ) : ℝ)) = ((k + 1 - 1 : ℕ) : ℝ) + 1 := by
        rw [show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega, Nat.cast_succ]
      rw [hcast]
      linarith


/-!
## Section 3: `[LR1]` Universal All-`v_min` Exact Multi-Level Wavelet-Martingale ANOVA,
## `N`-Independent Orthogonal Increments, & Exact `‖Δ_k h‖_{L^2(B)}^2 = (3/2) shellL2` Identity
-/

/-- `k`-th active `X`-martingale increment `ΔX_k(x) = obsX_{k+1}(x) - obsX_k(π_k x)` on `ZMod (3 ^ (k + 1))`. -/
noncomputable def deltaX (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  obsX v_min (k + 1) x - obsX v_min k (projMod k x)

/-- `k`-th active `Y`-martingale increment `ΔY_k(x) = h_{k+1}(x) - h_k(π_k x)` on `ZMod (3 ^ (k + 1))`. -/
noncomputable def deltaY (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  obsY v_min (k + 1) x - obsY v_min k (projMod k x)

/-- Stratum-`c` orthogonal wavelet cross-covariance increment `c_{k+2, c}` (`[LR1]`). -/
noncomputable def waveletCrossCovStratum (v_min k c : ℕ) : ℝ :=
  ((3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ stratumSet (k + 1) c, deltaX v_min k x * deltaY v_min k x

/-- Total active orthogonal wavelet cross-covariance increment `c_{k+2}` (`[LR1]`). -/
noncomputable def waveletCrossCov (v_min k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet (k + 1), deltaX v_min k x * deltaY v_min k x

/-- Active `L^2(B)` energy of `deltaX v_min k`. -/
noncomputable def waveletVarX (v_min k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet (k + 1), deltaX v_min k x ^ 2

/-- Active `L^2(B)` energy of `deltaY v_min k`. -/
noncomputable def waveletVarY (v_min k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet (k + 1), deltaY v_min k x ^ 2

private lemma projMod_branchEmb3_zero (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    projMod (k + 1) (branchEmb3 v_min (k + 1) 0 x) = branchEmb3 v_min k 0 (projMod k x) := by
  apply ((isUnit_two_zmodM (by decide : 3 % 2 = 1) (k + 1)).pow v_min).mul_left_cancel
  have hl : (2 : ZMod (3 ^ (k + 1))) ^ v_min * projMod (k + 1) (branchEmb3 v_min (k + 1) 0 x) =
      projMod (k + 1) ((2 : ZMod (3 ^ (k + 2))) ^ v_min * branchEmb3 v_min (k + 1) 0 x) := by
    unfold projMod; rw [map_mul, map_pow, map_ofNat]
  rw [hl, branchEmb3_eq_mBranchEmb, branchEmb3_eq_mBranchEmb, two_pow_mul_mBranchEmb, two_pow_mul_mBranchEmb]
  unfold projMod; rw [map_natCast]
  have hpx : (projMod k x).val = x.val % 3 ^ k := by
    have : projMod k x = (x.val : ZMod (3 ^ k)) := by
      unfold projMod; conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
    rw [this, ZMod.val_natCast]
  have hdiv : x.val = 3 ^ k * (x.val / 3 ^ k) + (projMod k x).val := by
    rw [hpx]; exact (Nat.div_add_mod x.val (3 ^ k)).symm
  have h3x : 3 * x.val + 1 = (x.val / 3 ^ k) * 3 ^ (k + 1) + (3 * (projMod k x).val + 1) := by
    set q := x.val / 3 ^ k
    set r := (projMod k x).val
    set p := 3 ^ k
    have hp : 3 ^ (k + 1) = 3 * p := pow_succ' 3 k
    calc 3 * x.val + 1 = 3 * (p * q + r) + 1 := by rw [hdiv]
      _ = q * (3 * p) + (3 * r + 1) := by ring
      _ = q * 3 ^ (k + 1) + (3 * r + 1) := by rw [← hp]
  rw [h3x, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]; rfl

private lemma deltaX_eq_syrDensR_diff (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    deltaX v_min k x =
      syrDensR v_min (k + 2) (2 * branchEmb3 v_min (k + 1) 0 x) -
        syrDensR v_min (k + 1) (projMod (k + 1) (2 * branchEmb3 v_min (k + 1) 0 x)) := by
  unfold deltaX obsX
  have h2p : projMod (k + 1) (2 * branchEmb3 v_min (k + 1) 0 x) = 2 * branchEmb3 v_min k 0 (projMod k x) := by
    unfold projMod; rw [map_mul, map_ofNat]; exact congrArg (2 * ·) (projMod_branchEmb3_zero v_min k x)
  rw [h2p]

private lemma sum_stratumSet_fiber (N : ℕ) (hN : 1 ≤ N) (c : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) :
    ∑ y ∈ stratumSet (N + 1) c, g y =
      ∑ x ∈ stratumSet N c,
        (g ((x.val : ℕ) : ZMod (3 ^ (N + 1))) +
          g (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
          g (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by
  have hmod : ∀ (x : ZMod (3 ^ N)) (j : ℕ),
      (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))).val % 3 = x.val % 3 := by
    intro x j
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)),
      Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))]
    omega
  unfold stratumSet
  rw [Finset.sum_filter, sum_fiber_decomp N (fun y => if y.val % 3 = c then g y else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl; intro x _
  have hm0 : (((x.val : ℕ) : ZMod (3 ^ (N + 1)))).val % 3 = x.val % 3 := by
    simpa only [zero_mul, add_zero] using hmod x 0
  have hm1 : ((((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))).val % 3 = x.val % 3 := by
    simpa only [one_mul] using hmod x 1
  have hm2 : ((((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))).val % 3 = x.val % 3 := hmod x 2
  rw [hm0, hm1, hm2]
  split_ifs <;> ring

private lemma covStratum_one (v_min c : ℕ) (hc : c = 1 ∨ c = 2) :
    covStratum v_min 1 c = 0 := by
  have hc_lt : c < 3 := by omega
  have hset : stratumSet 1 c = {(c : ZMod (3 ^ 1))} := by
    ext x
    simp only [stratumSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hcv : ((c : ZMod (3 ^ 1))).val = c := by rw [ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt hc_lt]
    constructor
    · intro hx; apply ZMod.val_injective 3; rw [hcv]; have := x.val_lt; omega
    · intro hx; rw [hx, hcv]; exact Nat.mod_eq_of_lt hc_lt
  have hmX : meanXStratum v_min 1 c = obsX v_min 1 (c : ZMod (3 ^ 1)) := by
    unfold meanXStratum; rw [hset, Finset.sum_singleton]; norm_num
  unfold covStratum
  rw [hset, Finset.sum_singleton, hmX]; ring

private lemma covStratum_succ (v_min N : ℕ) (hN : 1 ≤ N) (c : ℕ) (hc : c = 1 ∨ c = 2) :
    covStratum v_min (N + 1) c = covStratum v_min N c + waveletCrossCovStratum v_min N c := by
  have hmX : meanXStratum v_min (N + 1) c = meanXStratum v_min N c := by
    rcases mean_strata_universal v_min (N + 1) (by omega) with ⟨⟨hX1', hX2'⟩, _⟩
    rcases mean_strata_universal v_min N hN with ⟨⟨hX1, hX2⟩, _⟩
    rcases hc with rfl | rfl
    · rw [hX1', hX1]
    · rw [hX2', hX2]
  have hmY : meanYStratum v_min (N + 1) c = meanYStratum v_min N c := by
    rcases mean_strata_universal v_min (N + 1) (by omega) with ⟨_, ⟨hY1', hY2'⟩⟩
    rcases mean_strata_universal v_min N hN with ⟨_, ⟨hY1, hY2⟩⟩
    rcases hc with rfl | rfl
    · rw [hY1', hY1]
    · rw [hY2', hY2]
  unfold covStratum waveletCrossCovStratum
  rw [show N + 1 - 1 = N by omega, hmX, hmY,
    sum_stratumSet_fiber N hN c (fun y => (obsX v_min (N + 1) y - meanXStratum v_min N c) * (obsY v_min (N + 1) y - meanYStratum v_min N c)),
    sum_stratumSet_fiber N hN c (fun y => deltaX v_min N y * deltaY v_min N y)]
  have hfib : ∀ x : ZMod (3 ^ N),
      (obsX v_min (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1))) - meanXStratum v_min N c) *
        (obsY v_min (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1))) - meanYStratum v_min N c) +
      (obsX v_min (N + 1) (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) - meanXStratum v_min N c) *
        (obsY v_min (N + 1) (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) - meanYStratum v_min N c) +
      (obsX v_min (N + 1) (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) - meanXStratum v_min N c) *
        (obsY v_min (N + 1) (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) - meanYStratum v_min N c) =
      3 * ((obsX v_min N x - meanXStratum v_min N c) * (obsY v_min N x - meanYStratum v_min N c)) +
      (deltaX v_min N ((x.val : ℕ) : ZMod (3 ^ (N + 1))) * deltaY v_min N ((x.val : ℕ) : ZMod (3 ^ (N + 1))) +
        deltaX v_min N (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) * deltaY v_min N (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
        deltaX v_min N (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) * deltaY v_min N (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by
    intro x
    have hp0 : projMod N ((x.val : ℕ) : ZMod (3 ^ (N + 1))) = x := by
      simpa only [zero_mul, add_zero] using projMod_lift N x 0
    have hp1 : projMod N (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := by
      simpa only [one_mul] using projMod_lift N x 1
    have hp2 : projMod N (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := projMod_lift N x 2
    have havgX := congrFun (fiberAvgR_obsX v_min N) x
    have havgY := congrFun (fiberAvgR_syrDensR v_min N) x
    unfold fiberAvgR at havgX havgY
    unfold deltaX deltaY obsY
    rw [hp0, hp1, hp2, ← havgX, ← havgY]
    ring
  simp_rw [hfib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  have hpow : 3 ^ N = 3 * 3 ^ (N - 1) := by
    have : N = (N - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpowR : (3 ^ N : ℝ) = 3 * (3 ^ (N - 1) : ℝ) := by exact_mod_cast hpow
  have h3ne : (3 ^ (N - 1) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, hpowR]
  field_simp [h3ne]

private lemma waveletCrossCov_eq_half_sum (v_min k : ℕ) :
    waveletCrossCov v_min k =
      (1 / 2 : ℝ) * (waveletCrossCovStratum v_min k 1 + waveletCrossCovStratum v_min k 2) := by
  rcases activeUnitSet_eq_union (k + 1) with ⟨hun, hdisj⟩
  have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
  unfold waveletCrossCov waveletCrossCovStratum
  rw [hun, Finset.sum_union hdisj, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [h3ne]

private lemma finset_sum_mul_sq_le {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ x ∈ s, a x * b x) ^ 2 ≤ (∑ x ∈ s, a x ^ 2) * (∑ x ∈ s, b x ^ 2) := by
  by_cases hA : ∑ x ∈ s, a x ^ 2 = 0
  · have ha0 : ∀ x ∈ s, a x = 0 := fun x hx => by
      have hle := Finset.single_le_sum (f := fun z => a z ^ 2) (fun z _ => sq_nonneg (a z)) hx
      nlinarith [sq_nonneg (a x)]
    have hAB : ∑ x ∈ s, a x * b x = 0 := Finset.sum_eq_zero fun x hx => by rw [ha0 x hx, zero_mul]
    rw [hAB, hA]; norm_num
  · have hApos : 0 < ∑ x ∈ s, a x ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _) (Ne.symm hA)
    set t : ℝ := (∑ x ∈ s, a x * b x) / (∑ x ∈ s, a x ^ 2)
    have hnn : 0 ≤ ∑ x ∈ s, (t * a x - b x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hexp : ∑ x ∈ s, (t * a x - b x) ^ 2 =
        t ^ 2 * (∑ x ∈ s, a x ^ 2) - 2 * t * (∑ x ∈ s, a x * b x) + (∑ x ∈ s, b x ^ 2) := by
      have hpt : ∀ x, (t * a x - b x) ^ 2 = t ^ 2 * a x ^ 2 - 2 * t * (a x * b x) + b x ^ 2 :=
        fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp] at hnn
    have hmul := mul_nonneg hnn (le_of_lt hApos)
    have htA : t * (∑ x ∈ s, a x ^ 2) = ∑ x ∈ s, a x * b x := div_mul_cancel₀ _ hA
    have hre : (t ^ 2 * (∑ x ∈ s, a x ^ 2) - 2 * t * (∑ x ∈ s, a x * b x) + (∑ x ∈ s, b x ^ 2)) *
        (∑ x ∈ s, a x ^ 2) =
        (∑ x ∈ s, a x ^ 2) * (∑ x ∈ s, b x ^ 2) - (∑ x ∈ s, a x * b x) ^ 2 := by
      calc _ = (t * (∑ x ∈ s, a x ^ 2)) ^ 2 - 2 * (t * (∑ x ∈ s, a x ^ 2)) * (∑ x ∈ s, a x * b x) +
          (∑ x ∈ s, a x ^ 2) * (∑ x ∈ s, b x ^ 2) := by ring
        _ = _ := by rw [htA]; ring
    linarith

/-- **Theorem 3.1 (`[LR1]`): Universal All-`v_min` Exact Multi-Level Wavelet-Martingale ANOVA,
`N`-Independent Orthogonal `shellL2` Series, Exact `‖Δ_k h‖_{L^2(B)}^2 = (3/2) shellL2`, & Sharpened Wall-1 Criterion**:
1. **Exact `N`-Independent Stratum ANOVA (`∀ v_min, N ≥ 1, c ∈ {1, 2}`)**:
   `covStratum v_min N c = ∑ k ∈ Finset.range (N - 1), waveletCrossCovStratum v_min (k + 1) c`;
2. **Exact `N`-Independent `covWithin` & `shellL2` Wavelet Series (`∀ v_min, N ≥ 1`)**:
   - `covWithin v_min N = ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1)`;
   - **`shellL2R v_min N = (10 / 21 : ℝ) + (4 / 9 : ℝ) * ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1)`**
     (with exact level-`2` anchor `shellL2R v_min 1 = 10 / 21` for ALL `v_min : ℕ`!);
3. **Exact `[LR1]` `L^2(B)` Energy Identity & Cauchy-Schwarz Bound (`∀ v_min, k ≥ 1`)**:
   - **`waveletVarY v_min k = (3 / 2 : ℝ) * shellL2R v_min k`** (EXACT!),
   - `waveletVarX v_min k ≤ (9 / 2 : ℝ) * shellL2R v_min (k + 1)`,
   - `waveletCrossCov v_min k ^ 2 ≤ waveletVarX v_min k * ((3 / 2 : ℝ) * shellL2R v_min k)`;
4. **Sharpened `[LR1]` Wall-1 Prefix-Sum Summability Reduction**:
   If `∀ N ≥ 1, ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1) ≤ M`, then
   `∀ N ≥ 1, shellL2R v_min N ≤ 10/21 + (4/9) * M` AND `E[h_N^2] ≤ 5/3 + (10/21 + (4/9) * M) * (N - 1)`! -/
theorem exact_all_vmin_wavelet_martingale_anova_and_shell_l2_series :
    -- (1) Exact N-Independent Stratum ANOVA (∀ v_min, N ≥ 1, c ∈ {1, 2}):
    (∀ (v_min N : ℕ), 1 ≤ N → ∀ (c : ℕ), c = 1 ∨ c = 2 →
      covStratum v_min N c = ∑ k ∈ Finset.range (N - 1), waveletCrossCovStratum v_min (k + 1) c) ∧
    -- (2) Exact N-Independent covWithin & shellL2 Wavelet Series (∀ v_min, N ≥ 1) + Anchor shellL2R v_min 1 = 10/21:
    (∀ (v_min N : ℕ), 1 ≤ N →
      covWithin v_min N = ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1) ∧
      shellL2R v_min N = (10 / 21 : ℝ) + (4 / 9 : ℝ) * ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1)) ∧
    (∀ v_min : ℕ, shellL2R v_min 1 = 10 / 21) ∧
    -- (3) Exact [LR1] L^2(B) Energy Identity & Cauchy-Schwarz Bound (∀ v_min, k ≥ 1):
    (∀ (v_min k : ℕ), 1 ≤ k →
      waveletVarY v_min k = (3 / 2 : ℝ) * shellL2R v_min k ∧
      waveletVarX v_min k ≤ (9 / 2 : ℝ) * shellL2R v_min (k + 1) ∧
      waveletCrossCov v_min k ^ 2 ≤ waveletVarX v_min k * ((3 / 2 : ℝ) * shellL2R v_min k)) ∧
    -- (4) Sharpened [LR1] Wall-1 Prefix-Sum Reduction:
    (∀ (v_min : ℕ) (M : ℝ), (∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1) ≤ M) →
      (∀ N : ℕ, 1 ≤ N → shellL2R v_min N ≤ (10 / 21 : ℝ) + (4 / 9 : ℝ) * M) ∧
      (∀ N : ℕ, 1 ≤ N →
        (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR v_min N u ^ 2 ≤
          (5 / 3 : ℝ) + ((10 / 21 : ℝ) + (4 / 9 : ℝ) * M) * ((N - 1 : ℕ) : ℝ))) := by
  have hpart1 : ∀ (v_min N : ℕ), 1 ≤ N → ∀ (c : ℕ), c = 1 ∨ c = 2 →
      covStratum v_min N c = ∑ k ∈ Finset.range (N - 1), waveletCrossCovStratum v_min (k + 1) c := by
    intro v_min N hN c hc
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
    induction m with
    | zero => simp [covStratum_one v_min c hc]
    | succ m ihm =>
      rw [covStratum_succ v_min (m + 1) (by omega) c hc, ihm (by omega),
        show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, Finset.sum_range_succ,
        show m + 1 - 1 + 1 = m + 1 by omega]
  have hpart2 : ∀ (v_min N : ℕ), 1 ≤ N →
      covWithin v_min N = ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1) ∧
      shellL2R v_min N = (10 / 21 : ℝ) + (4 / 9 : ℝ) * ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1) := by
    intro v_min N hN
    have hcw : covWithin v_min N = ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1) := by
      unfold covWithin
      rw [hpart1 v_min N hN 1 (Or.inl rfl), hpart1 v_min N hN 2 (Or.inr rfl),
        ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      exact (waveletCrossCov_eq_half_sum v_min (k + 1)).symm
    refine ⟨hcw, ?_⟩
    rw [(exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction.2.1 v_min N hN).2, hcw]
  refine ⟨hpart1, hpart2, fun v_min => by
      have h := (hpart2 v_min 1 le_rfl).2; simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h; exact h,
    ?_, ?_⟩
  · -- (3) Exact waveletVarY = (3/2) shellL2, waveletVarX ≤ (9/2) shellL2(k+1), Cauchy-Schwarz!
    intro v_min k hk
    have hvarY : waveletVarY v_min k = (3 / 2 : ℝ) * shellL2R v_min k := by
      unfold waveletVarY shellL2R activeUnitSet
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : ZMod (3 ^ (k + 1)) => x.val % 3 ≠ 0) (fun x => deltaY v_min k x ^ 2)).symm
      have hz : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => ¬ x.val % 3 ≠ 0), deltaY v_min k x ^ 2 = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx0 : x.val % 3 = 0 := not_not.mp (Finset.mem_filter.mp hx).2
          have hp0 : (projMod k x).val % 3 = 0 := by
            have : projMod k x = (x.val : ZMod (3 ^ k)) := by
              unfold projMod; conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
            rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), hx0]
          unfold deltaY obsY
          rw [syrDensR_zero_on_mul3 v_min (k + 1) (by omega) x hx0,
            syrDensR_zero_on_mul3 v_min k hk (projMod k x) hp0]; norm_num
      have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => x.val % 3 ≠ 0), deltaY v_min k x ^ 2 =
          ∑ x : ZMod (3 ^ (k + 1)), (syrDensR v_min (k + 1) x - syrDensR v_min k (projMod k x)) ^ 2 := by
        rw [← add_zero (∑ x ∈ _, _), ← hz, ← hsp]; rfl
      rw [hsum_eq, pow_succ' (3 : ℝ) k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
      field_simp [h3ne]
    have hvarX : waveletVarX v_min k ≤ (9 / 2 : ℝ) * shellL2R v_min (k + 1) := by
      let emb : ZMod (3 ^ (k + 1)) → ZMod (3 ^ (k + 2)) := fun x => 2 * branchEmb3 v_min (k + 1) 0 x
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        have h1 : branchEmb3 v_min (k + 1) 0 a = branchEmb3 v_min (k + 1) 0 b :=
          (isUnit_two_zmodM (by decide : 3 % 2 = 1) (k + 2)).mul_left_cancel hab
        have h2 := congrArg (fun z => (2 : ZMod (3 ^ (k + 2))) ^ v_min * z) h1
        rw [branchEmb3_eq_mBranchEmb, branchEmb3_eq_mBranchEmb, two_pow_mul_mBranchEmb, two_pow_mul_mBranchEmb] at h2
        have hv := congrArg ZMod.val h2
        have ha : 3 * a.val + 1 < 3 ^ (k + 2) := by
          have := a.val_lt; have hp : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
        have hb : 3 * b.val + 1 < 3 ^ (k + 2) := by
          have := b.val_lt; have hp : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
        exact ZMod.val_injective (3 ^ (k + 1)) (by omega)
      have hsum_le : ∑ x ∈ activeUnitSet (k + 1), deltaX v_min k x ^ 2 ≤
          ∑ u : ZMod (3 ^ (k + 2)), (syrDensR v_min (k + 2) u - syrDensR v_min (k + 1) (projMod (k + 1) u)) ^ 2 := by
        calc ∑ x ∈ activeUnitSet (k + 1), deltaX v_min k x ^ 2
            ≤ ∑ x : ZMod (3 ^ (k + 1)), deltaX v_min k x ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun x => sq_nonneg _)
          _ = ∑ x : ZMod (3 ^ (k + 1)), (syrDensR v_min (k + 2) (emb x) - syrDensR v_min (k + 1) (projMod (k + 1) (emb x))) ^ 2 := by
              apply Finset.sum_congr rfl; intro x _; rw [deltaX_eq_syrDensR_diff]
          _ = ∑ u ∈ Finset.univ.image emb, (syrDensR v_min (k + 2) u - syrDensR v_min (k + 1) (projMod (k + 1) u)) ^ 2 := by
              rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
          _ ≤ ∑ u : ZMod (3 ^ (k + 2)), (syrDensR v_min (k + 2) u - syrDensR v_min (k + 1) (projMod (k + 1) u)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun u => sq_nonneg _)
      unfold waveletVarX shellL2R
      have hpow : (3 ^ (k + 2) : ℝ) = 9 * (3 ^ k : ℝ) := by
        rw [show k + 2 = 2 + k by omega, pow_add]; norm_num
      have h3pos : (0 : ℝ) < (2 * 3 ^ k : ℕ) := by exact_mod_cast (show 0 < 2 * 3 ^ k by have := three_pow_pos k; omega)
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt h3pos))
      have hrhs : ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
            ∑ u : ZMod (3 ^ (k + 2)), (syrDensR v_min (k + 2) u - syrDensR v_min (k + 1) (projMod (k + 1) u)) ^ 2 =
          (9 / 2 : ℝ) * ((3 ^ (k + 2) : ℝ)⁻¹ *
            ∑ u : ZMod (3 ^ (k + 2)), (syrDensR v_min (k + 2) u - syrDensR v_min (k + 1) (projMod (k + 1) u)) ^ 2) := by
        rw [hpow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
        have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
        field_simp [h3ne]
      linarith
    have hcs : waveletCrossCov v_min k ^ 2 ≤ waveletVarX v_min k * ((3 / 2 : ℝ) * shellL2R v_min k) := by
      rw [← hvarY]
      unfold waveletCrossCov waveletVarX waveletVarY
      rw [mul_pow, mul_mul_mul_comm, ← sq]
      exact mul_le_mul_of_nonneg_left
        (finset_sum_mul_sq_le (activeUnitSet (k + 1)) (deltaX v_min k) (deltaY v_min k))
        (sq_nonneg _)
    exact ⟨hvarY, hvarX, hcs⟩
  · -- (4) Sharpened [LR1] Wall-1 Prefix-Sum Reduction!
    intro v_min M hM
    exact exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction.2.2 v_min M
      (fun N hN => by rw [(hpart2 v_min N hN).1]; exact hM N hN)

/-!
## Section 4: `[LQ1]` + `[LR1]` Exact Level-`3` (`mod 27`) Closed-Form Rational Theorem,
## `SHIFT = TRUE = -2235/67963` Degeneracy with Distinct `mod 9` Splits, & `V ≥ 2` Brutal Falsification
-/

private def h2Tab0Q (n : ℕ) : ℚ :=
  match n with
  | 1 => 6 / 7 | 2 => 12 / 7 | 4 => 24 / 7 | 5 => 3 / 7 | 7 => 12 / 7 | 8 => 6 / 7 | _ => 0

private def h2Tab1Q (n : ℕ) : ℚ :=
  match n with
  | 1 => 8 / 7 | 2 => 16 / 7 | 4 => 11 / 7 | 5 => 4 / 7 | 7 => 2 / 7 | 8 => 22 / 7 | _ => 0

private def h2Tab2Q (n : ℕ) : ℚ :=
  match n with
  | 1 => 24 / 7 | 2 => 6 / 7 | 4 => 12 / 7 | 5 => 12 / 7 | 7 => 6 / 7 | 8 => 3 / 7 | _ => 0

private def u2Tab0Q (n : ℕ) : ℚ :=
  match n with
  | 0 => 2480 / 9709 | 1 => 9920 / 9709 | 2 => 17264 / 9709 | 3 => 8924 / 9709
  | 4 => 35696 / 9709 | 5 => 6392 / 9709 | 6 => 5240 / 9709 | 7 => 20960 / 9709
  | _ => 1376 / 1387

private def u2Tab1Q (n : ℕ) : ℚ :=
  match n with
  | 0 => 1376 / 4161 | 1 => 5504 / 4161 | 2 => 68984 / 29127 | 3 => 17264 / 29127
  | 4 => 69056 / 29127 | 5 => 20960 / 29127 | 6 => 6392 / 29127 | 7 => 25568 / 29127
  | _ => 93140 / 29127

private def u2Tab2Q (n : ℕ) : ℚ :=
  match n with
  | 0 => 9432 / 9709 | 1 => 37728 / 9709 | 2 => 10680 / 9709 | 3 => 4464 / 9709
  | 4 => 17856 / 9709 | 5 => 17760 / 9709 | 6 => 2748 / 9709 | 7 => 10992 / 9709
  | _ => 4848 / 9709

private def liftER9Q (vm : ℕ) (a b c : ℚ) (n : ℕ) : ℚ :=
  if n % 3 = 0 then 0
  else if (2 ^ vm * n) % 3 = 1 then
    (3 / 2 : ℚ) * (match (((2 ^ vm * n + 8) % 9) / 3) % 3 with | 0 => a | 1 => b | _ => c)
  else
    (3 / 4 : ℚ) * (match (((2 ^ (vm + 1) * n + 8) % 9) / 3) % 3 with | 0 => a | 1 => b | _ => c)

private lemma zmod3_fn_eqQ (u : ZMod (3 ^ 1) → ℝ) (a b c : ℚ)
    (h0 : u 0 = (a : ℝ)) (h1 : u 1 = (b : ℝ)) (h2 : u 2 = (c : ℝ)) :
    u = fun z => ((match z.val with | 0 => a | 1 => b | _ => c : ℚ) : ℝ) := by
  funext z; rcases zmod3_cases z with rfl | rfl | rfl
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl

private lemma liftER_eq_cast_liftER9Q (vm : ℕ) (a b c : ℚ) (y : ZMod (3 ^ 2)) :
    liftER vm 1 (fun z => ((match z.val with | 0 => a | 1 => b | _ => c : ℚ) : ℝ)) y =
      ((liftER9Q vm a b c y.val : ℚ) : ℝ) := by
  unfold liftER liftER9Q
  have hmod3 : ∀ n : ℕ, ((n : ZMod (3 ^ 1))).val = n % 3 := fun n => by rw [ZMod.val_natCast]; rfl
  have hsub9 : ∀ (k : ℕ), ((2 : ZMod (3 ^ 2)) ^ k * y - 1).val = (2 ^ k * y.val + 8) % 9 := by
    intro k
    have heq : (2 : ZMod (3 ^ 2)) ^ k * y - 1 = ((2 ^ k * y.val + 8 : ℕ) : ZMod (3 ^ 2)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      have h8 : (8 : ZMod (3 ^ 2)) = -1 := by decide
      push_cast; rw [h8]; ring
    rw [heq, ZMod.val_natCast]; rfl
  simp only [hmod3, hsub9]
  split_ifs <;> push_cast <;> rfl

private lemma syrDensR_two_eval_012 :
    (∀ y : ZMod (3 ^ 2), syrDensR 0 2 y = (h2Tab0Q y.val : ℝ)) ∧
    (∀ y : ZMod (3 ^ 2), syrDensR 1 2 y = (h2Tab1Q y.val : ℝ)) ∧
    (∀ y : ZMod (3 ^ 2), syrDensR 2 2 y = (h2Tab2Q y.val : ℝ)) := by
  have hu0 := (resolventFR_one_eval 0).1 rfl
  have hu1 := (resolventFR_one_eval 1).2 rfl
  have hu2 := (resolventFR_one_eval 2).1 rfl
  have hf0 := zmod3_fn_eqQ _ (4 / 7) (16 / 7) (8 / 7) (by push_cast; exact hu0.1) (by push_cast; exact hu0.2.1) (by push_cast; exact hu0.2.2)
  have hf1 := zmod3_fn_eqQ _ (8 / 21) (32 / 21) (44 / 21) (by push_cast; exact hu1.1) (by push_cast; exact hu1.2.1) (by push_cast; exact hu1.2.2)
  have hf2 := zmod3_fn_eqQ _ (4 / 7) (16 / 7) (8 / 7) (by push_cast; exact hu2.1) (by push_cast; exact hu2.2.1) (by push_cast; exact hu2.2.2)
  have hval_lt : ∀ y : ZMod (3 ^ 2), y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨
      y.val = 4 ∨ y.val = 5 ∨ y.val = 6 ∨ y.val = 7 ∨ y.val = 8 := fun y => by have := y.val_lt; omega
  have hq0 : ∀ n : ℕ, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 →
      liftER9Q 0 (4 / 7) (16 / 7) (8 / 7) n = h2Tab0Q n := by
    intro n hn; rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · unfold liftER9Q h2Tab0Q; norm_num
  have hq1 : ∀ n : ℕ, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 →
      liftER9Q 1 (8 / 21) (32 / 21) (44 / 21) n = h2Tab1Q n := by
    intro n hn; rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · unfold liftER9Q h2Tab1Q; norm_num
  have hq2 : ∀ n : ℕ, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 →
      liftER9Q 2 (4 / 7) (16 / 7) (8 / 7) n = h2Tab2Q n := by
    intro n hn; rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · unfold liftER9Q h2Tab2Q; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro y; change liftER 0 1 (resolventFR 1 (syrDensR 0 1)) y = _
    rw [hf0, liftER_eq_cast_liftER9Q, hq0 y.val (hval_lt y)]
  · intro y; change liftER 1 1 (resolventFR 1 (syrDensR 1 1)) y = _
    rw [hf1, liftER_eq_cast_liftER9Q, hq1 y.val (hval_lt y)]
  · intro y; change liftER 2 1 (resolventFR 1 (syrDensR 2 1)) y = _
    rw [hf2, liftER_eq_cast_liftER9Q, hq2 y.val (hval_lt y)]

private lemma resolventFR_two_eval_012 :
    resolventFR 2 (syrDensR 0 2) = (fun x => (u2Tab0Q x.val : ℝ)) ∧
    resolventFR 2 (syrDensR 1 2) = (fun x => (u2Tab1Q x.val : ℝ)) ∧
    resolventFR 2 (syrDensR 2 2) = (fun x => (u2Tab2Q x.val : ℝ)) := by
  rcases syrDensR_two_eval_012 with ⟨h0, h1, h2⟩
  have ht4_val : ∀ x : ZMod (3 ^ 2), (t4Map 2 x).val = (4 * x.val + 1) % 9 := by
    intro x
    have heq : t4Map 2 x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ 2)) := by
      unfold t4Map
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      push_cast; rfl
    rw [heq, ZMod.val_natCast]; rfl
  have hval_lt : ∀ x : ZMod (3 ^ 2), x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
      x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 := fun x => by have := x.val_lt; omega
  have hq0 : ∀ n : ℕ, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 →
      u2Tab0Q n - (1 / 4 : ℚ) * u2Tab0Q ((4 * n + 1) % 9) = h2Tab0Q n := by
    intro n hn; rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · unfold u2Tab0Q h2Tab0Q; norm_num
  have hq1 : ∀ n : ℕ, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 →
      u2Tab1Q n - (1 / 4 : ℚ) * u2Tab1Q ((4 * n + 1) % 9) = h2Tab1Q n := by
    intro n hn; rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · unfold u2Tab1Q h2Tab1Q; norm_num
  have hq2 : ∀ n : ℕ, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 →
      u2Tab2Q n - (1 / 4 : ℚ) * u2Tab2Q ((4 * n + 1) % 9) = h2Tab2Q n := by
    intro n hn; rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · unfold u2Tab2Q h2Tab2Q; norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact (resolventFR_unique 2 (syrDensR 0 2) (fun x => (u2Tab0Q x.val : ℝ)) fun x => by
      rw [h0 x, ht4_val x]
      have h := congrArg (Rat.cast : ℚ → ℝ) (hq0 x.val (hval_lt x))
      push_cast at h; exact h).symm
  · exact (resolventFR_unique 2 (syrDensR 1 2) (fun x => (u2Tab1Q x.val : ℝ)) fun x => by
      rw [h1 x, ht4_val x]
      have h := congrArg (Rat.cast : ℚ → ℝ) (hq1 x.val (hval_lt x))
      push_cast at h; exact h).symm
  · exact (resolventFR_unique 2 (syrDensR 2 2) (fun x => (u2Tab2Q x.val : ℝ)) fun x => by
      rw [h2 x, ht4_val x]
      have h := congrArg (Rat.cast : ℚ → ℝ) (hq2 x.val (hval_lt x))
      push_cast at h; exact h).symm

private lemma stratumSet_two_eval :
    stratumSet 2 1 = ({1, 4, 7} : Finset (ZMod (3 ^ 2))) ∧
    stratumSet 2 2 = ({2, 5, 8} : Finset (ZMod (3 ^ 2))) := by
  constructor
  · ext x; simp only [stratumSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rcases zmod9_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · ext x; simp only [stratumSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rcases zmod9_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Theorem 4.1 (`[LQ1]` + `[LR1]`): Exact Level-`3` (`mod 27`) Closed-Form Rational ANOVA Theorem,
`SHIFT = TRUE = -2235/67963` Degeneracy with Distinct `mod 9` Splits, & `V ≥ 2` Brutal Positive-Covariance Falsification**:
1. **`SHIFT (v_min = 0)`**: `c_{3,1} = +2664/67963`, `c_{3,2} = -7134/67963`,
   `covWithin 0 2 = waveletCrossCov 0 1 = -2235/67963 < 0`, `shellL2R 0 2 = 31370/67963 < 10/21`, `covB 0 2 > 0`;
2. **`TRUE (v_min = 1)`**: `c_{3,1} = +4050/67963`, `c_{3,2} = -8520/67963`,
   `covWithin 1 2 = waveletCrossCov 1 1 = -2235/67963 < 0`, `shellL2R 1 2 = 31370/67963 < 10/21`, `covB 1 2 < 0`
   (EXACT `SHIFT = TRUE` coincidence despite strictly distinct `mod 9` splits & opposite `Cov_B` signs!);
3. **`V ≥ 2 (v_min = 2)` (Brutal Falsification of Naive `Cov_B ≤ 0` & `Cov_within ≤ 0`)**:
   `c_{3,1} = +20616/67963`, `c_{3,2} = +474/67963`,
   `covWithin 2 2 = waveletCrossCov 2 1 = +555/3577 > 0`, `shellL2R 2 2 = 1950/3577 > 10/21`, `covB 2 2 > 0`! -/
theorem exact_level_three_rational_anova_shift_true_degeneracy_and_v_ge_two_falsification :
    -- (1) SHIFT (v_min = 0):
    (waveletCrossCovStratum 0 1 1 = 2664 / 67963 ∧
      waveletCrossCovStratum 0 1 2 = -(7134 / 67963) ∧
      waveletCrossCov 0 1 = -(2235 / 67963) ∧
      covWithin 0 2 = -(2235 / 67963) ∧
      shellL2R 0 2 = 31370 / 67963 ∧
      shellL2R 0 2 < 10 / 21 ∧
      0 < covB 0 2) ∧
    -- (2) TRUE (v_min = 1) + Exact SHIFT = TRUE Degeneracy with Distinct Splits & Opposite Cov_B Signs:
    (waveletCrossCovStratum 1 1 1 = 4050 / 67963 ∧
      waveletCrossCovStratum 1 1 2 = -(8520 / 67963) ∧
      waveletCrossCov 1 1 = -(2235 / 67963) ∧
      covWithin 1 2 = -(2235 / 67963) ∧
      shellL2R 1 2 = 31370 / 67963 ∧
      shellL2R 1 2 < 10 / 21 ∧
      covB 1 2 < 0 ∧
      shellL2R 0 2 = shellL2R 1 2 ∧
      waveletCrossCovStratum 0 1 1 ≠ waveletCrossCovStratum 1 1 1) ∧
    -- (3) V ≥ 2 (v_min = 2): Brutal Positive-Covariance Falsification of Naive Cov_B ≤ 0 & Cov_within ≤ 0:
    (waveletCrossCovStratum 2 1 1 = 20616 / 67963 ∧
      waveletCrossCovStratum 2 1 2 = 474 / 67963 ∧
      waveletCrossCov 2 1 = 555 / 3577 ∧
      covWithin 2 2 = 555 / 3577 ∧
      shellL2R 2 2 = 1950 / 3577 ∧
      (10 / 21 : ℝ) < shellL2R 2 2 ∧
      0 < covWithin 2 2 ∧
      0 < covB 2 2) := by
  rcases syrDensR_two_eval_012 with ⟨h20, h21, h22⟩
  rcases resolventFR_two_eval_012 with ⟨hu0, hu1, hu2⟩
  rcases stratumSet_two_eval with ⟨hs1, hs2⟩
  have hw_eq : ∀ vm c, c = 1 ∨ c = 2 → waveletCrossCovStratum vm 1 c = covStratum vm 2 c := by
    intro vm c hc
    have h := exact_all_vmin_wavelet_martingale_anova_and_shell_l2_series.1 vm 2 (by decide) c hc
    simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, zero_add] at h
    exact h.symm
  have hcw_eq : ∀ vm, waveletCrossCov vm 1 = covWithin vm 2 := by
    intro vm
    have h := (exact_all_vmin_wavelet_martingale_anova_and_shell_l2_series.2.1 vm 2 (by decide)).1
    simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, zero_add] at h
    exact h.symm
  -- Helper: compute covStratum vm 2 1 and covStratum vm 2 2 directly via exact ℚ arithmetic (`norm_num`)!
  have hv : (1 : ZMod (3 ^ 2)).val = 1 ∧ (4 : ZMod (3 ^ 2)).val = 4 ∧ (7 : ZMod (3 ^ 2)).val = 7 ∧
      (2 : ZMod (3 ^ 2)).val = 2 ∧ (5 : ZMod (3 ^ 2)).val = 5 ∧ (8 : ZMod (3 ^ 2)).val = 8 ∧
      (t4Map 2 1).val = 5 ∧ (t4Map 2 4).val = 8 ∧ (t4Map 2 7).val = 2 ∧
      (t4Map 2 2).val = 0 ∧ (t4Map 2 5).val = 3 ∧ (t4Map 2 8).val = 6 := by decide
  have h0_s1 : covStratum 0 2 1 = 2664 / 67963 := by
    rcases mean_strata_universal 0 2 (by decide) with ⟨⟨hmX1, _⟩, ⟨hmY1, _⟩⟩
    rcases (obsX_level_one_eval 0).1 rfl with ⟨hx1, _⟩
    rcases (syrDensR_one_eval 0).2.1 rfl with ⟨hy1, _⟩
    unfold covStratum; rw [hs1, hmX1, hmY1, hx1, hy1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (1 : ZMod (3 ^ 2)) ≠ 4 by decide, show (1 : ZMod (3 ^ 2)) ≠ 7 by decide,
      show (4 : ZMod (3 ^ 2)) ≠ 7 by decide, or_self, not_false_eq_true,
      obsX_eq_three_quarters_resolvent, hu0, obsY, h20,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1]
    unfold u2Tab0Q h2Tab0Q; norm_num
  have h0_s2 : covStratum 0 2 2 = -(7134 / 67963) := by
    rcases mean_strata_universal 0 2 (by decide) with ⟨⟨_, hmX2⟩, ⟨_, hmY2⟩⟩
    rcases (obsX_level_one_eval 0).1 rfl with ⟨_, hx2⟩
    rcases (syrDensR_one_eval 0).2.1 rfl with ⟨_, hy2⟩
    unfold covStratum; rw [hs2, hmX2, hmY2, hx2, hy2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (2 : ZMod (3 ^ 2)) ≠ 5 by decide, show (2 : ZMod (3 ^ 2)) ≠ 8 by decide,
      show (5 : ZMod (3 ^ 2)) ≠ 8 by decide, or_self, not_false_eq_true,
      obsX_eq_three_quarters_resolvent, hu0, obsY, h20,
      hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2]
    unfold u2Tab0Q h2Tab0Q; norm_num
  have h1_s1 : covStratum 1 2 1 = 4050 / 67963 := by
    rcases mean_strata_universal 1 2 (by decide) with ⟨⟨hmX1, _⟩, ⟨hmY1, _⟩⟩
    rcases (obsX_level_one_eval 1).2 rfl with ⟨hx1, _⟩
    rcases (syrDensR_one_eval 1).2.2 rfl with ⟨hy1, _⟩
    unfold covStratum; rw [hs1, hmX1, hmY1, hx1, hy1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (1 : ZMod (3 ^ 2)) ≠ 4 by decide, show (1 : ZMod (3 ^ 2)) ≠ 7 by decide,
      show (4 : ZMod (3 ^ 2)) ≠ 7 by decide, or_self, not_false_eq_true,
      obsX_eq_three_quarters_resolvent, hu1, obsY, h21,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1]
    unfold u2Tab1Q h2Tab1Q; norm_num
  have h1_s2 : covStratum 1 2 2 = -(8520 / 67963) := by
    rcases mean_strata_universal 1 2 (by decide) with ⟨⟨_, hmX2⟩, ⟨_, hmY2⟩⟩
    rcases (obsX_level_one_eval 1).2 rfl with ⟨_, hx2⟩
    rcases (syrDensR_one_eval 1).2.2 rfl with ⟨_, hy2⟩
    unfold covStratum; rw [hs2, hmX2, hmY2, hx2, hy2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (2 : ZMod (3 ^ 2)) ≠ 5 by decide, show (2 : ZMod (3 ^ 2)) ≠ 8 by decide,
      show (5 : ZMod (3 ^ 2)) ≠ 8 by decide, or_self, not_false_eq_true,
      obsX_eq_three_quarters_resolvent, hu1, obsY, h21,
      hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2]
    unfold u2Tab1Q h2Tab1Q; norm_num
  have h2_s1 : covStratum 2 2 1 = 20616 / 67963 := by
    rcases mean_strata_universal 2 2 (by decide) with ⟨⟨hmX1, _⟩, ⟨hmY1, _⟩⟩
    rcases (obsX_level_one_eval 2).1 rfl with ⟨hx1, _⟩
    rcases (syrDensR_one_eval 2).2.1 rfl with ⟨hy1, _⟩
    unfold covStratum; rw [hs1, hmX1, hmY1, hx1, hy1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (1 : ZMod (3 ^ 2)) ≠ 4 by decide, show (1 : ZMod (3 ^ 2)) ≠ 7 by decide,
      show (4 : ZMod (3 ^ 2)) ≠ 7 by decide, or_self, not_false_eq_true,
      obsX_eq_three_quarters_resolvent, hu2, obsY, h22,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1]
    unfold u2Tab2Q h2Tab2Q; norm_num
  have h2_s2 : covStratum 2 2 2 = 474 / 67963 := by
    rcases mean_strata_universal 2 2 (by decide) with ⟨⟨_, hmX2⟩, ⟨_, hmY2⟩⟩
    rcases (obsX_level_one_eval 2).1 rfl with ⟨_, hx2⟩
    rcases (syrDensR_one_eval 2).2.1 rfl with ⟨_, hy2⟩
    unfold covStratum; rw [hs2, hmX2, hmY2, hx2, hy2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (2 : ZMod (3 ^ 2)) ≠ 5 by decide, show (2 : ZMod (3 ^ 2)) ≠ 8 by decide,
      show (5 : ZMod (3 ^ 2)) ≠ 8 by decide, or_self, not_false_eq_true,
      obsX_eq_three_quarters_resolvent, hu2, obsY, h22,
      hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2]
    unfold u2Tab2Q h2Tab2Q; norm_num
  have hcw0 : covWithin 0 2 = -(2235 / 67963) := by unfold covWithin; rw [h0_s1, h0_s2]; norm_num
  have hcw1 : covWithin 1 2 = -(2235 / 67963) := by unfold covWithin; rw [h1_s1, h1_s2]; norm_num
  have hcw2 : covWithin 2 2 = 555 / 3577 := by unfold covWithin; rw [h2_s1, h2_s2]; norm_num
  rcases exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction.2.1 0 2 (by decide) with ⟨hcb0, hsh0⟩
  rcases exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction.2.1 1 2 (by decide) with ⟨hcb1, hsh1⟩
  rcases exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction.2.1 2 2 (by decide) with ⟨hcb2, hsh2⟩
  have hbet0 := ((exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction.1 0 2 (by decide)).1 rfl).2.2.2
  have hbet1 := ((exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction.1 1 2 (by decide)).2 rfl).2.2.2
  have hbet2 := ((exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction.1 2 2 (by decide)).1 rfl).2.2.2
  rw [hcw0] at hsh0 hcb0; rw [hbet0] at hcb0
  rw [hcw1] at hsh1 hcb1; rw [hbet1] at hcb1
  rw [hcw2] at hsh2 hcb2; rw [hbet2] at hcb2
  refine ⟨⟨by rw [hw_eq 0 1 (Or.inl rfl), h0_s1], by rw [hw_eq 0 2 (Or.inr rfl), h0_s2],
      by rw [hcw_eq 0, hcw0], hcw0, by linarith, by linarith, by linarith⟩,
    ⟨by rw [hw_eq 1 1 (Or.inl rfl), h1_s1], by rw [hw_eq 1 2 (Or.inr rfl), h1_s2],
      by rw [hcw_eq 1, hcw1], hcw1, by linarith, by linarith, by linarith, by linarith,
      by rw [hw_eq 0 1 (Or.inl rfl), hw_eq 1 1 (Or.inl rfl), h0_s1, h1_s1]; norm_num⟩,
    ⟨by rw [hw_eq 2 1 (Or.inl rfl), h2_s1], by rw [hw_eq 2 2 (Or.inr rfl), h2_s2],
      by rw [hcw_eq 2, hcw2], hcw2, by linarith, by linarith, by linarith, by linarith⟩⟩


/-!
## Section 5: `[LP1A]` Exact All-`v_min` Level-`2`, `q = 2` Nonlinear Bellman Fixed-Point
## & Sharp Threshold Theorem (`ρ_+(2, 2) = 9/7` FOR ALL `v_min : ℕ`)
-/

/-- Nonlinear level-`2`, `q = 2` Minkowski-`L^2` Bellman operator on `ZMod (3 ^ 2)` (`[LP1A]`). -/
noncomputable def bellmanL2Q2 (v_min : ℕ) (ρ : ℝ) (y : ZMod (3 ^ 2) → ℝ) (u : ZMod (3 ^ 2)) : ℝ :=
  if u.val % 3 = 0 then 0
  else if (2 ^ v_min * u.val) % 3 = 1 then
    ((1 / 2 : ℝ) * Real.sqrt (y (2 * u)) +
      (3 / 2 : ℝ) * Real.sqrt (ρ⁻¹ * fiberAvgR 1 y
        (((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ)) : ZMod (3 ^ 1)))) ^ 2
  else
    (1 / 4 : ℝ) * y (2 * u)

private lemma sum_zmod3_shift (g : ZMod (3 ^ 1) → ℝ) (x0 a : ZMod (3 ^ 1)) (ha : a = 1 ∨ a = 2) :
    g x0 + g (x0 + a) + g (x0 + 2 * a) = g 0 + g 1 + g 2 := by
  rcases zmod3_cases x0 with rfl | rfl | rfl <;> rcases ha with rfl | rfl
  · rw [show (0 : ZMod (3 ^ 1)) + 1 = 1 by decide, show (0 : ZMod (3 ^ 1)) + 2 * 1 = 2 by decide]
  · rw [show (0 : ZMod (3 ^ 1)) + 2 = 2 by decide, show (0 : ZMod (3 ^ 1)) + 2 * 2 = 1 by decide]; ring
  · rw [show (1 : ZMod (3 ^ 1)) + 1 = 2 by decide, show (1 : ZMod (3 ^ 1)) + 2 * 1 = 0 by decide]; ring
  · rw [show (1 : ZMod (3 ^ 1)) + 2 = 0 by decide, show (1 : ZMod (3 ^ 1)) + 2 * 2 = 2 by decide]; ring
  · rw [show (2 : ZMod (3 ^ 1)) + 1 = 0 by decide, show (2 : ZMod (3 ^ 1)) + 2 * 1 = 1 by decide]; ring
  · rw [show (2 : ZMod (3 ^ 1)) + 2 = 1 by decide, show (2 : ZMod (3 ^ 1)) + 2 * 2 = 0 by decide]; ring

private lemma zmod3_div3_shift (v_min : ℕ) (w : ZMod (3 ^ 1)) (h1 : (2 ^ v_min * w.val) % 3 = 1) :
    let W : ℕ → ZMod (3 ^ 2) := fun j =>
      (2 : ZMod (3 ^ 2)) ^ v_min * (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2))) - 1
    ∀ j : ℕ, (((W j).val / 3 : ℕ) : ZMod (3 ^ 1)) =
      (((W 0).val / 3 : ℕ) : ZMod (3 ^ 1)) + ((j : ℕ) : ZMod (3 ^ 1)) * ((2 ^ v_min : ℕ) : ZMod (3 ^ 1)) := by
  intro W j
  have hmod : ∀ i : ℕ, (((w.val + i * 3 : ℕ) : ZMod (3 ^ 2))).val % 3 = w.val % 3 := fun i => by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3 ^ 2), Nat.add_mod, Nat.mul_mod]; omega
  have hW_div3 : ∀ i : ℕ, (W i).val % 3 = 0 := by
    intro i; dsimp only [W]
    have hval1 : ((2 : ZMod (3 ^ 2)) ^ v_min * (((w.val + i * 3 : ℕ) : ZMod (3 ^ 2)))).val % 3 = 1 := by
      rw [val_mod_m_eq_mul_mod_m (by decide) 1 v_min, Nat.mul_mod, hmod i, ← Nat.mul_mod, h1]
    set A : ZMod (3 ^ 2) := (2 : ZMod (3 ^ 2)) ^ v_min * (((w.val + i * 3 : ℕ) : ZMod (3 ^ 2)))
    have hsub : (A - 1).val = A.val - 1 := by
      have hA : A - 1 = ((A.val - 1 : ℕ) : ZMod (3 ^ 2)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ A.val), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hA, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := A.val_lt; omega)]
    rw [hsub]; omega
  have hmul3 : ((3 * ((W j).val / 3) : ℕ) : ZMod (3 ^ 2)) =
      ((3 * ((W 0).val / 3) + 3 * (j * 2 ^ v_min) : ℕ) : ZMod (3 ^ 2)) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hW_div3 j)),
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hW_div3 0)),
      Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    dsimp only [W]; push_cast; ring
  have hZ : (((((3 * ((W j).val / 3) : ℕ) : ℤ) - ((3 * ((W 0).val / 3) + 3 * (j * 2 ^ v_min) : ℕ) : ℤ) : ℤ)) : ZMod (3 ^ 2)) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact sub_eq_zero.mpr hmul3
  have hdvdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
  have hfac : ((3 * ((W j).val / 3) : ℕ) : ℤ) - ((3 * ((W 0).val / 3) + 3 * (j * 2 ^ v_min) : ℕ) : ℤ) =
      3 * (((((W j).val / 3 : ℕ) : ℤ) - ((((W 0).val / 3 + j * 2 ^ v_min : ℕ) : ℤ)))) := by push_cast; ring
  have hpowZ : ((3 ^ 2 : ℕ) : ℤ) = 3 * ((3 ^ 1 : ℕ) : ℤ) := by norm_num
  rw [hpowZ, hfac] at hdvdZ
  have hdvd3 := (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp hdvdZ
  have hZ1 : ((((((W j).val / 3 : ℕ) : ℤ) - ((((W 0).val / 3 + j * 2 ^ v_min : ℕ) : ℤ)) : ℤ)) : ZMod (3 ^ 1)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd3
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] at hZ1
  exact sub_eq_zero.mp hZ1

private lemma fiberAvgR_syrDensR_two_sq (v_min : ℕ) (w : ZMod (3 ^ 1)) :
    fiberAvgR 1 (fun u => syrDensR v_min 2 u ^ 2) w = (9 / 7 : ℝ) * syrDensR v_min 1 w ^ 2 := by
  have h2pow : ∀ n : ℕ, (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
    intro n; induction n with
    | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ n ihn =>
      constructor
      · intro he; rw [pow_succ', Nat.mul_mod, ihn.2 (by omega)]
      · intro ho; rw [pow_succ', Nat.mul_mod, ihn.1 (by omega)]
  have hu1_sq :
      resolventFR 1 (syrDensR v_min 1) 0 ^ 2 +
      resolventFR 1 (syrDensR v_min 1) 1 ^ 2 +
      resolventFR 1 (syrDensR v_min 1) 2 ^ 2 = 48 / 7 := by
    rcases resolventFR_one_eval v_min with ⟨he, ho⟩
    by_cases hp : v_min % 2 = 0
    · rcases he hp with ⟨a, b, c⟩; rw [a, b, c]; norm_num
    · rcases ho (by omega) with ⟨a, b, c⟩; rw [a, b, c]; norm_num
  have ha_unit : ∀ k : ℕ, ((2 ^ k : ℕ) : ZMod (3 ^ 1)) = 1 ∨ ((2 ^ k : ℕ) : ZMod (3 ^ 1)) = 2 := by
    intro k
    have hv : (((2 ^ k : ℕ) : ZMod (3 ^ 1))).val = 2 ^ k % 3 := by rw [ZMod.val_natCast]; rfl
    by_cases hp : k % 2 = 0
    · left
      have h1 : 2 ^ k % 3 = 1 := (h2pow k).1 hp
      apply ZMod.val_injective (3 ^ 1); rw [hv, h1]; decide
    · right
      have h2 : 2 ^ k % 3 = 2 := (h2pow k).2 (by omega)
      apply ZMod.val_injective (3 ^ 1); rw [hv, h2]; decide
  by_cases hw0 : w.val % 3 = 0
  · have hmod : ∀ j : ℕ, (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2))).val % 3 = 0 := fun j => by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3 ^ 2), Nat.add_mod, Nat.mul_mod]; omega
    unfold fiberAvgR
    simp only [pow_one]
    rw [syrDensR_zero_on_mul3 v_min 2 (by decide) _ (by simpa using hmod 0),
      syrDensR_zero_on_mul3 v_min 2 (by decide) _ (by simpa using hmod 1),
      syrDensR_zero_on_mul3 v_min 2 (by decide) _ (hmod 2),
      syrDensR_zero_on_mul3 v_min 1 le_rfl w hw0]
    norm_num
  · have hmod : ∀ j : ℕ, (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2))).val % 3 = w.val % 3 := fun j => by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3 ^ 2), Nat.add_mod, Nat.mul_mod]; omega
    have hmul_mod : ∀ (k j : ℕ), (2 ^ k * (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2)))).val % 3 = (2 ^ k * w.val) % 3 := by
      intro k j; rw [val_mod_m_eq_mul_mod_m (by decide) 1 k, Nat.mul_mod, hmod j, ← Nat.mul_mod]
    have hm_eq : ∀ (k j : ℕ), (2 ^ k * ((((w.val + j * 3 : ℕ) : ZMod (3 ^ 2)))).val) % 3 = (2 ^ k * w.val) % 3 :=
      fun k j => by rw [Nat.mul_mod, hmod j, ← Nat.mul_mod]
    by_cases h1 : (2 ^ v_min * w.val) % 3 = 1
    · have hsh := zmod3_div3_shift v_min w h1
      dsimp only at hsh
      have heval : ∀ j : ℕ, syrDensR v_min 2 (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2))) =
          (3 / 2 : ℝ) * resolventFR 1 (syrDensR v_min 1)
            ((((((2 : ZMod (3 ^ 2)) ^ v_min * (((w.val + 0 * 3 : ℕ) : ZMod (3 ^ 2))) - 1).val / 3 : ℕ)) : ZMod (3 ^ 1)) +
              ((j : ℕ) : ZMod (3 ^ 1)) * ((2 ^ v_min : ℕ) : ZMod (3 ^ 1))) := by
        intro j
        change liftER v_min 1 (resolventFR 1 (syrDensR v_min 1)) _ = _
        unfold liftER
        have hne0 : (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2))).val % 3 ≠ 0 := by rw [hmod j]; exact hw0
        have hm1 : (2 ^ v_min * (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2))).val) % 3 = 1 := by rw [hm_eq v_min j, h1]
        simp only [hne0, hm1, ↓reduceIte, hsh j]
      have h0 := heval 0; simp only [zero_mul, add_zero, Nat.cast_zero] at h0
      have h1e := heval 1; simp only [one_mul, Nat.cast_one] at h1e
      have h2e := heval 2; simp only [Nat.cast_ofNat] at h2e
      have hsum3 := sum_zmod3_shift (fun x => resolventFR 1 (syrDensR v_min 1) x ^ 2)
        ((((((2 : ZMod (3 ^ 2)) ^ v_min * ((w.val : ℕ) : ZMod (3 ^ 2)) - 1).val / 3 : ℕ)) : ZMod (3 ^ 1)))
        ((2 ^ v_min : ℕ) : ZMod (3 ^ 1)) (ha_unit v_min)
      have hw_val : syrDensR v_min 1 w = 2 := by
        rcases syrDensR_one_eval v_min with ⟨_, he, ho⟩
        rcases zmod3_cases w with rfl | rfl | rfl
        · exact absurd (by decide) hw0
        · have hv : (1 : ZMod (3 ^ 1)).val = 1 := by decide
          rw [hv, mul_one] at h1
          by_cases hp : v_min % 2 = 0
          · exact (he hp).1
          · have := (h2pow v_min).2 (by omega); omega
        · have hv : (2 : ZMod (3 ^ 1)).val = 2 := by decide
          rw [hv] at h1
          by_cases hp : v_min % 2 = 0
          · have := (h2pow v_min).1 hp; rw [Nat.mul_mod, this] at h1; omega
          · exact (ho (by omega)).2
      unfold fiberAvgR
      simp only [pow_one, h0, h1e, h2e, hw_val]
      simp only [zero_mul, add_zero] at h1e h2e ⊢
      set x0 : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ v_min * ((w.val : ℕ) : ZMod (3 ^ 2)) - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
      set a : ZMod (3 ^ 1) := ((2 ^ v_min : ℕ) : ZMod (3 ^ 1))
      have hfac : ((3 / 2 : ℝ) * resolventFR 1 (syrDensR v_min 1) x0) ^ 2 +
          ((3 / 2 : ℝ) * resolventFR 1 (syrDensR v_min 1) (x0 + a)) ^ 2 +
          ((3 / 2 : ℝ) * resolventFR 1 (syrDensR v_min 1) (x0 + 2 * a)) ^ 2 =
          (9 / 4 : ℝ) * (resolventFR 1 (syrDensR v_min 1) 0 ^ 2 +
            resolventFR 1 (syrDensR v_min 1) 1 ^ 2 +
            resolventFR 1 (syrDensR v_min 1) 2 ^ 2) := by
        rw [← hsum3]; ring
      rw [hfac, hu1_sq]; norm_num
    · have h1' : (2 ^ (v_min + 1) * w.val) % 3 = 1 := by
        have hprod : (2 ^ v_min * w.val) % 3 = 2 := by
          by_cases hp : v_min % 2 = 0
          · have := (h2pow v_min).1 hp; rw [Nat.mul_mod, this] at h1 ⊢; omega
          · have := (h2pow v_min).2 (by omega); rw [Nat.mul_mod, this] at h1 ⊢; omega
        rw [pow_succ', mul_assoc, Nat.mul_mod, hprod]
      have hsh := zmod3_div3_shift (v_min + 1) w h1'
      dsimp only at hsh
      have heval : ∀ j : ℕ, syrDensR v_min 2 (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2))) =
          (3 / 4 : ℝ) * resolventFR 1 (syrDensR v_min 1)
            ((((((2 : ZMod (3 ^ 2)) ^ (v_min + 1) * (((w.val + 0 * 3 : ℕ) : ZMod (3 ^ 2))) - 1).val / 3 : ℕ)) : ZMod (3 ^ 1)) +
              ((j : ℕ) : ZMod (3 ^ 1)) * ((2 ^ (v_min + 1) : ℕ) : ZMod (3 ^ 1))) := by
        intro j
        change liftER v_min 1 (resolventFR 1 (syrDensR v_min 1)) _ = _
        unfold liftER
        have hne0 : (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2))).val % 3 ≠ 0 := by rw [hmod j]; exact hw0
        have hm1 : (2 ^ v_min * (((w.val + j * 3 : ℕ) : ZMod (3 ^ 2))).val) % 3 ≠ 1 := by rw [hm_eq v_min j]; exact h1
        simp only [hne0, hm1, ↓reduceIte, hsh j]
      have h0 := heval 0; simp only [zero_mul, add_zero, Nat.cast_zero] at h0
      have h1e := heval 1; simp only [one_mul, Nat.cast_one] at h1e
      have h2e := heval 2; simp only [Nat.cast_ofNat] at h2e
      have hsum3 := sum_zmod3_shift (fun x => resolventFR 1 (syrDensR v_min 1) x ^ 2)
        ((((((2 : ZMod (3 ^ 2)) ^ (v_min + 1) * ((w.val : ℕ) : ZMod (3 ^ 2)) - 1).val / 3 : ℕ)) : ZMod (3 ^ 1)))
        ((2 ^ (v_min + 1) : ℕ) : ZMod (3 ^ 1)) (ha_unit (v_min + 1))
      have hw_val : syrDensR v_min 1 w = 1 := by
        rcases syrDensR_one_eval v_min with ⟨_, he, ho⟩
        rcases zmod3_cases w with rfl | rfl | rfl
        · exact absurd (by decide) hw0
        · have hv : (1 : ZMod (3 ^ 1)).val = 1 := by decide
          rw [hv, mul_one] at h1
          by_cases hp : v_min % 2 = 0
          · have := (h2pow v_min).1 hp; omega
          · exact (ho (by omega)).1
        · have hv : (2 : ZMod (3 ^ 1)).val = 2 := by decide
          rw [hv] at h1
          by_cases hp : v_min % 2 = 0
          · exact (he hp).2
          · have := (h2pow v_min).2 (by omega); rw [Nat.mul_mod, this] at h1; omega
      unfold fiberAvgR
      simp only [pow_one, h0, h1e, h2e, hw_val]
      simp only [zero_mul, add_zero] at h1e h2e ⊢
      set x0 : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ (v_min + 1) * ((w.val : ℕ) : ZMod (3 ^ 2)) - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
      set a : ZMod (3 ^ 1) := ((2 ^ (v_min + 1) : ℕ) : ZMod (3 ^ 1))
      have hfac : ((3 / 4 : ℝ) * resolventFR 1 (syrDensR v_min 1) x0) ^ 2 +
          ((3 / 4 : ℝ) * resolventFR 1 (syrDensR v_min 1) (x0 + a)) ^ 2 +
          ((3 / 4 : ℝ) * resolventFR 1 (syrDensR v_min 1) (x0 + 2 * a)) ^ 2 =
          (9 / 16 : ℝ) * (resolventFR 1 (syrDensR v_min 1) 0 ^ 2 +
            resolventFR 1 (syrDensR v_min 1) 1 ^ 2 +
            resolventFR 1 (syrDensR v_min 1) 2 ^ 2) := by
        rw [← hsum3]; ring
      rw [hfac, hu1_sq]; norm_num

private lemma syrDensR_two_recurrence (v_min : ℕ) (u : ZMod (3 ^ 2)) :
    syrDensR v_min 2 u =
      (1 / 2 : ℝ) * syrDensR v_min 2 (2 * u) +
      if (2 ^ v_min * u.val) % 3 = 1 then
        (3 / 2 : ℝ) * syrDensR v_min 1 (((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ)) : ZMod (3 ^ 1))
      else 0 := by
  have heq := mSyrStep_eq (by decide : 3 ≤ 3) (by decide : 3 % 2 = 1) v_min 1 (syrDensR v_min 1) u
  rw [← syrStepLR_eq_mSyrStep] at heq
  change syrDensR v_min 2 u - (1 / 2 : ℝ) * syrDensR v_min 2 (2 * u) = mSource 3 v_min 1 (syrDensR v_min 1) u at heq
  unfold mSource at heq
  split_ifs at heq ⊢
  · norm_num at heq; linarith
  · linarith

private lemma two_orbit_hits_four_mod9 (t : ZMod (3 ^ 2)) (ht : t.val % 3 ≠ 0) :
    ∃ k : ℕ, k < 6 ∧ (2 : ZMod (3 ^ 2)) ^ k * t = 4 := by
  rcases zmod9_cases t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by decide) ht
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact absurd (by decide) ht
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact absurd (by decide) ht
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩

/-- **Theorem 5.1 (`[LP1A]`): Exact All-`v_min` Level-`2`, `q = 2` Nonlinear Bellman Fixed-Point &
Sharp Threshold Theorem (`ρ_+(2, 2) = 9/7` FOR ALL `v_min : ℕ`)**:
1. **Exact Level-`2` Fiber Second-Moment Ratio (`∀ v_min : ℕ, ∀ w : ZMod 3`)**:
   `fiberAvgR 1 (fun u => syrDensR v_min 2 u ^ 2) w = (9 / 7 : ℝ) * syrDensR v_min 1 w ^ 2`;
2. **Exact Fixed Point at `ρ = 9/7` & Universal Feasibility for `ρ ≥ 9/7`**:
   `y*(u) = syrDensR v_min 2 u ^ 2` satisfies `bellmanL2Q2 v_min (9 / 7) y* u = y*(u)` identically
   and `bellmanL2Q2 v_min ρ y* u ≤ y*(u)` for EVERY `ρ ≥ 9 / 7` and EVERY `u : ZMod 9`;
3. **Unconditional Strict Infeasibility Below `9/7` (`∀ v_min : ℕ, ∀ ρ ∈ (0, 9/7)`)**:
   NO nonnegative weight `y : ZMod 9 → ℝ` strictly positive on `(ℤ/9ℤ)^×` can satisfy
   `∀ u, u.val % 3 ≠ 0 → bellmanL2Q2 v_min ρ y u ≤ y u`! -/
theorem exact_all_vmin_level_two_q_two_bellman_nine_sevenths_threshold :
    -- (1) Exact fiber second-moment ratio 9/7 for ALL v_min and ALL w : ZMod 3:
    (∀ (v_min : ℕ) (w : ZMod (3 ^ 1)),
      fiberAvgR 1 (fun u => syrDensR v_min 2 u ^ 2) w = (9 / 7 : ℝ) * syrDensR v_min 1 w ^ 2) ∧
    -- (2) Exact fixed point at ρ = 9/7 and feasibility for all ρ ≥ 9/7:
    (∀ (v_min : ℕ) (u : ZMod (3 ^ 2)),
      bellmanL2Q2 v_min (9 / 7) (fun z => syrDensR v_min 2 z ^ 2) u = syrDensR v_min 2 u ^ 2) ∧
    (∀ (v_min : ℕ) (ρ : ℝ), (9 / 7 : ℝ) ≤ ρ → ∀ (u : ZMod (3 ^ 2)),
      bellmanL2Q2 v_min ρ (fun z => syrDensR v_min 2 z ^ 2) u ≤ syrDensR v_min 2 u ^ 2) ∧
    -- (3) Strict infeasibility of ANY positive y on (ℤ/9ℤ)^× for ALL 0 < ρ < 9/7 and ALL v_min:
    (∀ (v_min : ℕ) (ρ : ℝ), 0 < ρ → ρ < 9 / 7 →
      ∀ (y : ZMod (3 ^ 2) → ℝ),
        (∀ z : ZMod (3 ^ 2), 0 ≤ y z) →
        (∀ u : ZMod (3 ^ 2), u.val % 3 ≠ 0 → 0 < y u) →
        (∀ u : ZMod (3 ^ 2), u.val % 3 ≠ 0 → bellmanL2Q2 v_min ρ y u ≤ y u) →
        False) := by
  have hfix : ∀ (v_min : ℕ) (u : ZMod (3 ^ 2)),
      bellmanL2Q2 v_min (9 / 7) (fun z => syrDensR v_min 2 z ^ 2) u = syrDensR v_min 2 u ^ 2 := by
    intro v_min u
    unfold bellmanL2Q2
    have hrec := syrDensR_two_recurrence v_min u
    split_ifs with hu0 hm1
    · rw [syrDensR_zero_on_mul3 v_min 2 (by decide) u hu0]; norm_num
    · rw [fiberAvgR_syrDensR_two_sq v_min,
        show (9 / 7 : ℝ)⁻¹ * ((9 / 7 : ℝ) * syrDensR v_min 1 _ ^ 2) = syrDensR v_min 1 _ ^ 2 by ring,
        Real.sqrt_sq (syrDensR_nonneg v_min 2 _), Real.sqrt_sq (syrDensR_nonneg v_min 1 _)]
      simp only [hm1, ↓reduceIte] at hrec
      rw [hrec]
    · simp only [hm1, ↓reduceIte, add_zero] at hrec
      rw [hrec]; ring
  have hfeas : ∀ (v_min : ℕ) (ρ : ℝ), (9 / 7 : ℝ) ≤ ρ → ∀ (u : ZMod (3 ^ 2)),
      bellmanL2Q2 v_min ρ (fun z => syrDensR v_min 2 z ^ 2) u ≤ syrDensR v_min 2 u ^ 2 := by
    intro v_min ρ hρ u
    rw [← hfix v_min u]
    unfold bellmanL2Q2
    split_ifs with hu0 hm1
    · exact le_rfl
    · set w : ZMod (3 ^ 1) := (((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ)) : ZMod (3 ^ 1))
      have hinv : ρ⁻¹ ≤ (9 / 7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hρ
      have hfavg_nn : 0 ≤ fiberAvgR 1 (fun z => syrDensR v_min 2 z ^ 2) w := by
        unfold fiberAvgR; positivity
      have hsq_le : Real.sqrt (ρ⁻¹ * fiberAvgR 1 (fun z => syrDensR v_min 2 z ^ 2) w) ≤
          Real.sqrt ((9 / 7 : ℝ)⁻¹ * fiberAvgR 1 (fun z => syrDensR v_min 2 z ^ 2) w) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hinv hfavg_nn)
      have hbase_nn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (syrDensR v_min 2 (2 * u) ^ 2) +
          (3 / 2 : ℝ) * Real.sqrt (ρ⁻¹ * fiberAvgR 1 (fun z => syrDensR v_min 2 z ^ 2) w) := by positivity
      nlinarith
    · exact le_rfl
  refine ⟨fiberAvgR_syrDensR_two_sq, hfix, hfeas, ?_⟩
  · -- (3) Strict infeasibility below 9/7 via min-ratio 6-cycle ⟨2⟩-orbit propagation!
    intro v_min ρ hρ_pos hρ_lt y hy_nn hy_pos hbell
    let U : Finset (ZMod (3 ^ 2)) := activeUnitSet 2
    have hUne : U.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
    let r : ZMod (3 ^ 2) → ℝ := fun u => y u / syrDensR v_min 2 u ^ 2
    obtain ⟨u0, hu0_mem, hu0_min⟩ := Finset.exists_min_image U r hUne
    have hu0_ne : u0.val % 3 ≠ 0 := (Finset.mem_filter.mp hu0_mem).2
    set c : ℝ := r u0
    have hc_pos : 0 < c := div_pos (hy_pos u0 hu0_ne)
      (pow_pos (syrDensR_pos_on_units v_min 2 u0 (fun _ => hu0_ne)) 2)
    have hcy_le : ∀ z : ZMod (3 ^ 2), c * syrDensR v_min 2 z ^ 2 ≤ y z := by
      intro z
      by_cases hz : z.val % 3 = 0
      · rw [syrDensR_zero_on_mul3 v_min 2 (by decide) z hz]; simp [hy_nn z]
      · have hle : c ≤ y z / syrDensR v_min 2 z ^ 2 :=
          hu0_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
        have hpos : 0 < syrDensR v_min 2 z ^ 2 :=
          pow_pos (syrDensR_pos_on_units v_min 2 z (fun _ => hz)) 2
        exact (le_div_iff₀ hpos).mp hle
    have hfavg_ge : ∀ w : ZMod (3 ^ 1),
        c * ((9 / 7 : ℝ) * syrDensR v_min 1 w ^ 2) ≤ fiberAvgR 1 y w := by
      intro w
      rw [← fiberAvgR_syrDensR_two_sq v_min w]
      unfold fiberAvgR; dsimp only
      have h0 := hcy_le ((w.val : ℕ) : ZMod (3 ^ 2))
      have h1 := hcy_le (((w.val + 3 ^ 1 : ℕ) : ZMod (3 ^ 2)))
      have h2 := hcy_le (((w.val + 2 * 3 ^ 1 : ℕ) : ZMod (3 ^ 2)))
      calc c * ((1 / 3 : ℝ) * (syrDensR v_min 2 ((w.val : ℕ) : ZMod (3 ^ 2)) ^ 2 +
            syrDensR v_min 2 (((w.val + 3 ^ 1 : ℕ) : ZMod (3 ^ 2))) ^ 2 +
            syrDensR v_min 2 (((w.val + 2 * 3 ^ 1 : ℕ) : ZMod (3 ^ 2))) ^ 2))
          = (1 / 3 : ℝ) * (c * syrDensR v_min 2 ((w.val : ℕ) : ZMod (3 ^ 2)) ^ 2 +
            c * syrDensR v_min 2 (((w.val + 3 ^ 1 : ℕ) : ZMod (3 ^ 2))) ^ 2 +
            c * syrDensR v_min 2 (((w.val + 2 * 3 ^ 1 : ℕ) : ZMod (3 ^ 2))) ^ 2) := by ring
        _ ≤ (1 / 3 : ℝ) * (y ((w.val : ℕ) : ZMod (3 ^ 2)) +
            y (((w.val + 3 ^ 1 : ℕ) : ZMod (3 ^ 2))) +
            y (((w.val + 2 * 3 ^ 1 : ℕ) : ZMod (3 ^ 2)))) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0 h1) h2) (by norm_num)
    have hstep : ∀ u : ZMod (3 ^ 2), u.val % 3 ≠ 0 → y u = c * syrDensR v_min 2 u ^ 2 →
        ¬ ((2 ^ v_min * u.val) % 3 = 1 ∧
          (((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ)) : ZMod (3 ^ 1)) ≠ 0) ∧
        y (2 * u) = c * syrDensR v_min 2 (2 * u) ^ 2 := by
      intro u hu_ne hyu
      have hrec := syrDensR_two_recurrence v_min u
      have hbu := hbell u hu_ne
      unfold bellmanL2Q2 at hbu
      simp only [hu_ne, ↓reduceIte] at hbu
      have hno_act : ¬ ((2 ^ v_min * u.val) % 3 = 1 ∧
          (((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ)) : ZMod (3 ^ 1)) ≠ 0) := by
        rintro ⟨hm1, hw_ne0⟩
        simp only [hm1, ↓reduceIte] at hbu hrec
        set w : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
        have hw_mod : w.val % 3 ≠ 0 := by
          intro h0; apply hw_ne0; apply ZMod.val_injective 3; rw [ZMod.val_zero]; have := w.val_lt; omega
        have hw_pos : 0 < syrDensR v_min 1 w := syrDensR_pos_on_units v_min 1 w (fun _ => hw_mod)
        have h97_gt : 1 < ρ⁻¹ * (9 / 7 : ℝ) := by
          have : ρ * (ρ⁻¹ * (9 / 7 : ℝ)) = 9 / 7 := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hρ_pos), one_mul]
          nlinarith
        have hstrict_arg : c * syrDensR v_min 1 w ^ 2 < ρ⁻¹ * fiberAvgR 1 y w := by
          have h1 := mul_le_mul_of_nonneg_left (hfavg_ge w) (inv_nonneg.mpr (le_of_lt hρ_pos))
          have h2 : c * syrDensR v_min 1 w ^ 2 < ρ⁻¹ * (c * ((9 / 7 : ℝ) * syrDensR v_min 1 w ^ 2)) := by
            have hcw : 0 < c * syrDensR v_min 1 w ^ 2 := mul_pos hc_pos (pow_pos hw_pos 2)
            nlinarith
          linarith
        have hsq1 : Real.sqrt (c * syrDensR v_min 2 (2 * u) ^ 2) ≤ Real.sqrt (y (2 * u)) :=
          Real.sqrt_le_sqrt (hcy_le (2 * u))
        have hsq2 : Real.sqrt (c * syrDensR v_min 1 w ^ 2) < Real.sqrt (ρ⁻¹ * fiberAvgR 1 y w) :=
          Real.sqrt_lt_sqrt (by positivity) hstrict_arg
        have hsc1 : Real.sqrt (c * syrDensR v_min 2 (2 * u) ^ 2) = Real.sqrt c * syrDensR v_min 2 (2 * u) := by
          rw [Real.sqrt_mul (le_of_lt hc_pos), Real.sqrt_sq (syrDensR_nonneg v_min 2 _)]
        have hsc2 : Real.sqrt (c * syrDensR v_min 1 w ^ 2) = Real.sqrt c * syrDensR v_min 1 w := by
          rw [Real.sqrt_mul (le_of_lt hc_pos), Real.sqrt_sq (syrDensR_nonneg v_min 1 _)]
        rw [hsc1] at hsq1; rw [hsc2] at hsq2
        have hlin : Real.sqrt c * syrDensR v_min 2 u <
            (1 / 2 : ℝ) * Real.sqrt (y (2 * u)) + (3 / 2 : ℝ) * Real.sqrt (ρ⁻¹ * fiberAvgR 1 y w) := by
          rw [hrec]; linarith
        have hsq_lt : (Real.sqrt c * syrDensR v_min 2 u) ^ 2 <
            ((1 / 2 : ℝ) * Real.sqrt (y (2 * u)) + (3 / 2 : ℝ) * Real.sqrt (ρ⁻¹ * fiberAvgR 1 y w)) ^ 2 := by
          have hlhs_nn : 0 ≤ Real.sqrt c * syrDensR v_min 2 u := mul_nonneg (Real.sqrt_nonneg c) (syrDensR_nonneg v_min 2 u)
          nlinarith
        rw [mul_pow, Real.sq_sqrt (le_of_lt hc_pos)] at hsq_lt
        linarith
      refine ⟨hno_act, ?_⟩
      by_cases hm1 : (2 ^ v_min * u.val) % 3 = 1
      · have hw0 : ((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ) : ZMod (3 ^ 1)) = 0 := by
          by_contra hne; exact hno_act ⟨hm1, hne⟩
        simp only [hm1, ↓reduceIte] at hbu hrec
        rw [hw0, syrDensR_zero_on_mul3 v_min 1 le_rfl 0 (by decide), mul_zero, add_zero] at hrec
        set w0 : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
        have hsq_ge : (1 / 4 : ℝ) * y (2 * u) ≤
            ((1 / 2 : ℝ) * Real.sqrt (y (2 * u)) + (3 / 2 : ℝ) * Real.sqrt (ρ⁻¹ * fiberAvgR 1 y w0)) ^ 2 := by
          have h1 : 0 ≤ Real.sqrt (y (2 * u)) := Real.sqrt_nonneg _
          have h2 : 0 ≤ Real.sqrt (ρ⁻¹ * fiberAvgR 1 y w0) := Real.sqrt_nonneg _
          have hsq : ((1 / 2 : ℝ) * Real.sqrt (y (2 * u))) ^ 2 = (1 / 4 : ℝ) * y (2 * u) := by
            rw [mul_pow, Real.sq_sqrt (hy_nn (2 * u))]; ring
          nlinarith
        have hle2 := hcy_le (2 * u)
        rw [hrec] at hyu
        nlinarith
      · simp only [hm1, ↓reduceIte, add_zero] at hbu hrec
        have hle2 := hcy_le (2 * u)
        rw [hrec] at hyu
        nlinarith
    have horb : ∀ k : ℕ, ((2 : ZMod (3 ^ 2)) ^ k * u0).val % 3 ≠ 0 ∧
        y ((2 : ZMod (3 ^ 2)) ^ k * u0) = c * syrDensR v_min 2 ((2 : ZMod (3 ^ 2)) ^ k * u0) ^ 2 := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, one_mul]
        refine ⟨hu0_ne, ?_⟩
        dsimp only [c, r]
        exact (div_mul_cancel₀ _ (ne_of_gt (pow_pos (syrDensR_pos_on_units v_min 2 u0 (fun _ => hu0_ne)) 2))).symm
      | succ k ihk =>
        rcases ihk with ⟨hne_k, hy_k⟩
        have hpow : (2 : ZMod (3 ^ 2)) ^ (k + 1) * u0 = 2 * ((2 : ZMod (3 ^ 2)) ^ k * u0) := by
          rw [pow_succ' (2 : ZMod (3 ^ 2)) k, mul_assoc]
        rw [hpow]
        have hne_2 : (2 * ((2 : ZMod (3 ^ 2)) ^ k * u0)).val % 3 ≠ 0 := by
          have := val_mod_m_eq_mul_mod_m (by decide : 3 ≤ 3) 1 1 ((2 : ZMod (3 ^ 2)) ^ k * u0)
          simp only [pow_one] at this; rw [this]; omega
        exact ⟨hne_2, (hstep _ hne_k hy_k).2⟩
    have ht_ne : ((2 : ZMod (3 ^ 2)) ^ v_min * u0).val % 3 ≠ 0 := by
      rw [val_mod_m_eq_mul_mod_m (by decide : 3 ≤ 3) 1 v_min u0]
      have h2p_all : ∀ n : ℕ, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
        intro n; induction n with
        | zero => left; rfl
        | succ n ihn => rw [pow_succ', Nat.mul_mod]; rcases ihn with h | h <;> simp [h]
      rw [Nat.mul_mod]; rcases h2p_all v_min with h | h <;> rw [h] <;> omega
    obtain ⟨k, _, hk4⟩ := two_orbit_hits_four_mod9 ((2 : ZMod (3 ^ 2)) ^ v_min * u0) ht_ne
    set u_star : ZMod (3 ^ 2) := (2 : ZMod (3 ^ 2)) ^ k * u0
    rcases horb k with ⟨hne_s, hy_s⟩
    have h4 : (2 : ZMod (3 ^ 2)) ^ v_min * u_star = 4 := by
      dsimp only [u_star]; linear_combination hk4
    have hm1_s : (2 ^ v_min * u_star.val) % 3 = 1 := by
      have := val_mod_m_eq_mul_mod_m (by decide : 3 ≤ 3) 1 v_min u_star
      rw [← this, h4]; decide
    have hw_ne0_s : ((((2 : ZMod (3 ^ 2)) ^ v_min * u_star - 1).val / 3 : ℕ) : ZMod (3 ^ 1)) ≠ 0 := by
      rw [h4]; decide
    exact (hstep u_star hne_s hy_s).1 ⟨hm1_s, hw_ne0_s⟩

/-!
## Section 6: `[LP1C]` Formal Barrier `#39` — Universal Fixed-`L` `L^q` Martingale-Jensen
## Monotonicity & Strict Growth Obstruction (`∀ v_min, L ≥ 1, k, α_L ≥ 0, q ≥ 1`)
-/

private lemma rpow_avg_three_le {q a b c : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ((a + b + c) / 3) ^ q ≤ (a ^ q + b ^ q + c ^ q) / 3 := by
  have hconv := convexOn_rpow hq
  have h12 : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ q ≤ (1 / 2 : ℝ) * a ^ q + (1 / 2 : ℝ) * b ^ q :=
    hconv.2 ha hb (by norm_num) (by norm_num) (by norm_num)
  have hab_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b := by linarith
  have h23 : ((2 / 3 : ℝ) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) + (1 / 3 : ℝ) * c) ^ q ≤
      (2 / 3 : ℝ) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ q + (1 / 3 : ℝ) * c ^ q :=
    hconv.2 hab_nn hc (by norm_num) (by norm_num) (by norm_num)
  have hcomb : (2 / 3 : ℝ) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) + (1 / 3 : ℝ) * c = (a + b + c) / 3 := by ring
  rw [hcomb] at h23
  linarith

private lemma rpow_avg_three_lt {q a b c : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hne : ¬ (a = b ∧ b = c)) :
    ((a + b + c) / 3) ^ q < (a ^ q + b ^ q + c ^ q) / 3 := by
  have hconv := convexOn_rpow (le_of_lt hq)
  have hstrict := strictConvexOn_rpow hq
  have hcomb : (2 / 3 : ℝ) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) + (1 / 3 : ℝ) * c = (a + b + c) / 3 := by ring
  have hab_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b := by linarith
  by_cases hab : a = b
  · have hbc : b ≠ c := fun h => hne ⟨hab, h⟩
    have h23 : ((2 / 3 : ℝ) * b + (1 / 3 : ℝ) * c) ^ q < (2 / 3 : ℝ) * b ^ q + (1 / 3 : ℝ) * c ^ q :=
      hstrict.2 hb hc hbc (by norm_num) (by norm_num) (by norm_num)
    have hcomb' : (2 / 3 : ℝ) * b + (1 / 3 : ℝ) * c = (a + b + c) / 3 := by linarith
    rw [hcomb'] at h23
    rw [hab] at h23 ⊢
    linarith
  · have h12 : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ q < (1 / 2 : ℝ) * a ^ q + (1 / 2 : ℝ) * b ^ q :=
      hstrict.2 ha hb hab (by norm_num) (by norm_num) (by norm_num)
    have h23 : ((2 / 3 : ℝ) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) + (1 / 3 : ℝ) * c) ^ q ≤
        (2 / 3 : ℝ) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ q + (1 / 3 : ℝ) * c ^ q :=
      hconv.2 hab_nn hc (by norm_num) (by norm_num) (by norm_num)
    rw [hcomb] at h23
    linarith

private lemma projModUp_lift_eq (L k : ℕ) (x : ZMod (3 ^ (L + k))) (j : ℕ) :
    projModUp L (k + 1) (((x.val + j * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) = projModUp L k x := by
  unfold projModUp
  have h3pow : ((3 ^ (L + k) : ℕ) : ZMod (3 ^ L)) = 0 := by
    rw [pow_add, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, h3pow, mul_zero, add_zero]
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]

private lemma projModUp_mod3_eq (L k : ℕ) (hL : 1 ≤ L) (x : ZMod (3 ^ (L + k))) :
    (projModUp L k x).val % 3 = x.val % 3 := by
  have hp : projModUp L k x = (x.val : ZMod (3 ^ L)) := by
    unfold projModUp; conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
  rw [hp, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

/-- **Theorem 6.1 (`[LP1C]`): Formal Barrier `#39` — Universal Fixed-Level `L^q` Martingale-Jensen
Monotonicity & Strict Growth Obstruction (`∀ v_min, L ≥ 1, k, α_L ≥ 0, q ≥ 1`)**:
For EVERY `v_min : ℕ`, EVERY cylinder depth `L ≥ 1`, EVERY step `k : ℕ`, EVERY nonnegative fixed-level
weight `α : ZMod (3 ^ L) → ℝ`, and EVERY exponent `q ≥ 1`:
1. **Unconditional Monotonicity (`q ≥ 1`)**:
   `E[α(π_L x) * h_{L+k}(x)^q] ≤ E[α(π_L u) * h_{L+k+1}(u)^q]`;
2. **Unconditional Strict Growth (`q > 1`, `α > 0` on `3 ∤ z`)**:
   `E[α(π_L x) * h_{L+k}(x)^q] < E[α(π_L u) * h_{L+k+1}(u)^q]` STRICTLY!
   Consequently, NO fixed-level positive cylinder weight `α_L` can EVER contract the `L^q` (`q > 1`)
   moment of Tao's `3`-adic Syracuse density (`ρ_+(L, q) > 1` ALWAYS — Formal Barrier `#39`!). -/
theorem formal_barrier_thirty_nine_fixed_level_martingale_jensen_obstruction :
    -- (1) Universal fixed-level L^q martingale-Jensen monotonicity (∀ q ≥ 1, α ≥ 0):
    (∀ (v_min L k : ℕ), 1 ≤ L → ∀ (α : ZMod (3 ^ L) → ℝ), (∀ z, 0 ≤ α z) →
      ∀ (q : ℝ), 1 ≤ q →
        (3 ^ (L + k) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (L + k)), α (projModUp L k x) * (syrDensR v_min (L + k) x) ^ q ≤
        (3 ^ (L + k + 1) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ (L + k + 1)), α (projModUp L (k + 1) u) * (syrDensR v_min (L + k + 1) u) ^ q) ∧
    -- (2) Strict growth for EVERY q > 1 and EVERY α strictly positive on units 3 ∤ z:
    (∀ (v_min L k : ℕ), 1 ≤ L → ∀ (α : ZMod (3 ^ L) → ℝ),
      (∀ z, 0 ≤ α z) → (∀ z, z.val % 3 ≠ 0 → 0 < α z) →
      ∀ (q : ℝ), 1 < q →
        (3 ^ (L + k) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (L + k)), α (projModUp L k x) * (syrDensR v_min (L + k) x) ^ q <
        (3 ^ (L + k + 1) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ (L + k + 1)), α (projModUp L (k + 1) u) * (syrDensR v_min (L + k + 1) u) ^ q) := by
  have hfib_le : ∀ (v_min L k : ℕ) (α : ZMod (3 ^ L) → ℝ), (∀ z, 0 ≤ α z) → ∀ (q : ℝ), 1 ≤ q →
      ∀ x : ZMod (3 ^ (L + k)),
        α (projModUp L k x) * (syrDensR v_min (L + k) x) ^ q ≤
        (1 / 3 : ℝ) *
          (α (projModUp L (k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1)))) *
            (syrDensR v_min (L + k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1)))) ^ q +
          α (projModUp L (k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) *
            (syrDensR v_min (L + k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) ^ q +
          α (projModUp L (k + 1) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) *
            (syrDensR v_min (L + k + 1) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) ^ q) := by
    intro v_min L k α hα q hq x
    have hp0 : projModUp L (k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1))) = projModUp L k x := by
      simpa only [zero_mul, add_zero] using projModUp_lift_eq L k x 0
    have hp1 : projModUp L (k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) = projModUp L k x := by
      simpa only [one_mul] using projModUp_lift_eq L k x 1
    have hp2 : projModUp L (k + 1) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) = projModUp L k x :=
      projModUp_lift_eq L k x 2
    rw [hp0, hp1, hp2]
    have havg := congrFun (fiberAvgR_syrDensR v_min (L + k)) x
    unfold fiberAvgR at havg
    have hj := rpow_avg_three_le hq
      (syrDensR_nonneg v_min (L + k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1))))
      (syrDensR_nonneg v_min (L + k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))))
      (syrDensR_nonneg v_min (L + k + 1) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))))
    have havg' : syrDensR v_min (L + k) x =
        (syrDensR v_min (L + k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1))) +
          syrDensR v_min (L + k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) +
          syrDensR v_min (L + k + 1) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) / 3 := by
      linarith
    rw [havg']
    have hmul := mul_le_mul_of_nonneg_left hj (hα (projModUp L k x))
    linarith
  have hrewrite : ∀ (v_min L k : ℕ) (α : ZMod (3 ^ L) → ℝ) (q : ℝ),
      (3 ^ (L + k + 1) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ (L + k + 1)), α (projModUp L (k + 1) u) * (syrDensR v_min (L + k + 1) u) ^ q =
      (3 ^ (L + k) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (L + k)),
        (1 / 3 : ℝ) *
          (α (projModUp L (k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1)))) *
            (syrDensR v_min (L + k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1)))) ^ q +
          α (projModUp L (k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) *
            (syrDensR v_min (L + k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) ^ q +
          α (projModUp L (k + 1) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) *
            (syrDensR v_min (L + k + 1) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) ^ q) := by
    intro v_min L k α q
    rw [sum_fiber_decomp (L + k), ← Finset.mul_sum, ← mul_assoc, pow_succ (3 : ℝ) (L + k), mul_inv]
    ring
  constructor
  · intro v_min L k _ α hα q hq
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => hfib_le v_min L k α hα q hq x)
      (by positivity)
  · intro v_min L k hL α hα hα_pos q hq
    rw [hrewrite]
    -- Use 0 < shellL2R v_min (L + k) (Theorem 1.1) to produce a non-constant unit fiber x0!
    have hex_nc : ∃ x0 : ZMod (3 ^ (L + k)), x0.val % 3 ≠ 0 ∧
        ¬ (syrDensR v_min (L + k + 1) ((x0.val : ℕ) : ZMod (3 ^ (L + k + 1))) =
            syrDensR v_min (L + k + 1) (((x0.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) ∧
          syrDensR v_min (L + k + 1) (((x0.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) =
            syrDensR v_min (L + k + 1) (((x0.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) := by
      by_contra hall
      have hsh_pos : 0 < shellL2R v_min (L + k) :=
        (exact_all_odd_m_two_term_telescoped_l2_identity_and_supercritical_explosion.2.2.1 v_min (L + k) (by omega)).2
      have hsh_zero : shellL2R v_min (L + k) = 0 := by
        unfold shellL2R
        rw [sum_fiber_decomp (L + k)]
        have hzero : ∀ x : ZMod (3 ^ (L + k)),
            (syrDensR v_min (L + k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1))) -
              syrDensR v_min (L + k) (projMod (L + k) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1))))) ^ 2 +
            (syrDensR v_min (L + k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) -
              syrDensR v_min (L + k) (projMod (L + k) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))))) ^ 2 +
            (syrDensR v_min (L + k + 1) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) -
              syrDensR v_min (L + k) (projMod (L + k) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))))) ^ 2 = 0 := by
          intro x
          have hp0 : projMod (L + k) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1))) = x := by
            simpa only [zero_mul, add_zero] using projMod_lift (L + k) x 0
          have hp1 : projMod (L + k) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) = x := by
            simpa only [one_mul] using projMod_lift (L + k) x 1
          have hp2 : projMod (L + k) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) = x :=
            projMod_lift (L + k) x 2
          rw [hp0, hp1, hp2]
          by_cases hx0 : x.val % 3 = 0
          · have hmod : ∀ j : ℕ, (((x.val + j * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))).val % 3 = 0 := fun j => by
              rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)),
                Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))]; omega
            rw [syrDensR_zero_on_mul3 v_min (L + k + 1) (by omega) _ (by simpa using hmod 0),
              syrDensR_zero_on_mul3 v_min (L + k + 1) (by omega) _ (by simpa using hmod 1),
              syrDensR_zero_on_mul3 v_min (L + k + 1) (by omega) _ (hmod 2),
              syrDensR_zero_on_mul3 v_min (L + k) (by omega) x hx0]; norm_num
          · have hconst :
                syrDensR v_min (L + k + 1) ((x.val : ℕ) : ZMod (3 ^ (L + k + 1))) =
                  syrDensR v_min (L + k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) ∧
                syrDensR v_min (L + k + 1) (((x.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) =
                  syrDensR v_min (L + k + 1) (((x.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) := by
              by_contra hnc; exact hall ⟨x, hx0, hnc⟩
            have havg := congrFun (fiberAvgR_syrDensR v_min (L + k)) x
            unfold fiberAvgR at havg
            rcases hconst with ⟨h1, h2⟩
            nlinarith
        rw [Finset.sum_eq_zero (fun x _ => hzero x), mul_zero]
      linarith
    obtain ⟨x0, hx0_ne, hx0_nc⟩ := hex_nc
    have hα0 : 0 < α (projModUp L k x0) := hα_pos _ (by rw [projModUp_mod3_eq L k hL x0]; exact hx0_ne)
    have hstrict_x0 :
        α (projModUp L k x0) * (syrDensR v_min (L + k) x0) ^ q <
        (1 / 3 : ℝ) *
          (α (projModUp L (k + 1) ((x0.val : ℕ) : ZMod (3 ^ (L + k + 1)))) *
            (syrDensR v_min (L + k + 1) ((x0.val : ℕ) : ZMod (3 ^ (L + k + 1)))) ^ q +
          α (projModUp L (k + 1) (((x0.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) *
            (syrDensR v_min (L + k + 1) (((x0.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) ^ q +
          α (projModUp L (k + 1) (((x0.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) *
            (syrDensR v_min (L + k + 1) (((x0.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) ^ q) := by
      have hp0 : projModUp L (k + 1) ((x0.val : ℕ) : ZMod (3 ^ (L + k + 1))) = projModUp L k x0 := by
        simpa only [zero_mul, add_zero] using projModUp_lift_eq L k x0 0
      have hp1 : projModUp L (k + 1) (((x0.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) = projModUp L k x0 := by
        simpa only [one_mul] using projModUp_lift_eq L k x0 1
      have hp2 : projModUp L (k + 1) (((x0.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) = projModUp L k x0 :=
        projModUp_lift_eq L k x0 2
      rw [hp0, hp1, hp2]
      have havg := congrFun (fiberAvgR_syrDensR v_min (L + k)) x0
      unfold fiberAvgR at havg
      have hj := rpow_avg_three_lt hq
        (syrDensR_nonneg v_min (L + k + 1) ((x0.val : ℕ) : ZMod (3 ^ (L + k + 1))))
        (syrDensR_nonneg v_min (L + k + 1) (((x0.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))))
        (syrDensR_nonneg v_min (L + k + 1) (((x0.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))))
        hx0_nc
      have havg' : syrDensR v_min (L + k) x0 =
          (syrDensR v_min (L + k + 1) ((x0.val : ℕ) : ZMod (3 ^ (L + k + 1))) +
            syrDensR v_min (L + k + 1) (((x0.val + 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1)))) +
            syrDensR v_min (L + k + 1) (((x0.val + 2 * 3 ^ (L + k) : ℕ) : ZMod (3 ^ (L + k + 1))))) / 3 := by
        linarith
      rw [havg']
      have hmul := mul_lt_mul_of_pos_left hj hα0
      linarith
    exact mul_lt_mul_of_pos_left
      (Finset.sum_lt_sum (fun x _ => hfib_le v_min L k α hα q (le_of_lt hq) x)
        ⟨x0, Finset.mem_univ _, hstrict_x0⟩)
      (by positivity)

/-!
## Section 7: Unified Wave 24 Master Capstone
-/

/-- **Wave 24 Unified Master Capstone**:
Packages all 6 headline Phase 25 Pillar 1 breakthroughs (`[LP1A]` + `[LP1B]` + `[LP1C]` + `[LQ1]` + `[LR1]`):
1. All-odd-`m ≥ 3` `2`-term telescoped `L^2` transfer identity, exact `m = 3` positive `shellL2` cross-correlation
   identity (`∀ v_min, N ≥ 1`), & unconditional odd-`m ≥ 5` supercritical explosion `(m / 3)^N` (`5x + 1`: `(5/3)^N`);
2. Universal all-`v_min`, all-`N ≥ 1` exact Law of Total Covariance `shellL2R v_min N = 10/21 + (4/9) covWithin v_min N`
   & `1`-line Wall-1 reduction;
3. Universal all-`v_min` exact multi-level wavelet-martingale ANOVA (`shellL2R v_min N = 10/21 + (4/9) ∑ c_{k+2}`),
   exact `waveletVarY = (3/2) shellL2`, Cauchy-Schwarz bound, & sharpened prefix-sum Wall-1 reduction;
4. Exact level-`3` (`mod 27`) rational theorem (`SHIFT = TRUE = -2235/67963` with distinct `mod 9` splits and
   opposite `Cov_B` signs) & `V ≥ 2` brutal positive-covariance falsification (`+555/3577`, `shellL2 = 1950/3577 > 10/21`);
5. Exact all-`v_min` level-`2`, `q = 2` nonlinear Bellman fixed-point & sharp threshold `ρ_+(2, 2) = 9/7`;
6. Formal Barrier `#39`: universal fixed-level `L^q` martingale-Jensen monotonicity (`q ≥ 1`) & strict growth (`q > 1`). -/
theorem wall_one_positive_shell_crosscorr_wavelet_anova_nine_sevenths_and_barrier_thirty_nine_master :
    -- (1) Exact m = 3 positive shellL2 cross-correlation identity & odd-m ≥ 5 supercritical explosion:
    ((∀ (v_min N : ℕ), 1 ≤ N →
        shellL2R v_min N =
          (4 / 9 : ℝ) * (((2 * 3 ^ (N - 1) : ℕ) : ℝ)⁻¹ *
            ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 ≠ 0),
              syrDensR v_min (N + 1) (2 * branchEmb3 v_min N 0 x) * syrDensR v_min N x) ∧
        0 < shellL2R v_min N) ∧
      (∀ {m : ℕ} [NeZero m], 5 ≤ m → m % 2 = 1 → ∀ (v_min N : ℕ),
        ((m : ℝ) / 3) ^ N ≤ ((m ^ N : ℕ) : ℝ)⁻¹ * ∑ u : ZMod (m ^ N), mSyrDens m v_min N u ^ 2)) ∧
    -- (2) Universal exact Law of Total Covariance & multi-level wavelet-martingale ANOVA (∀ v_min, N ≥ 1):
    ((∀ (v_min N : ℕ), 1 ≤ N →
        covB v_min N = covBetween v_min N + covWithin v_min N ∧
        covWithin v_min N = ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1) ∧
        shellL2R v_min N = (10 / 21 : ℝ) + (4 / 9 : ℝ) * ∑ k ∈ Finset.range (N - 1), waveletCrossCov v_min (k + 1)) ∧
      (∀ (v_min k : ℕ), 1 ≤ k →
        waveletVarY v_min k = (3 / 2 : ℝ) * shellL2R v_min k ∧
        waveletCrossCov v_min k ^ 2 ≤ waveletVarX v_min k * ((3 / 2 : ℝ) * shellL2R v_min k))) ∧
    -- (3) Exact mod-27 SHIFT = TRUE coincidence vs V ≥ 2 positive-covariance falsification:
    (shellL2R 0 2 = 31370 / 67963 ∧ shellL2R 1 2 = 31370 / 67963 ∧
      covB 0 2 > 0 ∧ covB 1 2 < 0 ∧
      waveletCrossCovStratum 0 1 1 ≠ waveletCrossCovStratum 1 1 1 ∧
      shellL2R 2 2 = 1950 / 3577 ∧ (10 / 21 : ℝ) < shellL2R 2 2 ∧ 0 < covWithin 2 2 ∧ 0 < covB 2 2) ∧
    -- (4) Exact all-v_min L = 2, q = 2 Bellman ρ_+(2, 2) = 9/7 threshold:
    ((∀ (v_min : ℕ) (u : ZMod (3 ^ 2)),
        bellmanL2Q2 v_min (9 / 7) (fun z => syrDensR v_min 2 z ^ 2) u = syrDensR v_min 2 u ^ 2) ∧
      (∀ (v_min : ℕ) (ρ : ℝ), 0 < ρ → ρ < 9 / 7 →
        ∀ (y : ZMod (3 ^ 2) → ℝ),
          (∀ z : ZMod (3 ^ 2), 0 ≤ y z) →
          (∀ u : ZMod (3 ^ 2), u.val % 3 ≠ 0 → 0 < y u) →
          (∀ u : ZMod (3 ^ 2), u.val % 3 ≠ 0 → bellmanL2Q2 v_min ρ y u ≤ y u) →
          False)) ∧
    -- (5) Formal Barrier #39: Universal fixed-level L^q (q > 1) strict growth obstruction:
    (∀ (v_min L k : ℕ), 1 ≤ L → ∀ (α : ZMod (3 ^ L) → ℝ),
      (∀ z, 0 ≤ α z) → (∀ z, z.val % 3 ≠ 0 → 0 < α z) →
      ∀ (q : ℝ), 1 < q →
        (3 ^ (L + k) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (L + k)), α (projModUp L k x) * (syrDensR v_min (L + k) x) ^ q <
        (3 ^ (L + k + 1) : ℝ)⁻¹ * ∑ u : ZMod (3 ^ (L + k + 1)), α (projModUp L (k + 1) u) * (syrDensR v_min (L + k + 1) u) ^ q) := by
  have h1 := exact_all_odd_m_two_term_telescoped_l2_identity_and_supercritical_explosion
  have h2 := exact_all_vmin_law_of_total_covariance_ten_twenty_firsts_and_wall_one_reduction
  have h3 := exact_all_vmin_wavelet_martingale_anova_and_shell_l2_series
  have h4 := exact_level_three_rational_anova_shift_true_degeneracy_and_v_ge_two_falsification
  have h5 := exact_all_vmin_level_two_q_two_bellman_nine_sevenths_threshold
  have h6 := formal_barrier_thirty_nine_fixed_level_martingale_jensen_obstruction
  exact ⟨⟨h1.2.2.1, h1.2.2.2⟩,
    ⟨fun v_min N hN => ⟨(h2.2.1 v_min N hN).1, (h3.2.1 v_min N hN).1, (h3.2.1 v_min N hN).2⟩,
      fun v_min k hk => ⟨(h3.2.2.2.1 v_min k hk).1, (h3.2.2.2.1 v_min k hk).2.2⟩⟩,
    ⟨h4.1.2.2.2.2.1, h4.2.1.2.2.2.2.1, h4.1.2.2.2.2.2.2, h4.2.1.2.2.2.2.2.2.1,
      h4.2.1.2.2.2.2.2.2.2.2, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1,
      h4.2.2.2.2.2.2.2.2.2⟩,
    ⟨h5.2.1, h5.2.2.2⟩, h6.2⟩

end WallOnePositiveShellCrossCorrelationTotalCovarianceAndBellmanBarrier39

end
