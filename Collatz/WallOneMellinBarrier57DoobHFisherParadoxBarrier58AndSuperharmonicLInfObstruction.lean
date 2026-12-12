module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 Milestone Wave 33: Multiplicative Mellin Conductor-Shell Parseval & Formal
# Barrier `#57` (`[ML3A]`), Doob `h`-Transform Data Processing & Pure-Wavelet Self-Destructing
# Fisher Paradox Formal Barrier `#58` (`[MM3B]` + `[MN3B]`), `5x + 1` Hull–Dobell `O(25^{-L})`
# Analogue, Superharmonic `L^∞` Barrier `#52(q = ∞)` (`[MN3A]`), & Exact `f`-Divergence Hierarchy (`[ML3B]`)

100% pure deep Wall-1 spectral, harmonic, and information-theoretic operator theory (ZERO `ℂ`,
ZERO measure-theoretic imports, ZERO `Collatz/` deps, ZERO finite tables, targeted non-deprecated
pure Mathlib):

1. **Section 1 (`[ML3A / ML1]` Multiplicative Mellin Transform on `U_3(L) = ⟨2⟩`, Exact
   Conductor-Shell Parseval, & FORMAL BARRIER `#57`)**:
   - Proves unconditionally via elementary `3`-adic lifting-the-exponent that `t ↦ (2 ^ t : ZMod (3 ^ L))`
     is an exact bijection `Fin (2 * 3 ^ (L - 1)) ≃ unitSet3 L` for ALL `L ≥ 1`;
   - Defines pure-`ℝ` Mellin coefficients `(mCos, mSin, mMagSq)` on `U_3(L) = ⟨2⟩` and proves:
     * Exact Mellin Parseval `∑_{m < N_L} mMagSq L f m = (2 / 3) * meanSq3 L f` (`S_0`-vanishing `f`);
     * Exact Conductor-Shell Parseval `∑_{m < N_L, 3 ∤ m} mMagSq L (hP3 v_min p L) m = (2 / 3) * shellL2P3 v_min p (L - 1)`
       for ALL `v_min, p ∈ (0, 1), L ≥ 2`;
     * **FORMAL BARRIER `#57` (Part 1 — Unitary `L^2` Isometry)**: unweighted Mellin operator ratio equals
       physical `L^2` ratio identically;
     * **FORMAL BARRIER `#57` (Part 2 — Exact Closed-Form Preconditioned `√3` Spike on `χ_1 ∈ V_L`)**:
       proves `meanSqUnit (L + 1) ((I - q U_2)(stepOp3 p L f)) = 3 * p ^ 2 * meanSqUnit L f` identically
       for ALL `S_0`-vanishing `f`, and on the single primitive character `χ_1(2^t) = cos(2 π t / N_L) ∈ V_L`
       (`S_0`-vanishing AND `avgFiber3 (L - 1) χ_1 = 0`), proves the EXACT closed-form identity
       `meanSqUnit (L + 1) ((I - q U_2)(stepOp3 p L (chi1 L))) / meanSqUnit L ((I - q U_2)(chi1 L))
         = 3 * p ^ 2 / (p ^ 2 + 4 * (1 - p) * Real.sin (Real.pi / (2 * 3 ^ (L - 1))) ^ 2) → 3`
       (norm `→ √3`!) for **EVERY `p ∈ (0, 1)`**!

2. **Section 2 (`[MM3B / MN3B]` FORMAL BARRIER `#58` — Exact Doob `h`-Transform Markov Data
   Processing `‖ℱ_L‖_2^2 ≤ 1`, Exact `O(9^{-L})` Pure-Wavelet `(4y + 1)`-Cycle Witness, &
   THE SELF-DESTRUCTING FISHER PARADOX)**:
   - Proves exact strict positivity `0 < hP3 v_min p L y` on ALL `y ∈ unitSet3 L` (`∀ L ≥ 1, p ∈ (0, 1)`),
     exact mass conservation `mean hP3 = 1`, and exact Doob `h`-transform Markov Data Processing
     `E_{h_{L+1}}[(doobK v_min p L g)^2] ≤ E_{h_L}[g^2]` (equivalently `meanSq3 (L + 1) (fisherOp v) ≤ meanSq3 L v`,
     escaping EVERY `> 1` barrier `#50–#57`!);
   - Proves via `3`-adic LTE that `n ↦ t4Iter3 L n 0` is an exact full cycle `Fin (3 ^ L) ≃ ZMod (3 ^ L)`
     whose `3^(L - 1)`-shifts traverse EVERY `3`-fiber identically;
   - Constructs the exact fiber-zero pair `gStar L (y_n) = cos(2 π n / 3^L)`, `sStar L (y_n) = sin(2 π n / 3^L)`
     (`∈ W_L^{(1)}`, `gStar^2 + sStar^2 ≡ 1`), proving unconditional `O(9^{-L})` spectral-gap collapse
     `∃ φ ∈ {gStar L, sStar L}, 1 / 2 ≤ E_{h_L}[φ^2] ∧ 1 - E_{h_{L+1}}[(K_L φ)^2] / E_{h_L}[φ^2] ≤ C_p * 9^{-L}`;
   - **THE SELF-DESTRUCTING FISHER PARADOX (`W_L^{(3)}`)**: projecting `φ` onto exact `h_L`-orthogonal
     wavelets `φ_proj = φ - μ_φ ∈ W_L^{(3)}` satisfies the exact Cauchy–Schwarz bound `E_{h_L}[μ_φ^2] ≤ fisherDiv3 v_min p L`
     AND the exact Dirichlet parallelogram bound `Dir(φ_proj) ≤ 2 Dir(φ) + 2 I_L`, forcing
     `1 - E_{h_{L+1}}[(K_L φ_proj)^2] / E_{h_L}[φ_proj^2] ≤ (2 * C_p * 9^{-L} + 2 * I_L) / (1 / 2 - I_L)`
     whenever `I_L < 1 / 2` (so ANY proof that `I_L → 0` destroys any uniform `1`-step Fisher gap!).

3. **Section 3 (`5x + 1` Hull–Dobell `(16 w + 3)`-Cycle `O(25^{-L})` Analogue `[MN3B]`,
   Superharmonic `L^∞` Barrier `#52(q = ∞)` `[MN3A]`, & Exact `f`-Divergence Hierarchy `[ML3B]`)**:
   - Proves `t16Map5 L x = 16 x + 3` is an exact full single cycle `Fin (5 ^ L) ≃ ZMod (5 ^ L)` whose
     `5^(L - 1)`-shifts traverse every `5`-fiber, yielding fiber-zero `(g5Star, s5Star)` with exact
     `O(25^{-L})` shift variance;
   - Proves the `2`-line Superharmonic `L^∞` Barrier `#52(q = ∞)`: `tMod3 p k v ≤ phiInf3 p k v`, exact
     unit-mass conservation `∑_{U_3(k)} tMod3 p k v = ∑_{U_3(k)} v`, NO sub-unit `L^∞` eigen-majorant
     `∀ λ < 1` (and strict `> ∑ v` on nonconstant `3`-fibers), plus exact `γ = 0` witnesses `> 119/100`
     and `> 142/100`;
   - Proves the exact universal `f`-divergence sandwich `hellingerDiv3 ≤ fwdKLDiv3 ≤ fisherDiv3` (`∀ L ≥ 1, v_min, p ∈ (0, 1)`)
     AND exact `L^∞`-bounded log-Sobolev equivalence `shellL2 / (4 M_hi) ≤ Hel ≤ fwdKL ≤ Fisher ≤ shellL2 / m_lo`!

4. **Section 4 (Unified Phase 25 Pillar 1 Milestone Wave 33 Master Capstone)**.
-/

@[expose] public section

namespace WallOneMellinBarrier57DoobHFisherParadoxBarrier58AndSuperharmonicLInfObstruction

open scoped BigOperators

/-!
## Section 0: Self-Contained `3`-Adic / `5`-Adic Transfer Core, LTE Full-Cycle Engines, & Pure-`ℝ` Trig Sum
-/

/-- Exact `3`-adic projection `ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N)`. -/
def projMod3 (N : ℕ) : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ N)) (ZMod (3 ^ N))

/-- Exact inverse of `2` in `ZMod (3 ^ N)`: `(3 ^ N + 1) / 2`. -/
def inv2Three (N : ℕ) : ZMod (3 ^ N) := (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N))

/-- The affine `T_4` map `x ↦ 4 x + 1` on `ZMod (3 ^ N)`. -/
def t4Map3 (N : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) := 4 * x + 1

/-- The `n`-th iterate `T_4^[n]` on `ZMod (3 ^ N)`. -/
def t4Iter3 (N n : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ N) := (t4Map3 N)^[n] x

/-- The unit group `U_3(N) = {u ∈ ZMod (3 ^ N) | u.val % 3 ≠ 0}`. -/
def unitSet3 (N : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun u : ZMod (3 ^ N) => u.val % 3 ≠ 0)

/-- Exact `q`-deformed `T_4`-resolvent `(I - q^2 T_4)^{-1} f` on `ZMod (3 ^ N)`. -/
noncomputable def resolventP3 (q : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ)
    (x : ZMod (3 ^ N)) : ℝ :=
  (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
    ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f (t4Iter3 N r x)

/-- Exact `p`-deformed active-branch embedding `x ↦ 2^{-v_min} (3 x + 1)` on `ZMod (3 ^ (N + 1))`. -/
def branchEmbThree (v_min N : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  (inv2Three (N + 1)) ^ v_min * (((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))

/-- Exact `p`-deformed `2`-branch Syracuse lift `liftEP3 v_min p N U` from `ZMod (3 ^ N)` to `ZMod (3 ^ (N + 1))`. -/
noncomputable def liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ) (U : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 * p) * U ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 * p * (1 - p)) *
      U ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- General `v_min` `1`-step signed transfer operator `liftEP3 v_min p N ∘ resolventP3 (1 - p) N`. -/
noncomputable def stepOp3V (v_min : ℕ) (p : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    ZMod (3 ^ (N + 1)) → ℝ :=
  liftEP3 v_min p N (resolventP3 (1 - p) N f)

/-- Exact `p`-deformed `3`-adic Syracuse density tower `hP3 v_min p N` on `ZMod (3 ^ N)`. -/
noncomputable def hP3 (v_min : ℕ) (p : ℝ) : (N : ℕ) → ZMod (3 ^ N) → ℝ
  | 0, _ => 1
  | N + 1, y => stepOp3V v_min p N (hP3 v_min p N) y

/-- Exact `3`-fiber arithmetic average `avgFiber3 N f x`. -/
noncomputable def avgFiber3 (N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3, f (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))

/-- Exact level-`k` wavelet increment `deltaYP3 v_min p k = hP3 (k + 1) - hP3 k ∘ projMod3 k`. -/
noncomputable def deltaYP3 (v_min : ℕ) (p : ℝ) (k : ℕ) (y : ZMod (3 ^ (k + 1))) : ℝ :=
  hP3 v_min p (k + 1) y - hP3 v_min p k (projMod3 k y)

/-- Exact level-`k` `p`-deformed shell `L^2` energy `shellL2P3 v_min p k`. -/
noncomputable def shellL2P3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k x ^ 2

/-- Uniform `L^2` mean square `E_{ZMod (3 ^ N)}[f^2]`. -/
noncomputable def meanSq3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x ^ 2

/-- Unit-group `L^2` mean square `E_{U_3(N)}[f^2] = (2 * 3^(N - 1))⁻¹ ∑_{u ∈ U_3(N)} f(u)^2`. -/
noncomputable def meanSqUnit (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ((2 * 3 ^ (N - 1) : ℝ)⁻¹) * ∑ u ∈ unitSet3 N, f u ^ 2

/-! ### Elementary Arithmetic, `3`-Adic & `5`-Adic Lifting-the-Exponent Full-Cycle Engines -/

private lemma three_pow_odd (N : ℕ) : 3 ^ N % 2 = 1 := by
  induction N with
  | zero => decide
  | succ N ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_mul_inv2Three (N : ℕ) : (2 : ZMod (3 ^ N)) * inv2Three N = 1 := by
  unfold inv2Three
  have hodd := three_pow_odd N
  have h2 : 2 * ((3 ^ N + 1) / 2) = 3 ^ N + 1 := by omega
  calc (2 : ZMod (3 ^ N)) * (((3 ^ N + 1) / 2 : ℕ) : ZMod (3 ^ N))
      = ((2 * ((3 ^ N + 1) / 2) : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
    _ = ((3 ^ N + 1 : ℕ) : ZMod (3 ^ N)) := by rw [h2]
    _ = ((3 ^ N : ℕ) : ZMod (3 ^ N)) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    _ = 1 := by rw [ZMod.natCast_self, zero_add]

private lemma isUnit_two_zmod3 (N : ℕ) : IsUnit (2 : ZMod (3 ^ N)) :=
  ⟨⟨2, inv2Three N, two_mul_inv2Three N, by rw [mul_comm]; exact two_mul_inv2Three N⟩, rfl⟩

private lemma two_pow_mod3_ne_zero (m : ℕ) : (2 ^ m) % 3 ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, Nat.mul_mod]; omega

private lemma four_pow_mod3 (n : ℕ) : 4 ^ n % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma sixteen_pow_mod5 (n : ℕ) : 16 ^ n % 5 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Elementary `3`-adic LTE: `4 ^ (3 ^ k) = 1 + a * 3 ^ (k + 1)` with `a % 3 ≠ 0`. -/
private lemma four_pow_three_pow_lte (k : ℕ) :
    ∃ a : ℕ, 4 ^ (3 ^ k) = 1 + a * 3 ^ (k + 1) ∧ a % 3 ≠ 0 := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨a, ha, hamod⟩
    refine ⟨a + a ^ 2 * 3 ^ (k + 1) + a ^ 3 * 3 ^ (2 * k + 1), ?_, ?_⟩
    · have hexp : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
      rw [hexp, ha]
      have h1 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
      have h2 : (3 ^ (k + 1)) ^ 2 = 3 ^ (k + 1) * 3 ^ (k + 1) := sq _
      have h3 : (3 ^ (k + 1)) ^ 3 = 3 ^ (2 * k + 1) * 3 ^ (k + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc (1 + a * 3 ^ (k + 1)) ^ 3
          = 1 + a * (3 * 3 ^ (k + 1)) + a ^ 2 * 3 ^ (k + 1) * (3 * 3 ^ (k + 1)) +
              a ^ 3 * (3 ^ (k + 1)) ^ 3 := by ring
        _ = 1 + a * 3 ^ (k + 2) + a ^ 2 * 3 ^ (k + 1) * 3 ^ (k + 2) +
              a ^ 3 * (3 ^ (2 * k + 1) * 3 ^ (k + 2)) := by rw [← h1, h3]
        _ = 1 + (a + a ^ 2 * 3 ^ (k + 1) + a ^ 3 * 3 ^ (2 * k + 1)) * 3 ^ (k + 2) := by ring
    · have hd1 : 3 ^ (k + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
      have hd2 : 3 ^ (2 * k + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
      have h1 : (a + a ^ 2 * 3 ^ (k + 1) + a ^ 3 * 3 ^ (2 * k + 1)) % 3 = a % 3 := by
        rw [Nat.add_mod, Nat.add_mod a, Nat.mul_mod (a ^ 2), hd1, Nat.mul_mod (a ^ 3), hd2]; simp
      rw [h1]; exact hamod

/-- Elementary `5`-adic LTE: `16 ^ (5 ^ k) = 1 + a * 5 ^ (k + 1)` with `a % 5 ≠ 0`. -/
private lemma sixteen_pow_five_pow_lte (k : ℕ) :
    ∃ a : ℕ, 16 ^ (5 ^ k) = 1 + a * 5 ^ (k + 1) ∧ a % 5 ≠ 0 := by
  induction k with
  | zero => exact ⟨3, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨a, ha, hamod⟩
    refine ⟨a + 2 * a ^ 2 * 5 ^ (k + 1) + 2 * a ^ 3 * 5 ^ (2 * k + 2) +
        a ^ 4 * 5 ^ (3 * k + 3) + a ^ 5 * 5 ^ (4 * k + 3), ?_, ?_⟩
    · have hexp : 16 ^ (5 ^ (k + 1)) = (16 ^ (5 ^ k)) ^ 5 := by rw [pow_succ, pow_mul]
      rw [hexp, ha]
      have h1 : 5 ^ (k + 2) = 5 * 5 ^ (k + 1) := pow_succ' 5 (k + 1)
      have h3 : (5 ^ (k + 1)) ^ 3 = 5 ^ (2 * k + 1) * 5 ^ (k + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h4 : (5 ^ (k + 1)) ^ 4 = 5 ^ (3 * k + 2) * 5 ^ (k + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h5 : (5 ^ (k + 1)) ^ 5 = 5 ^ (4 * k + 3) * 5 ^ (k + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have h2k : 5 ^ (2 * k + 2) = 5 * 5 ^ (2 * k + 1) := pow_succ' 5 (2 * k + 1)
      have h3k : 5 ^ (3 * k + 3) = 5 * 5 ^ (3 * k + 2) := pow_succ' 5 (3 * k + 2)
      calc (1 + a * 5 ^ (k + 1)) ^ 5
          = 1 + a * (5 * 5 ^ (k + 1)) + 2 * a ^ 2 * 5 ^ (k + 1) * (5 * 5 ^ (k + 1)) +
              2 * a ^ 3 * 5 * (5 ^ (k + 1)) ^ 3 + a ^ 4 * 5 * (5 ^ (k + 1)) ^ 4 +
              a ^ 5 * (5 ^ (k + 1)) ^ 5 := by ring
        _ = 1 + a * 5 ^ (k + 2) + 2 * a ^ 2 * 5 ^ (k + 1) * 5 ^ (k + 2) +
              2 * a ^ 3 * (5 * 5 ^ (2 * k + 1)) * 5 ^ (k + 2) +
              a ^ 4 * (5 * 5 ^ (3 * k + 2)) * 5 ^ (k + 2) +
              a ^ 5 * 5 ^ (4 * k + 3) * 5 ^ (k + 2) := by rw [← h1, h3, h4, h5]; ring
        _ = 1 + (a + 2 * a ^ 2 * 5 ^ (k + 1) + 2 * a ^ 3 * 5 ^ (2 * k + 2) +
              a ^ 4 * 5 ^ (3 * k + 3) + a ^ 5 * 5 ^ (4 * k + 3)) * 5 ^ (k + 2) := by
                rw [h2k, h3k]; ring
    · have hd1 : 5 ^ (k + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (by omega))
      have hd2 : 5 ^ (2 * k + 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (by omega))
      have hd3 : 5 ^ (3 * k + 3) % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (by omega))
      have hd4 : 5 ^ (4 * k + 3) % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (by omega))
      have h1 : (a + 2 * a ^ 2 * 5 ^ (k + 1) + 2 * a ^ 3 * 5 ^ (2 * k + 2) +
          a ^ 4 * 5 ^ (3 * k + 3) + a ^ 5 * 5 ^ (4 * k + 3)) % 5 = a % 5 := by
        rw [Nat.add_mod, Nat.add_mod _ (a ^ 4 * _), Nat.add_mod _ (2 * a ^ 3 * _), Nat.add_mod a,
          Nat.mul_mod (2 * a ^ 2), hd1, Nat.mul_mod (2 * a ^ 3), hd2,
          Nat.mul_mod (a ^ 4), hd3, Nat.mul_mod (a ^ 5), hd4]; simp
      rw [h1]; exact hamod

/-- Any proper divisor `d < 2 * 3 ^ k` of `2 * 3 ^ k` divides either `3 ^ k` or `2 * 3 ^ (k - 1)`. -/
private lemma proper_dvd_two_mul_three_pow {k d : ℕ} (hdvd : d ∣ 2 * 3 ^ k) (hlt : d < 2 * 3 ^ k) :
    d ∣ 3 ^ k ∨ (1 ≤ k ∧ d ∣ 2 * 3 ^ (k - 1)) := by
  by_cases h2 : 2 ∣ d
  · rcases h2 with ⟨m, rfl⟩
    have hm_dvd : m ∣ 3 ^ k := by
      rcases hdvd with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have : 2 * (m * c) = 2 * 3 ^ k := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this.symm
    have hm_lt : m < 3 ^ k := by omega
    rcases (Nat.dvd_prime_pow Nat.prime_three).mp hm_dvd with ⟨j, hj_le, rfl⟩
    have hj_lt : j < k := by
      by_contra hge
      have hje : j = k := by omega
      subst hje; omega
    right; refine ⟨by omega, ?_⟩
    exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega))
  · left
    have hcop : Nat.Coprime d 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- Exact multiplicative order of `2` mod `3 ^ L` (`L ≥ 1`) is `2 * 3 ^ (L - 1)`:
`2 ^ t ≡ 1 (mod 3 ^ L) ↔ (2 * 3 ^ (L - 1)) ∣ t`. -/
private lemma two_pow_mod_three_pow_eq_one_iff (L : ℕ) (hL : 1 ≤ L) (t : ℕ) :
    2 ^ t % 3 ^ L = 1 ↔ 2 * 3 ^ (L - 1) ∣ t := by
  set N := 2 * 3 ^ (L - 1)
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have h1_lt : 1 < 3 ^ L := by
    have : 3 ^ 1 ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hL; omega
  have hN_eq1 : 2 ^ N % 3 ^ L = 1 := by
    rcases four_pow_three_pow_lte (L - 1) with ⟨a, ha, _⟩
    have h2N : 2 ^ N = 4 ^ (3 ^ (L - 1)) := by
      dsimp only [N]; rw [pow_mul]; norm_num
    have hL_eq : (L - 1) + 1 = L := by omega
    rw [h2N, ha, hL_eq, mul_comm a (3 ^ L), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1_lt]
  constructor
  · intro hmod
    set d := Nat.gcd t N
    have hd_dvd_t : d ∣ t := Nat.gcd_dvd_left t N
    have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right t N
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right t hN_pos
    -- Prove 2 ^ d ≡ 1 (mod 3 ^ L) using minimal positive residue of multiples of t mod N
    have h2d_eq1 : 2 ^ d % 3 ^ L = 1 := by
      -- Since (2 : ZMod (3^L)) is a unit, 2^t = 1 and 2^N = 1 ⇒ 2^(gcd t N) = 1!
      have hpow_z : ∀ m : ℕ, 2 ^ m % 3 ^ L = 1 → (2 : ZMod (3 ^ L)) ^ m = 1 := fun m hm => by
        apply ZMod.val_injective (3 ^ L)
        have hcast : (2 : ZMod (3 ^ L)) ^ m = ((2 ^ m : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
        have h1v : (1 : ZMod (3 ^ L)).val = 1 := by
          have e : (1 : ZMod (3 ^ L)) = ((1 : ℕ) : ZMod (3 ^ L)) := by norm_num
          rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]
        rw [hcast, ZMod.val_natCast, hm, h1v]
      have hzt : (2 : ZMod (3 ^ L)) ^ t = 1 := hpow_z t hmod
      have hzN : (2 : ZMod (3 ^ L)) ^ N = 1 := hpow_z N hN_eq1
      have hzd : (2 : ZMod (3 ^ L)) ^ d = 1 := by
        have hbez := Nat.gcd_eq_gcd_ab t N
        set a := Nat.gcdA t N
        set b := Nat.gcdB t N
        have h2u : IsUnit (2 : ZMod (3 ^ L)) := isUnit_two_zmod3 L
        rcases h2u with ⟨u, hu⟩
        have hgt : u ^ t = 1 := Units.ext (by simp [hu, hzt])
        have hgN : u ^ N = 1 := Units.ext (by simp [hu, hzN])
        have hgd_z : u ^ (d : ℤ) = 1 := by
          have hcast : (d : ℤ) = (t : ℤ) * a + (N : ℤ) * b := hbez
          rw [hcast, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hgt, hgN,
            one_zpow, one_zpow, one_mul]
        have hgd : u ^ d = 1 := by rwa [zpow_natCast] at hgd_z
        have := congrArg Units.val hgd
        simpa [hu] using this
      have hv := congrArg ZMod.val hzd
      have hcast : (2 : ZMod (3 ^ L)) ^ d = ((2 ^ d : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
      have h1v : (1 : ZMod (3 ^ L)).val = 1 := by
        have e : (1 : ZMod (3 ^ L)) = ((1 : ℕ) : ZMod (3 ^ L)) := by norm_num
        rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]
      rwa [hcast, ZMod.val_natCast, h1v] at hv
    -- Show d = N by ruling out proper divisors
    have hd_eq_N : d = N := by
      by_contra hne
      have hd_le : d ≤ N := Nat.le_of_dvd hN_pos hd_dvd_N
      have hd_lt : d < N := lt_of_le_of_ne hd_le hne
      rcases proper_dvd_two_mul_three_pow hd_dvd_N hd_lt with hd3 | ⟨hL2, hd23⟩
      · -- d ∣ 3^(L-1) ⇒ 2^(3^(L-1)) % 3^L = 1 ⇒ 2^(3^(L-1)) % 3 = 1, contradicting odd exponent!
        rcases hd3 with ⟨c, hc⟩
        have hpow1 : 2 ^ (3 ^ (L - 1)) % 3 ^ L = 1 := by
          rw [hc, pow_mul, Nat.pow_mod, h2d_eq1, one_pow, Nat.mod_eq_of_lt h1_lt]
        have hmod3 : 2 ^ (3 ^ (L - 1)) % 3 = 1 := by
          have := congrArg (· % 3) hpow1
          rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at this
        have hodd : 3 ^ (L - 1) % 2 = 1 := three_pow_odd (L - 1)
        have h2odd : ∀ m : ℕ, m % 2 = 1 → 2 ^ m % 3 = 2 := fun m hm => by
          have : m = 2 * (m / 2) + 1 := by omega
          rw [this, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_mod, four_pow_mod3]
        have := h2odd (3 ^ (L - 1)) hodd; omega
      · -- L ≥ 2 and d ∣ 2 * 3^(L-2) ⇒ 4^(3^(L-2)) % 3^L = 1, contradicting LTE!
        rcases hd23 with ⟨c, hc⟩
        have hpow1 : 2 ^ (2 * 3 ^ (L - 1 - 1)) % 3 ^ L = 1 := by
          rw [hc, pow_mul, Nat.pow_mod, h2d_eq1, one_pow, Nat.mod_eq_of_lt h1_lt]
        rcases four_pow_three_pow_lte (L - 2) with ⟨a, ha, hamod⟩
        have h4eq : 2 ^ (2 * 3 ^ (L - 1 - 1)) = 4 ^ (3 ^ (L - 2)) := by
          rw [show L - 1 - 1 = L - 2 by omega, pow_mul]; norm_num
        rw [h4eq, ha] at hpow1
        have hL_eq : 3 ^ L = 3 * 3 ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ' 3 (L - 1)]
        have hLm1 : (L - 2) + 1 = L - 1 := by omega
        rw [hLm1] at hpow1
        have hdvd_a : 3 ^ L ∣ a * 3 ^ (L - 1) := by
          have hsub : (1 + a * 3 ^ (L - 1)) % 3 ^ L = 1 % 3 ^ L := by rwa [Nat.mod_eq_of_lt h1_lt]
          have hdvd_sub : 3 ^ L ∣ (1 + a * 3 ^ (L - 1)) - 1 := by
            have := Nat.div_add_mod (1 + a * 3 ^ (L - 1)) (3 ^ L)
            refine ⟨(1 + a * 3 ^ (L - 1)) / 3 ^ L, ?_⟩; omega
          simpa only [Nat.add_sub_cancel_left] using hdvd_sub
        rw [hL_eq, mul_comm a] at hdvd_a
        have h3a : 3 ∣ a := (mul_dvd_mul_iff_left (by positivity : 3 ^ (L - 1) ≠ 0)).mp
          (by rwa [mul_comm (3 ^ (L - 1)) 3])
        exact hamod (Nat.mod_eq_zero_of_dvd h3a)
    rw [← hd_eq_N]; exact hd_dvd_t
  · rintro ⟨c, rfl⟩
    rw [pow_mul, Nat.pow_mod, hN_eq1, one_pow, Nat.mod_eq_of_lt h1_lt]

private lemma card_unitSet3 (L : ℕ) (hL : 1 ≤ L) :
    (unitSet3 L).card = 2 * 3 ^ (L - 1) := by
  have h3s : 3 ^ L = 3 * 3 ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ' 3 (L - 1)]
  have hcomp : (Finset.univ.filter (fun u : ZMod (3 ^ L) => u.val % 3 = 0)).card = 3 ^ (L - 1) := by
    have hbij : Finset.univ.filter (fun u : ZMod (3 ^ L) => u.val % 3 = 0) =
        (Finset.range (3 ^ (L - 1))).image (fun k => ((3 * k : ℕ) : ZMod (3 ^ L))) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hu0
        refine ⟨u.val / 3, ?_, ?_⟩
        · have := u.val_lt; omega
        · apply ZMod.val_injective (3 ^ L)
          rw [ZMod.val_natCast, show 3 * (u.val / 3) = u.val by omega, Nat.mod_eq_of_lt u.val_lt]
      · rintro ⟨k, hk, rfl⟩
        have h3k_lt : 3 * k < 3 ^ L := by omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt h3k_lt]; omega
    rw [hbij, Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (3 ^ L))))
    (p := fun u : ZMod (3 ^ L) => u.val % 3 = 0)
  rw [Finset.card_univ, ZMod.card, hcomp] at htot
  change (Finset.univ.filter (fun u : ZMod (3 ^ L) => ¬ u.val % 3 = 0)).card = 2 * 3 ^ (L - 1)
  omega

/-- Exact bijection `t ↦ (2 ^ t : ZMod (3 ^ L))` from `Finset.range (2 * 3 ^ (L - 1))` onto `unitSet3 L`. -/
private lemma two_pow_image_eq_unitSet3 (L : ℕ) (hL : 1 ≤ L) :
    (Finset.range (2 * 3 ^ (L - 1))).image (fun t => (2 : ZMod (3 ^ L)) ^ t) = unitSet3 L ∧
    Set.InjOn (fun t : ℕ => (2 : ZMod (3 ^ L)) ^ t) (Finset.range (2 * 3 ^ (L - 1))) := by
  have hinj : Set.InjOn (fun t : ℕ => (2 : ZMod (3 ^ L)) ^ t) (Finset.range (2 * 3 ^ (L - 1))) := by
    have hstep : ∀ a b : ℕ, a < 2 * 3 ^ (L - 1) → b < 2 * 3 ^ (L - 1) → a ≤ b →
        (2 : ZMod (3 ^ L)) ^ a = (2 : ZMod (3 ^ L)) ^ b → a = b := by
      intro a b ha hb hle hab
      have hdiff : (2 : ZMod (3 ^ L)) ^ (b - a) = 1 := by
        have h2a : IsUnit ((2 : ZMod (3 ^ L)) ^ a) := (isUnit_two_zmod3 L).pow a
        apply h2a.mul_left_cancel
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]; exact hab.symm
      have h1_lt : 1 < 3 ^ L := by
        have : 3 ^ 1 ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hL; omega
      have hmod : 2 ^ (b - a) % 3 ^ L = 1 := by
        have hv := congrArg ZMod.val hdiff
        have hcast : (2 : ZMod (3 ^ L)) ^ (b - a) = ((2 ^ (b - a) : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
        have h1v : (1 : ZMod (3 ^ L)).val = 1 := by
          have e : (1 : ZMod (3 ^ L)) = ((1 : ℕ) : ZMod (3 ^ L)) := by norm_num
          rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]
        rwa [hcast, ZMod.val_natCast, h1v] at hv
      have hdvd := (two_pow_mod_three_pow_eq_one_iff L hL (b - a)).mp hmod
      have h0 : b - a = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (by omega) hdvd; omega
      omega
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases le_total a b with hle | hle
    · exact hstep a b ha hb hle hab
    · exact (hstep b a hb ha hle hab.symm).symm
  have hsub : (Finset.range (2 * 3 ^ (L - 1))).image (fun t => (2 : ZMod (3 ^ L)) ^ t) ⊆ unitSet3 L := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
    unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : (2 : ZMod (3 ^ L)) ^ t = ((2 ^ t : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    exact two_pow_mod3_ne_zero t
  have hcard : ((Finset.range (2 * 3 ^ (L - 1))).image (fun t => (2 : ZMod (3 ^ L)) ^ t)).card =
      (unitSet3 L).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_unitSet3 L hL]
  exact ⟨Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm), hinj⟩

/-! ### Exact `T_4` Full-Cycle Engine on `ZMod (3 ^ N)` -/

private lemma t4Iter3_closed_form (N n : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N n x = (4 : ZMod (3 ^ N)) ^ n * x + (((4 ^ n - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
  induction n with
  | zero => unfold t4Iter3; simp
  | succ n ih =>
    have hstep : t4Iter3 N (n + 1) x = 4 * t4Iter3 N n x + 1 := by
      unfold t4Iter3 t4Map3; rw [Function.iterate_succ_apply']
    rw [hstep, ih]
    have hdiv : 3 ∣ (4 ^ n - 1) := by have := four_pow_mod3 n; omega
    have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    have hnat : 4 * ((4 ^ n - 1) / 3) + 1 = (4 ^ (n + 1) - 1) / 3 := by
      have h1 : 3 * ((4 ^ n - 1) / 3) = 4 ^ n - 1 := Nat.mul_div_cancel' hdiv
      have h2 : 4 ^ (n + 1) = 4 * 4 ^ n := pow_succ' 4 n
      omega
    rw [← hnat]; push_cast; rw [pow_succ' (4 : ZMod (3 ^ N)) n]; ring

private lemma t4Iter3_zero_eq_iff (N n : ℕ) :
    t4Iter3 N n 0 = 0 ↔ 3 ^ N ∣ n := by
  have hdiv : 3 ∣ (4 ^ n - 1) := by have := four_pow_mod3 n; omega
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  have h3_eq : 3 * ((4 ^ n - 1) / 3) = 4 ^ n - 1 := Nat.mul_div_cancel' hdiv
  have hiff1 : t4Iter3 N n 0 = 0 ↔ 3 ^ (N + 1) ∣ (4 ^ n - 1) := by
    rw [t4Iter3_closed_form, mul_zero, zero_add, ZMod.natCast_eq_zero_iff]
    rw [pow_succ' 3 N, ← h3_eq, mul_dvd_mul_iff_left (by decide : 3 ≠ 0),
      Nat.mul_div_right _ (by decide)]
  rw [hiff1]
  have h2iff := two_pow_mod_three_pow_eq_one_iff (N + 1) (by omega) (2 * n)
  have h4_eq : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h1_lt : 1 < 3 ^ (N + 1) := by
    have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hmod_iff : 3 ^ (N + 1) ∣ (4 ^ n - 1) ↔ 2 ^ (2 * n) % 3 ^ (N + 1) = 1 := by
    rw [h4_eq]; constructor
    · rintro ⟨c, hc⟩
      have h1 : 2 ^ (2 * n) = 3 ^ (N + 1) * c + 1 := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h1_lt]
    · intro hm
      have := Nat.div_add_mod (2 ^ (2 * n)) (3 ^ (N + 1))
      refine ⟨2 ^ (2 * n) / 3 ^ (N + 1), ?_⟩; omega
  rw [hmod_iff, h2iff, Nat.add_sub_cancel, mul_dvd_mul_iff_left (by decide : 2 ≠ 0)]

private lemma t4Iter3_period (N : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N (3 ^ N) x = x := by
  have h0 : t4Iter3 N (3 ^ N) 0 = 0 := (t4Iter3_zero_eq_iff N (3 ^ N)).mpr (dvd_refl _)
  rcases four_pow_three_pow_lte N with ⟨a, ha, _⟩
  have h4_eq1 : (4 : ZMod (3 ^ N)) ^ (3 ^ N) = 1 := by
    have hcast : (4 : ZMod (3 ^ N)) ^ (3 ^ N) = ((4 ^ (3 ^ N) : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
    rw [hcast, ha, pow_succ' 3 N, show a * (3 * 3 ^ N) = (a * 3) * 3 ^ N by ring,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  rw [t4Iter3_closed_form] at h0 ⊢
  rw [mul_zero, zero_add] at h0
  rw [h4_eq1, one_mul, h0, add_zero]

private lemma t4Map3_bijective (N : ℕ) : Function.Bijective (t4Map3 N) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y hxy => ?_, rfl⟩
  unfold t4Map3 at hxy
  have hsub : (4 : ZMod (3 ^ N)) * (x - y) = 0 := by linear_combination hxy
  have h4u : IsUnit (4 : ZMod (3 ^ N)) := by
    have h := (isUnit_two_zmod3 N).pow 2; norm_num at h; exact h
  have hxy0 : x - y = 0 := h4u.mul_left_cancel (by rw [mul_zero]; exact hsub)
  exact sub_eq_zero.mp hxy0

private lemma t4Iter3_bijective (N n : ℕ) : Function.Bijective (t4Iter3 N n) := by
  unfold t4Iter3; exact (t4Map3_bijective N).iterate n

private lemma t4Iter3_add (N m n : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N (m + n) x = t4Iter3 N m (t4Iter3 N n x) := by
  unfold t4Iter3; exact Function.iterate_add_apply (t4Map3 N) m n x

/-- Exact full single-cycle bijection `n ↦ t4Iter3 N n 0` from `Fin (3 ^ N)` onto `ZMod (3 ^ N)`. -/
lemma t4Iter3_zero_bijective (N : ℕ) :
    Function.Bijective (fun n : Fin (3 ^ N) => t4Iter3 N n.val 0) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun a b hab => Fin.ext ?_, by simp [ZMod.card]⟩
  wlog hle : a.val ≤ b.val generalizing a b
  · exact (this b a hab.symm (le_of_not_ge hle)).symm
  have h0 : t4Iter3 N (b.val - a.val) 0 = 0 := by
    apply (t4Iter3_bijective N a.val).1
    rw [← t4Iter3_add, Nat.add_sub_cancel' hle]; exact hab.symm
  have hdvd := (t4Iter3_zero_eq_iff N (b.val - a.val)).mp h0
  have hlt : b.val - a.val < 3 ^ N := by omega
  have hzero : b.val - a.val = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (by omega) hdvd; omega
  omega

/-- Exact unique cycle index `cycleIdx3 N y < 3 ^ N` with `t4Iter3 N (cycleIdx3 N y) 0 = y`. -/
noncomputable def cycleIdx3 (N : ℕ) (y : ZMod (3 ^ N)) : ℕ :=
  (Function.surjInv (t4Iter3_zero_bijective N).2 y).val

private lemma cycleIdx3_lt (N : ℕ) (y : ZMod (3 ^ N)) : cycleIdx3 N y < 3 ^ N :=
  (Function.surjInv (t4Iter3_zero_bijective N).2 y).isLt

private lemma t4Iter3_cycleIdx3 (N : ℕ) (y : ZMod (3 ^ N)) :
    t4Iter3 N (cycleIdx3 N y) 0 = y :=
  Function.surjInv_eq (t4Iter3_zero_bijective N).2 y

private lemma cycleIdx3_t4Iter3_zero (N n : ℕ) :
    cycleIdx3 N (t4Iter3 N n 0) = n % 3 ^ N := by
  have hmod : t4Iter3 N n 0 = t4Iter3 N (n % 3 ^ N) 0 := by
    have hdm : n = n % 3 ^ N + (n / 3 ^ N) * 3 ^ N := by have := Nat.div_add_mod n (3 ^ N); linarith
    have hper : ∀ k : ℕ, t4Iter3 N (k * 3 ^ N) 0 = 0 := fun k => by
      induction k with
      | zero => unfold t4Iter3; simp
      | succ k ih =>
        rw [Nat.succ_mul, t4Iter3_add, t4Iter3_period, ih]
    conv_lhs => rw [hdm]
    rw [t4Iter3_add, hper]
  have heq : t4Iter3 N (cycleIdx3 N (t4Iter3 N n 0)) 0 = t4Iter3 N (n % 3 ^ N) 0 := by
    rw [t4Iter3_cycleIdx3, hmod]
  have hlt := Nat.mod_lt n (pow_pos (by decide : 0 < 3) N)
  have hfin : (⟨cycleIdx3 N (t4Iter3 N n 0), cycleIdx3_lt N _⟩ : Fin (3 ^ N)) =
      ⟨n % 3 ^ N, hlt⟩ := (t4Iter3_zero_bijective N).1 heq
  exact congrArg Fin.val hfin

private lemma cycleIdx3_t4Iter3 (N r : ℕ) (y : ZMod (3 ^ N)) :
    cycleIdx3 N (t4Iter3 N r y) = (cycleIdx3 N y + r) % 3 ^ N := by
  conv_lhs => rw [← t4Iter3_cycleIdx3 N y]
  rw [← t4Iter3_add, add_comm r, cycleIdx3_t4Iter3_zero]

/-! ### Core `3`-Adic Transfer Lemmas (Self-Contained) -/

private lemma val_mod3_two_pow_mul (N e : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    ((2 : ZMod (3 ^ N)) ^ e * x).val % 3 = (2 ^ e * x.val) % 3 := by
  have heq : (2 : ZMod (3 ^ N)) ^ e * x = ((2 ^ e * x.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma resolventP3_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventP3 q N f x - q ^ 2 * resolventP3 q N f (t4Map3 N x) = f x := by
  unfold resolventP3
  let M := 3 ^ N
  have hM : 0 < M := pow_pos (by decide) N
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hq2M_lt : (q ^ 2) ^ M < 1 := pow_lt_one₀ (by positivity) hq2_lt (by omega)
  have hden_ne : 1 - (q ^ 2) ^ M ≠ 0 := by linarith
  have hshift : q ^ 2 * ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r (t4Map3 N x)) =
      ∑ r ∈ Finset.range M, (q ^ 2) ^ (r + 1) * f (t4Iter3 N (r + 1) x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
    have hstep : t4Iter3 N r (t4Map3 N x) = t4Iter3 N (r + 1) x := by
      unfold t4Iter3; rw [Function.iterate_succ_apply]
    rw [hstep, pow_succ']; ring
  have htele : ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r x) -
      ∑ r ∈ Finset.range M, (q ^ 2) ^ (r + 1) * f (t4Iter3 N (r + 1) x) =
      (1 - (q ^ 2) ^ M) * f x := by
    have hsplit1 : ∑ r ∈ Finset.range (M + 1), (q ^ 2) ^ r * f (t4Iter3 N r x) =
        f x + ∑ r ∈ Finset.range M, (q ^ 2) ^ (r + 1) * f (t4Iter3 N (r + 1) x) := by
      rw [Finset.sum_range_succ']; unfold t4Iter3; simp [add_comm]
    have hsplit2 : ∑ r ∈ Finset.range (M + 1), (q ^ 2) ^ r * f (t4Iter3 N r x) =
        ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r x) + (q ^ 2) ^ M * f x := by
      rw [Finset.sum_range_succ, t4Iter3_period]
    linarith
  calc (1 - (q ^ 2) ^ M)⁻¹ * ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r x) -
        q ^ 2 * ((1 - (q ^ 2) ^ M)⁻¹ * ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r (t4Map3 N x)))
      = (1 - (q ^ 2) ^ M)⁻¹ * (∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r x) -
          q ^ 2 * ∑ r ∈ Finset.range M, (q ^ 2) ^ r * f (t4Iter3 N r (t4Map3 N x))) := by ring
    _ = (1 - (q ^ 2) ^ M)⁻¹ * ((1 - (q ^ 2) ^ M) * f x) := by rw [hshift, htele]
    _ = f x := inv_mul_cancel_left₀ hden_ne (f x)

private lemma resolventP3_unique (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f g : ZMod (3 ^ N) → ℝ) (hg : ∀ x, g x - q ^ 2 * g (t4Map3 N x) = f x) :
    ∀ x, g x = resolventP3 q N f x := by
  have hM : 0 < 3 ^ N := pow_pos (by decide) N
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hden_ne : 1 - (q ^ 2) ^ (3 ^ N) ≠ 0 := by
    have := pow_lt_one₀ (by positivity : 0 ≤ q ^ 2) hq2_lt (Nat.ne_of_gt hM); linarith
  intro x
  have htele : ∀ K : ℕ, ∑ r ∈ Finset.range K, (q ^ 2) ^ r * f (t4Iter3 N r x) =
      g x - (q ^ 2) ^ K * g (t4Iter3 N K x) := fun K => by
    induction K with
    | zero => unfold t4Iter3; simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← hg (t4Iter3 N k x)]
      have hstep : t4Map3 N (t4Iter3 N k x) = t4Iter3 N (k + 1) x := by
        unfold t4Iter3; rw [Function.iterate_succ_apply']
      rw [hstep, pow_succ']; ring
  have hfull := htele (3 ^ N)
  rw [t4Iter3_period] at hfull
  unfold resolventP3; rw [hfull]
  have : g x - (q ^ 2) ^ (3 ^ N) * g x = (1 - (q ^ 2) ^ (3 ^ N)) * g x := by ring
  rw [this, inv_mul_cancel_left₀ hden_ne]

private lemma projMod3_fiber_lift (N : ℕ) (x : ZMod (3 ^ N)) (j : ℕ) :
    projMod3 N (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := by
  unfold projMod3; rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
    add_zero, ZMod.natCast_zmod_val]

private lemma sum_zmod_eq_sum_fiber (N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), g y =
      ∑ x : ZMod (3 ^ N), ∑ j ∈ Finset.range 3, g (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
  have hbij : Function.Bijective (fun p : ZMod (3 ^ N) × Fin 3 =>
      (((p.1.val + p.2.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun a b hab => ?_, by simp [ZMod.card, pow_succ]⟩
    have hv := congrArg ZMod.val hab
    have hlt_a : a.1.val + a.2.val * 3 ^ N < 3 ^ (N + 1) := by
      have ha1 := a.1.val_lt; have ha2 := a.2.isLt
      rw [pow_succ' 3 N]; nlinarith
    have hlt_b : b.1.val + b.2.val * 3 ^ N < 3 ^ (N + 1) := by
      have hb1 := b.1.val_lt; have hb2 := b.2.isLt
      rw [pow_succ' 3 N]; nlinarith
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hv
    have h1 : a.1.val = b.1.val := by
      have hm := congrArg (· % 3 ^ N) hv
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt a.1.val_lt, Nat.mod_eq_of_lt b.1.val_lt] at hm
      exact hm
    have h2 : a.2.val = b.2.val := by
      have hpos : 0 < 3 ^ N := pow_pos (by decide) N
      have hmul : a.2.val * 3 ^ N = b.2.val * 3 ^ N := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    exact Prod.ext (ZMod.val_injective _ h1) (Fin.ext h2)
  rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact Fin.sum_univ_eq_sum_range (fun j => g (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) 3

private lemma branchEmbThree_inj (v_min N : ℕ) : Function.Injective (branchEmbThree v_min N) := by
  intro x y hxy; unfold branchEmbThree at hxy
  have hinv_u : IsUnit (inv2Three (N + 1)) :=
    ⟨⟨inv2Three (N + 1), 2, by rw [mul_comm]; exact two_mul_inv2Three (N + 1),
      two_mul_inv2Three (N + 1)⟩, rfl⟩
  have hunit : IsUnit ((inv2Three (N + 1)) ^ v_min) := hinv_u.pow v_min
  have hcast := hunit.mul_left_cancel hxy
  have hv := congrArg ZMod.val hcast
  have hx : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hy : 3 * y.val + 1 < 3 ^ (N + 1) := by have := y.val_lt; rw [pow_succ']; omega
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv
  exact ZMod.val_injective (3 ^ N) (by omega)

private lemma branchEmbThree_image_eq_act (v_min N : ℕ) :
    Finset.univ.image (branchEmbThree v_min N) =
      Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => (2 ^ v_min * y.val) % 3 = 1) := by
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩; unfold branchEmbThree
    have hpow : (2 : ZMod (3 ^ (N + 1))) ^ v_min *
        ((inv2Three (N + 1)) ^ v_min * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
        ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
    have hlt : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
    rw [← val_mod3_two_pow_mul (N + 1) v_min (by omega), hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    omega
  · intro hact
    set z := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1
    have hz_mod3 : z.val % 3 = 0 := by
      have hz1 : z + 1 = (2 : ZMod (3 ^ (N + 1))) ^ v_min * y := sub_add_cancel _ _
      have h1 : (z + 1).val % 3 = (z.val + 1) % 3 := by
        have heq : z + 1 = ((z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          push_cast; rfl
        rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
      have h2 : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val % 3 = 1 := by
        rw [val_mod3_two_pow_mul (N + 1) v_min (by omega) y, hact]
      rw [hz1] at h1; omega
    have hq_lt : z.val / 3 < 3 ^ N := by
      have := z.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N; omega
    refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩; unfold branchEmbThree
    have h3z : 3 * (((z.val / 3 : ℕ) : ZMod (3 ^ N))).val + 1 = z.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]; omega
    rw [h3z]
    have hz_cast : ((z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) = (2 : ZMod (3 ^ (N + 1))) ^ v_min * y := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]; exact sub_add_cancel _ _
    rw [hz_cast, ← mul_assoc, ← mul_pow, mul_comm (inv2Three (N + 1)) 2, two_mul_inv2Three,
      one_pow, one_mul]

private lemma liftEP3_branchEmbThree_a0 (v_min : ℕ) (p : ℝ) (N : ℕ) (U : ZMod (3 ^ N) → ℝ)
    (x : ZMod (3 ^ N)) :
    liftEP3 v_min p N U (branchEmbThree v_min N x) = (3 * p) * U x := by
  have hmem : branchEmbThree v_min N x ∈ Finset.univ.image (branchEmbThree v_min N) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [branchEmbThree_image_eq_act] at hmem
  have hact : (2 ^ v_min * (branchEmbThree v_min N x).val) % 3 = 1 := (Finset.mem_filter.mp hmem).2
  have hne0 : (branchEmbThree v_min N x).val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0] at hact; omega
  have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmbThree v_min N x - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
    unfold branchEmbThree
    have hpow : (2 : ZMod (3 ^ (N + 1))) ^ v_min *
        ((inv2Three (N + 1)) ^ v_min * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) - 1 =
        ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hlt : 3 * x.val < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
    rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
  unfold liftEP3; simp only [hne0, hact, ↓reduceIte, hpre]

private lemma liftEP3_branchEmbThree_a1 (v_min : ℕ) (p : ℝ) (N : ℕ) (U : ZMod (3 ^ N) → ℝ)
    (x : ZMod (3 ^ N)) :
    liftEP3 v_min p N U (branchEmbThree (v_min + 1) N x) = (3 * p * (1 - p)) * U x := by
  have hmem : branchEmbThree (v_min + 1) N x ∈ Finset.univ.image (branchEmbThree (v_min + 1) N) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [branchEmbThree_image_eq_act] at hmem
  have hact1 : (2 ^ (v_min + 1) * (branchEmbThree (v_min + 1) N x).val) % 3 = 1 :=
    (Finset.mem_filter.mp hmem).2
  have hne0 : (branchEmbThree (v_min + 1) N x).val % 3 ≠ 0 := by
    intro h0; rw [Nat.mul_mod, h0] at hact1; omega
  have hnot0 : (2 ^ v_min * (branchEmbThree (v_min + 1) N x).val) % 3 ≠ 1 := by
    intro h1
    rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * (branchEmbThree (v_min + 1) N x).val =
      (2 ^ v_min * (branchEmbThree (v_min + 1) N x).val) * 2 by ring, Nat.mul_mod, h1] at hact1
    omega
  have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) *
      branchEmbThree (v_min + 1) N x - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
    unfold branchEmbThree
    have hpow : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) *
        ((inv2Three (N + 1)) ^ (v_min + 1) * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) - 1 =
        ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hlt : 3 * x.val < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
    rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
  unfold liftEP3; simp only [hne0, hnot0, ↓reduceIte, hpre]

private lemma sum_liftEP3_eq (v_min : ℕ) (p : ℝ) (N : ℕ) (U : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), liftEP3 v_min p N U y =
      3 * p * (2 - p) * ∑ x : ZMod (3 ^ N), U x := by
  set A0 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => (2 ^ v_min * y.val) % 3 = 1)
  set A1 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => (2 ^ (v_min + 1) * y.val) % 3 = 1)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro y h0 h1
    have ha0 : (2 ^ v_min * y.val) % 3 = 1 := (Finset.mem_filter.mp h0).2
    have ha1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := (Finset.mem_filter.mp h1).2
    rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
      Nat.mul_mod, ha0] at ha1; omega
  have hunion : ∑ y : ZMod (3 ^ (N + 1)), liftEP3 v_min p N U y =
      ∑ y ∈ A0 ∪ A1, liftEP3 v_min p N U y := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have hy0 : y.val % 3 = 0 := by
      by_contra hne
      have h2ne := two_pow_mod3_ne_zero v_min
      have hnz : (2 ^ v_min * y.val) % 3 ≠ 0 := by
        intro h0
        rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h0) with hd | hd
        · exact h2ne (Nat.mod_eq_zero_of_dvd hd)
        · exact hne (Nat.mod_eq_zero_of_dvd hd)
      by_cases h1 : (2 ^ v_min * y.val) % 3 = 1
      · exact hy (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      · have h2 : (2 ^ v_min * y.val) % 3 = 2 := by omega
        have h1' : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
          rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
            Nat.mul_mod, h2]
        exact hy (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩))
    unfold liftEP3; simp only [hy0, ↓reduceIte]
  rw [hunion, Finset.sum_union hdisj]
  have hA0 : ∑ y ∈ A0, liftEP3 v_min p N U y = (3 * p) * ∑ x : ZMod (3 ^ N), U x := by
    dsimp only [A0]
    rw [← branchEmbThree_image_eq_act v_min N,
      Finset.sum_image (fun a _ b _ h => branchEmbThree_inj v_min N h), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => liftEP3_branchEmbThree_a0 v_min p N U x)
  have hA1 : ∑ y ∈ A1, liftEP3 v_min p N U y = (3 * p * (1 - p)) * ∑ x : ZMod (3 ^ N), U x := by
    dsimp only [A1]
    rw [← branchEmbThree_image_eq_act (v_min + 1) N,
      Finset.sum_image (fun a _ b _ h => branchEmbThree_inj (v_min + 1) N h), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => liftEP3_branchEmbThree_a1 v_min p N U x)
  rw [hA0, hA1]; ring

private lemma sum_stepOp3V_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (φ : ZMod (3 ^ N) → ℝ) :
    ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)), stepOp3V v_min p N φ y =
      ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), φ x := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  set F := resolventP3 q N φ
  have hF_sum : (1 - q ^ 2) * ∑ x : ZMod (3 ^ N), F x = ∑ x : ZMod (3 ^ N), φ x := by
    have hshift : ∑ x : ZMod (3 ^ N), F (t4Map3 N x) = ∑ x : ZMod (3 ^ N), F x :=
      Fintype.sum_bijective (t4Map3 N) (t4Map3_bijective N) _ _ (fun _ => rfl)
    have heq : ∑ x : ZMod (3 ^ N), (F x - q ^ 2 * F (t4Map3 N x)) = ∑ x : ZMod (3 ^ N), φ x :=
      Finset.sum_congr rfl (fun x _ => resolventP3_eq q hq0 hq1 N φ x)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hshift] at heq
    linarith
  have h1q2 : 1 - q ^ 2 = p * (2 - p) := by dsimp only [q]; ring
  unfold stepOp3V; change ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)), liftEP3 v_min p N F y = _
  rw [sum_liftEP3_eq, pow_succ' (3 : ℝ) N]
  have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
  have hstep : 3 * p * (2 - p) * ∑ x : ZMod (3 ^ N), F x = 3 * ∑ x : ZMod (3 ^ N), φ x := by
    rw [← hF_sum, h1q2]; ring
  rw [hstep]; field_simp [h3ne]

private lemma sum_range_three_perm (g : ℕ → ℝ) (q a : ℕ) (ha : a % 3 ≠ 0) :
    ∑ j ∈ Finset.range 3, g ((q + a * j) % 3) = ∑ j ∈ Finset.range 3, g j := by
  have hmod : ∀ j : ℕ, (q + a * j) % 3 = (q % 3 + (a % 3) * j) % 3 := fun j => by
    rw [Nat.add_mod, Nat.mul_mod a j]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (a % 3) j, Nat.mod_mod]
  simp only [hmod, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  have ha3 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hq3 with hq | hq | hq <;> rcases ha3 with ha' | ha' <;> rw [hq, ha'] <;> ring

private lemma avgFiber3_t4Map3 (N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) :
    avgFiber3 N (fun y => f (t4Map3 (N + 1) y)) x = avgFiber3 N f (t4Map3 N x) := by
  unfold avgFiber3; congr 1
  set r := (4 * x.val + 1) % 3 ^ N
  set q := (4 * x.val + 1) / 3 ^ N
  have hr : (t4Map3 N x).val = r := by
    have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
      unfold t4Map3
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      push_cast; rfl
    rw [heq, ZMod.val_natCast]
  have hdiv : 4 * x.val + 1 = q * 3 ^ N + r := by
    dsimp only [q, r]; have := Nat.div_add_mod (4 * x.val + 1) (3 ^ N); linarith
  have hpt : ∀ j : ℕ, t4Map3 (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
      ((r + ((q + 4 * j) % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
    intro j; unfold t4Map3
    apply ZMod.val_injective (3 ^ (N + 1))
    have hL : 4 * ((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) + 1 =
        ((4 * x.val + 1 + 4 * j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
    rw [hL, ZMod.val_natCast, ZMod.val_natCast, hdiv]
    have hrlt : r < 3 ^ N := Nat.mod_lt _ (by positivity)
    have hRHS_lt : r + ((q + 4 * j) % 3) * 3 ^ N < 3 ^ (N + 1) := by
      have hlt3 : (q + 4 * j) % 3 < 3 := Nat.mod_lt _ (by decide)
      calc r + ((q + 4 * j) % 3) * 3 ^ N < 3 ^ N + 2 * 3 ^ N := by nlinarith
        _ = 3 ^ (N + 1) := by rw [pow_succ' 3 N]; ring
    rw [Nat.mod_eq_of_lt hRHS_lt]
    have hsum : q * 3 ^ N + r + 4 * j * 3 ^ N =
        ((q + 4 * j) / 3) * 3 ^ (N + 1) + (r + ((q + 4 * j) % 3) * 3 ^ N) := by
      have hdm : q + 4 * j = 3 * ((q + 4 * j) / 3) + (q + 4 * j) % 3 := (Nat.div_add_mod (q + 4 * j) 3).symm
      calc q * 3 ^ N + r + 4 * j * 3 ^ N = (q + 4 * j) * 3 ^ N + r := by ring
        _ = (3 * ((q + 4 * j) / 3) + (q + 4 * j) % 3) * 3 ^ N + r := by conv_lhs => rw [hdm]
        _ = ((q + 4 * j) / 3) * (3 * 3 ^ N) + (r + ((q + 4 * j) % 3) * 3 ^ N) := by ring
        _ = ((q + 4 * j) / 3) * 3 ^ (N + 1) + (r + ((q + 4 * j) % 3) * 3 ^ N) := by rw [← pow_succ' 3 N]
    rw [hsum, mul_comm ((q + 4 * j) / 3) (3 ^ (N + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hRHS_lt]
  have hsum_pt : ∑ j ∈ Finset.range 3, f (t4Map3 (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) =
      ∑ j ∈ Finset.range 3, f (((r + ((q + 4 * j) % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) :=
    Finset.sum_congr rfl (fun j _ => congrArg f (hpt j))
  rw [hsum_pt, hr]
  exact sum_range_three_perm (fun t => f (((r + t * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) q 4 (by decide)

private lemma avgFiber3_resolventP3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f : ZMod (3 ^ (N + 1)) → ℝ) :
    ∀ x : ZMod (3 ^ N), avgFiber3 N (resolventP3 q (N + 1) f) x = resolventP3 q N (avgFiber3 N f) x := by
  apply resolventP3_unique q hq0 hq1 N (avgFiber3 N f) (avgFiber3 N (resolventP3 q (N + 1) f))
  intro x
  rw [← avgFiber3_t4Map3 N (resolventP3 q (N + 1) f) x]
  unfold avgFiber3
  rw [← mul_assoc, mul_comm (q ^ 2) ((3 : ℝ)⁻¹), mul_assoc, ← mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl (fun j _ => resolventP3_eq q hq0 hq1 (N + 1) f _)

private lemma avgFiber3_liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ) (U : ZMod (3 ^ (N + 1)) → ℝ)
    (y : ZMod (3 ^ (N + 1))) :
    avgFiber3 (N + 1) (liftEP3 v_min p (N + 1) U) y = liftEP3 v_min p N (avgFiber3 N U) y := by
  have hy_mod : ∀ j : ℕ, (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))).val % 3 = y.val % 3 := by
    intro j
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    have h3 : 3 ^ (N + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    rw [Nat.add_mod, Nat.mul_mod, h3]; simp
  unfold avgFiber3 liftEP3
  by_cases hy0 : y.val % 3 = 0
  · simp only [hy0, ↓reduceIte]
    have hzero : ∀ j ∈ Finset.range 3,
        (if (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))).val % 3 = 0 then (0 : ℝ)
        else if (2 ^ v_min * (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))).val) % 3 = 1 then
          3 * p * U ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))
        else 3 * p * (1 - p) * U ((((2 : ZMod (3 ^ (N + 2))) ^ (v_min + 1) * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))) = 0 := fun j _ => by
      have hm := hy_mod j; simp only [hm, hy0, ↓reduceIte]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · have hbranch : ∀ (e : ℕ) (c : ℝ), (2 ^ e * y.val) % 3 = 1 →
        (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          c * U ((((2 : ZMod (3 ^ (N + 2))) ^ e *
            ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
        c * ((3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          U (((((((2 : ZMod (3 ^ (N + 1))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val +
            j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by
      intro e c hact
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (3 : ℝ)⁻¹ c, mul_assoc]; congr 2
      have hpos_z : 1 ≤ 2 ^ e * y.val := by omega
      set m := (2 ^ e * y.val - 1) / 3
      have h3m : 3 * m = 2 ^ e * y.val - 1 := by dsimp only [m]; omega
      set r := m % 3 ^ N; set q := m / 3 ^ N
      have hdm : m = q * 3 ^ N + r := by dsimp only [q, r]; have := Nat.div_add_mod m (3 ^ N); linarith
      have hr_eq : ((((2 : ZMod (3 ^ (N + 1))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val = r := by
        have hz : (2 : ZMod (3 ^ (N + 1))) ^ e * y - 1 = ((3 * m : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [h3m, Nat.cast_sub hpos_z]
          conv_lhs => rw [← ZMod.natCast_zmod_val y]
          push_cast; rfl
        rw [ZMod.val_natCast, hz, ZMod.val_natCast]
        have haux : (3 * m % 3 ^ (N + 1)) / 3 = m % 3 ^ N := by
          rw [pow_succ' 3 N, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
        rw [haux, Nat.mod_mod]
      have hpt : ∀ j : ℕ,
          ((((2 : ZMod (3 ^ (N + 2))) ^ e *
              ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
          ((r + ((q + 2 ^ e * j) % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
        intro j
        have hz : (2 : ZMod (3 ^ (N + 2))) ^ e *
              ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1 =
            ((3 * (m + 2 ^ e * j * 3 ^ N) : ℕ) : ZMod (3 ^ (N + 2))) := by
          have h1 : ∀ a : ℕ, 2 ^ e * (a + j * 3 ^ (N + 1)) = 2 ^ e * a + 3 * (2 ^ e * j * 3 ^ N) :=
            fun a => by rw [pow_succ' 3 N]; ring
          have hnat : 3 * (m + 2 ^ e * j * 3 ^ N) = 2 ^ e * (y.val + j * 3 ^ (N + 1)) - 1 := by
            have := h1 y.val; omega
          have hge1 : 1 ≤ 2 ^ e * (y.val + j * 3 ^ (N + 1)) := by
            have hle := Nat.mul_le_mul_left (2 ^ e) (Nat.le_add_right y.val (j * 3 ^ (N + 1))); omega
          rw [hnat, Nat.cast_sub hge1]; push_cast; ring
        have hdiv_step : ((3 * (m + 2 ^ e * j * 3 ^ N)) % 3 ^ (N + 2)) / 3 =
            (m + 2 ^ e * j * 3 ^ N) % 3 ^ (N + 1) := by
          rw [show N + 2 = (N + 1) + 1 by omega, pow_succ', Nat.mul_mod_mul_left,
            Nat.mul_div_right _ (by decide)]
        rw [hz, ZMod.val_natCast, hdiv_step]
        apply ZMod.val_injective (3 ^ (N + 1))
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, hdm]
        have hrlt : r < 3 ^ N := Nat.mod_lt _ (by positivity)
        have hRHS_lt : r + ((q + 2 ^ e * j) % 3) * 3 ^ N < 3 ^ (N + 1) := by
          have hlt3 : (q + 2 ^ e * j) % 3 < 3 := Nat.mod_lt _ (by decide)
          calc r + ((q + 2 ^ e * j) % 3) * 3 ^ N < 3 ^ N + 2 * 3 ^ N := by nlinarith
            _ = 3 ^ (N + 1) := by rw [pow_succ' 3 N]; ring
        rw [Nat.mod_eq_of_lt hRHS_lt]
        have hsum : q * 3 ^ N + r + 2 ^ e * j * 3 ^ N =
            ((q + 2 ^ e * j) / 3) * 3 ^ (N + 1) + (r + ((q + 2 ^ e * j) % 3) * 3 ^ N) := by
          have hdm3 : q + 2 ^ e * j = 3 * ((q + 2 ^ e * j) / 3) + (q + 2 ^ e * j) % 3 :=
            (Nat.div_add_mod (q + 2 ^ e * j) 3).symm
          calc q * 3 ^ N + r + 2 ^ e * j * 3 ^ N = (q + 2 ^ e * j) * 3 ^ N + r := by ring
            _ = (3 * ((q + 2 ^ e * j) / 3) + (q + 2 ^ e * j) % 3) * 3 ^ N + r := by conv_lhs => rw [hdm3]
            _ = ((q + 2 ^ e * j) / 3) * (3 * 3 ^ N) + (r + ((q + 2 ^ e * j) % 3) * 3 ^ N) := by ring
            _ = ((q + 2 ^ e * j) / 3) * 3 ^ (N + 1) + (r + ((q + 2 ^ e * j) % 3) * 3 ^ N) := by
                rw [← pow_succ' 3 N]
        rw [hsum, mul_comm ((q + 2 ^ e * j) / 3) (3 ^ (N + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hRHS_lt]
      have hsum_pt : ∑ j ∈ Finset.range 3,
            U ((((2 : ZMod (3 ^ (N + 2))) ^ e *
              ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
          ∑ j ∈ Finset.range 3, U ((r + ((q + 2 ^ e * j) % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) :=
        Finset.sum_congr rfl (fun j _ => congrArg U (hpt j))
      rw [hr_eq, hsum_pt]
      exact sum_range_three_perm (fun t => U ((r + t * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))
        q (2 ^ e) (two_pow_mod3_ne_zero e)
    by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · simp only [hy0, hact, ↓reduceIte]
      trans (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          (3 * p) * U ((((2 : ZMod (3 ^ (N + 2))) ^ v_min *
            ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))
      · congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
        have hm := hy_mod j
        have ha : (2 ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 = 1 := by
          rw [Nat.mul_mod, hm, ← Nat.mul_mod, hact]
        simp only [hm, hy0, ha, ↓reduceIte]
      · exact hbranch v_min (3 * p) hact
    · simp only [hy0, hact, ↓reduceIte]
      have hact1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
        have h2ne := two_pow_mod3_ne_zero v_min
        have h2 : (2 ^ v_min * y.val) % 3 = 2 := by
          have hnz : (2 ^ v_min * y.val) % 3 ≠ 0 := by
            intro h0
            rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h0) with hd | hd
            · exact h2ne (Nat.mod_eq_zero_of_dvd hd)
            · exact hy0 (Nat.mod_eq_zero_of_dvd hd)
          omega
        rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
          Nat.mul_mod, h2]
      trans (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          (3 * p * (1 - p)) * U ((((2 : ZMod (3 ^ (N + 2))) ^ (v_min + 1) *
            ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))
      · congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
        have hm := hy_mod j
        have hna : (2 ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 ≠ 1 := by
          rw [Nat.mul_mod, hm, ← Nat.mul_mod]; exact hact
        simp only [hm, hy0, hna, ↓reduceIte]
      · exact hbranch (v_min + 1) (3 * p * (1 - p)) hact1

private lemma avgFiber3_hP3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (N : ℕ) (x : ZMod (3 ^ N)), avgFiber3 N (hP3 v_min p (N + 1)) x = hP3 v_min p N x := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  intro N; induction N with
  | zero =>
    intro x
    have hx0 : x = 0 := ZMod.val_injective 1 (by have := x.val_lt; have h0' : (0 : ZMod 1).val = 0 := rfl; omega)
    subst hx0; unfold avgFiber3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0v : (0 : ZMod 1).val = 0 := rfl
    simp only [h0v, zero_add, pow_zero, mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have hres0 : resolventP3 q 0 (hP3 v_min p 0) 0 = (1 - q ^ 2)⁻¹ := by
      unfold resolventP3; simp [hP3]
    change (3 : ℝ)⁻¹ * (liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 0 +
      liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 1 +
      liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 2) = 1
    have hv0 : liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 0 = 0 := by unfold liftEP3; simp
    have h12 : liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 1 +
        liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 2 = 3 := by
      unfold liftEP3
      have h1v : (1 : ZMod 3).val = 1 := by decide
      have h2v : (2 : ZMod 3).val = 2 := by decide
      have hres_sub : ∀ z : ZMod 1, resolventP3 q 0 (hP3 v_min p 0) z = (1 - q ^ 2)⁻¹ := fun z => by
        have hz0 : z = 0 := ZMod.val_injective 1 (by have := z.val_lt; have h0' : (0 : ZMod 1).val = 0 := rfl; omega)
        rw [hz0, hres0]
      simp only [h1v, h2v, hres_sub]; norm_num
      have hne : 1 - q ^ 2 ≠ 0 := by dsimp only [q]; nlinarith
      have h2p : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by have := two_pow_mod3_ne_zero v_min; omega
      rcases h2p with h | h
      · have ha2 : (2 ^ v_min * 2) % 3 ≠ 1 := by rw [Nat.mul_mod, h]; decide
        simp only [h, ha2, ↓reduceIte]
        have hp_eq : p = 1 - q := by dsimp only [q]; ring
        rw [hp_eq]; field_simp [hne]; ring
      · have ha1 : 2 ^ v_min % 3 ≠ 1 := by omega
        have ha2 : (2 ^ v_min * 2) % 3 = 1 := by rw [Nat.mul_mod, h]
        simp only [ha1, ha2, ↓reduceIte]
        have hp_eq : p = 1 - q := by dsimp only [q]; ring
        rw [hp_eq]; field_simp [hne]; ring
    rw [hv0, zero_add, h12]; norm_num
  | succ N ih =>
    intro y
    change avgFiber3 (N + 1) (liftEP3 v_min p (N + 1) (resolventP3 q (N + 1) (hP3 v_min p (N + 1)))) y =
      liftEP3 v_min p N (resolventP3 q N (hP3 v_min p N)) y
    rw [avgFiber3_liftEP3 v_min p N]; congr 1; funext z
    rw [avgFiber3_resolventP3 q hq0 hq1 N (hP3 v_min p (N + 1)) z]; congr 1; funext w; exact ih w

private lemma hP3_mean_one (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ N : ℕ, ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), hP3 v_min p N x = 1 := by
  intro N; induction N with
  | zero => simp [hP3]
  | succ N ih =>
    change ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)), stepOp3V v_min p N (hP3 v_min p N) y = 1
    rw [sum_stepOp3V_eq v_min p hp0 hp1 N (hP3 v_min p N), ih]

private lemma hP3_zero_on_s0 (v_min : ℕ) (p : ℝ) (N : ℕ) (y : ZMod (3 ^ (N + 1))) (hy0 : y.val % 3 = 0) :
    hP3 v_min p (N + 1) y = 0 := by
  change liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N)) y = 0
  unfold liftEP3; simp only [hy0, ↓reduceIte]

private lemma hP3_pos_on_unit (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ N : ℕ, (∀ x : ZMod (3 ^ N), 0 ≤ hP3 v_min p N x) ∧
      (1 ≤ N → ∀ y : ZMod (3 ^ N), y.val % 3 ≠ 0 → 0 < hP3 v_min p N y) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  intro N; induction N with
  | zero => exact ⟨fun _ => by simp [hP3], fun h => by omega⟩
  | succ N ih =>
    have hF_pos : ∀ x : ZMod (3 ^ N), 0 < resolventP3 q N (hP3 v_min p N) x := by
      intro x
      unfold resolventP3
      have hden_pos : 0 < 1 - (q ^ 2) ^ (3 ^ N) := by
        have := pow_lt_one₀ (le_of_lt hq2_pos) hq2_lt (by positivity : 3 ^ N ≠ 0); linarith
      have hex_pos : ∃ z : ZMod (3 ^ N), 0 < hP3 v_min p N z := by
        cases N with
        | zero => exact ⟨0, by simp [hP3]⟩
        | succ m =>
          have h1v : (1 : ZMod (3 ^ (m + 1))).val % 3 ≠ 0 := by
            have hlt : 1 < 3 ^ (m + 1) := by
              have : 3 ^ 1 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
            have e : (1 : ZMod (3 ^ (m + 1))) = ((1 : ℕ) : ZMod (3 ^ (m + 1))) := by norm_num
            rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; decide
          exact ⟨1, ih.2 (by omega) 1 h1v⟩
      rcases hex_pos with ⟨z, hz_pos⟩
      -- Since T_4 is a full single cycle on ZMod (3 ^ N), ∃ r < 3 ^ N with t4Iter3 N r x = z
      set r := (cycleIdx3 N z + 3 ^ N - cycleIdx3 N x) % 3 ^ N
      have hr_lt : r < 3 ^ N := Nat.mod_lt _ (pow_pos (by decide) N)
      have htx : t4Iter3 N r x = z := by
        have h1 : cycleIdx3 N (t4Iter3 N r x) = cycleIdx3 N z := by
          rw [cycleIdx3_t4Iter3]
          have hlt_x := cycleIdx3_lt N x
          have hlt_z := cycleIdx3_lt N z
          dsimp only [r]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show cycleIdx3 N x + (cycleIdx3 N z + 3 ^ N - cycleIdx3 N x) = cycleIdx3 N z + 3 ^ N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt_z]
        rw [← t4Iter3_cycleIdx3 N (t4Iter3 N r x), h1, t4Iter3_cycleIdx3]
      have hterm_pos : 0 < (q ^ 2) ^ r * hP3 v_min p N (t4Iter3 N r x) := by
        rw [htx]; exact mul_pos (pow_pos hq2_pos r) hz_pos
      have hsum_ge := Finset.single_le_sum (f := fun j => (q ^ 2) ^ j * hP3 v_min p N (t4Iter3 N j x))
        (fun j _ => mul_nonneg (pow_nonneg (le_of_lt hq2_pos) j) (ih.1 _)) (Finset.mem_range.mpr hr_lt)
      exact mul_pos (inv_pos.mpr hden_pos) (lt_of_lt_of_le hterm_pos hsum_ge)
    have hpos_u : ∀ y : ZMod (3 ^ (N + 1)), y.val % 3 ≠ 0 → 0 < hP3 v_min p (N + 1) y := fun y hy => by
      change 0 < liftEP3 v_min p N (resolventP3 q N (hP3 v_min p N)) y
      unfold liftEP3; simp only [hy, ↓reduceIte]; split_ifs
      · exact mul_pos (by positivity) (hF_pos _)
      · exact mul_pos (by dsimp only [q] at hq0; positivity) (hF_pos _)
    refine ⟨fun y => ?_, fun _ => hpos_u⟩
    by_cases hy0 : y.val % 3 = 0
    · rw [hP3_zero_on_s0 v_min p N y hy0]
    · exact le_of_lt (hpos_u y hy0)

/-! ### Pure-`ℝ` Discrete Trigonometric Orthogonality & Exact General-`M` Parseval Engine -/

private lemma cos_two_pi_int_mul_add (m : ℤ) (x : ℝ) :
    Real.cos (x + (m : ℝ) * (2 * Real.pi)) = Real.cos x := by
  simpa only [mul_comm (m : ℝ) (2 * Real.pi)] using Real.cos_add_int_mul_two_pi x m

private lemma sin_two_pi_int_mul_add (m : ℤ) (x : ℝ) :
    Real.sin (x + (m : ℝ) * (2 * Real.pi)) = Real.sin x := by
  simpa only [mul_comm (m : ℝ) (2 * Real.pi)] using Real.sin_add_int_mul_two_pi x m

private lemma sum_cos_shift_dirichlet (M : ℕ) (hM : 0 < M) (d : ℤ) (hnd : ¬ (M : ℤ) ∣ d) (φ : ℝ) :
    ∑ k ∈ Finset.range M, Real.cos (φ + 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) = 0 := by
  set θ := 2 * Real.pi * (d : ℝ) / (M : ℝ)
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
    intro h0
    rcases Real.sin_eq_zero_iff.mp h0 with ⟨m, hm⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hMne : (M : ℝ) ≠ 0 := by positivity
    have hreal : (d : ℝ) = (m : ℝ) * (M : ℝ) := by
      dsimp only [θ] at hm
      have hdiv2 : 2 * Real.pi * (d : ℝ) / (M : ℝ) / 2 = Real.pi * (d : ℝ) / (M : ℝ) := by ring
      have h1 : Real.pi * (d : ℝ) / (M : ℝ) = (m : ℝ) * Real.pi := by linarith
      have h2 : Real.pi * (d : ℝ) = (m : ℝ) * Real.pi * (M : ℝ) := by
        rw [div_eq_iff hMne] at h1; exact h1
      have h3 : Real.pi * ((d : ℝ) - (m : ℝ) * (M : ℝ)) = 0 := by linarith
      have h4 := (mul_eq_zero.mp h3).resolve_left hpi
      linarith
    have hint : d = m * (M : ℤ) := by exact_mod_cast hreal
    exact hnd ⟨m, by rw [mul_comm]; exact hint⟩
  have htele_gen : ∀ K : ℕ, 2 * Real.sin (θ / 2) *
        ∑ k ∈ Finset.range K, Real.cos (φ + (k : ℝ) * θ) =
      Real.sin (φ + ((K : ℝ) - 1 / 2) * θ) - Real.sin (φ - θ / 2) := by
    intro K; rw [Finset.mul_sum]
    have hpt : ∀ k : ℕ, 2 * Real.sin (θ / 2) * Real.cos (φ + (k : ℝ) * θ) =
        Real.sin (φ + ((k : ℝ) + 1 / 2) * θ) - Real.sin (φ + ((k : ℝ) - 1 / 2) * θ) := fun k => by
      have ha := Real.sin_add (φ + (k : ℝ) * θ) (θ / 2)
      have hb := Real.sin_sub (φ + (k : ℝ) * θ) (θ / 2)
      have e1 : φ + (k : ℝ) * θ + θ / 2 = φ + ((k : ℝ) + 1 / 2) * θ := by ring
      have e2 : φ + (k : ℝ) * θ - θ / 2 = φ + ((k : ℝ) - 1 / 2) * θ := by ring
      rw [e1] at ha; rw [e2] at hb; linarith
    rw [Finset.sum_congr rfl (fun k _ => hpt k)]
    induction K with
    | zero => simp; ring_nf
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      have h1 : (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 := by ring
      rw [h1]; ring
  have htele := htele_gen M
  have hper : Real.sin (φ + ((M : ℝ) - 1 / 2) * θ) = Real.sin (φ - θ / 2) := by
    have hMne : (M : ℝ) ≠ 0 := by positivity
    have hang : φ + ((M : ℝ) - 1 / 2) * θ = (φ - θ / 2) + (d : ℝ) * (2 * Real.pi) := by
      dsimp only [θ]; field_simp [hMne]; ring
    rw [hang, sin_two_pi_int_mul_add]
  have hsum_eq : ∑ k ∈ Finset.range M, Real.cos (φ + 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) =
      ∑ k ∈ Finset.range M, Real.cos (φ + (k : ℝ) * θ) := by
    refine Finset.sum_congr rfl (fun k _ => ?_); congr 1; dsimp only [θ]; ring
  rw [hsum_eq]
  have hmul0 : 2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range M, Real.cos (φ + (k : ℝ) * θ) = 0 := by
    rw [htele, hper, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (by norm_num) hsin_ne)

private lemma sum_sin_shift_dirichlet (M : ℕ) (hM : 0 < M) (d : ℤ) (hnd : ¬ (M : ℤ) ∣ d) (φ : ℝ) :
    ∑ k ∈ Finset.range M, Real.sin (φ + 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) = 0 := by
  have h := sum_cos_shift_dirichlet M hM d hnd (φ - Real.pi / 2)
  have hpt : ∀ k ∈ Finset.range M,
      Real.cos (φ - Real.pi / 2 + 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) =
        Real.sin (φ + 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) := fun k _ => by
    have heq : φ - Real.pi / 2 + 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ) =
        (φ + 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) - Real.pi / 2 := by ring
    rw [heq, Real.cos_sub_pi_div_two]
  rw [Finset.sum_congr rfl hpt] at h; exact h

/-- Exact pure-`ℝ` discrete Parseval identity on `Finset.range M` for ANY `M > 0`. -/
private lemma discrete_parseval_range (M : ℕ) (hM : 0 < M) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.range M,
      (((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, g t * Real.cos (2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ))) ^ 2 +
       ((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, g t * Real.sin (2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ))) ^ 2) =
    (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, g t ^ 2 := by
  have hMne : (M : ℝ) ≠ 0 := by positivity
  have hterm : ∀ m : ℕ,
      ((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, g t * Real.cos (2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ))) ^ 2 +
      ((M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, g t * Real.sin (2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ))) ^ 2 =
      ((M : ℝ)⁻¹) ^ 2 * ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M,
        g s * g t * Real.cos (2 * Real.pi * ((m : ℝ) * (((s : ℤ) - (t : ℤ) : ℤ) : ℝ)) / (M : ℝ)) := by
    intro m
    have hcsq : (∑ t ∈ Finset.range M, g t * Real.cos (2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ))) ^ 2 =
        ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M, (g s * g t) *
          (Real.cos (2 * Real.pi * ((m * s : ℕ) : ℝ) / (M : ℝ)) *
            Real.cos (2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ))) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
    have hssq : (∑ t ∈ Finset.range M, g t * Real.sin (2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ))) ^ 2 =
        ∑ s ∈ Finset.range M, ∑ t ∈ Finset.range M, (g s * g t) *
          (Real.sin (2 * Real.pi * ((m * s : ℕ) : ℝ) / (M : ℝ)) *
            Real.sin (2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ))) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [mul_pow, mul_pow, ← mul_add, hcsq, hssq, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun t _ => ?_)
    have hdiff : 2 * Real.pi * ((m * s : ℕ) : ℝ) / (M : ℝ) - 2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ) =
        2 * Real.pi * ((m : ℝ) * (((s : ℤ) - (t : ℤ) : ℤ) : ℝ)) / (M : ℝ) := by push_cast; ring
    have hcs := Real.cos_sub (2 * Real.pi * ((m * s : ℕ) : ℝ) / (M : ℝ))
      (2 * Real.pi * ((m * t : ℕ) : ℝ) / (M : ℝ))
    rw [hdiff] at hcs; linear_combination -(g s * g t) * hcs
  rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ s ∈ Finset.range M, ∑ m ∈ Finset.range M, ∑ t ∈ Finset.range M,
        g s * g t * Real.cos (2 * Real.pi * ((m : ℝ) * (((s : ℤ) - (t : ℤ) : ℤ) : ℝ)) / (M : ℝ)) =
      (M : ℝ) * g s ^ 2 := by
    intro s hs; rw [Finset.sum_comm]
    have hst : ∀ t ∈ Finset.range M, ∑ m ∈ Finset.range M,
          g s * g t * Real.cos (2 * Real.pi * ((m : ℝ) * (((s : ℤ) - (t : ℤ) : ℤ) : ℝ)) / (M : ℝ)) =
        if t = s then (M : ℝ) * g s ^ 2 else 0 := by
      intro t ht; rw [← Finset.mul_sum]
      by_cases hts : t = s
      · subst hts
        simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
      · simp only [hts, ↓reduceIte]
        have hnd : ¬ (M : ℤ) ∣ ((s : ℤ) - (t : ℤ)) := by
          rintro ⟨k, hk⟩
          have hs' := Finset.mem_range.mp hs; have ht' := Finset.mem_range.mp ht
          have hk0 : k = 0 := by nlinarith
          rw [hk0, mul_zero] at hk; exact hts (by omega)
        have hdir := sum_cos_shift_dirichlet M hM ((s : ℤ) - (t : ℤ)) hnd 0
        simp only [zero_add] at hdir; rw [hdir, mul_zero]
    rw [Finset.sum_congr rfl hst]
    simp only [Finset.sum_ite_eq', hs, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  field_simp [hMne]



/-!
## Section 1: `[ML3A / ML1]` Multiplicative Mellin Transform on `U_3(L) = ⟨2⟩`,
## Exact Conductor-Shell Parseval, & FORMAL BARRIER `#57` (Unitary + Preconditioned `√3` Spike)
-/

/-- Pure-`ℝ` multiplicative Mellin cosine coefficient on `U_3(L) = ⟨2⟩` (`N_L = 2 * 3^(L - 1)`). -/
noncomputable def mCos (L : ℕ) (f : ZMod (3 ^ L) → ℝ) (m : ℕ) : ℝ :=
  ((2 * 3 ^ (L - 1) : ℝ)⁻¹) *
    ∑ t ∈ Finset.range (2 * 3 ^ (L - 1)),
      ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ L)) ^ t)) *
        Real.cos (2 * Real.pi * ((m * t : ℕ) : ℝ) / (2 * 3 ^ (L - 1) : ℝ))

/-- Pure-`ℝ` multiplicative Mellin sine coefficient on `U_3(L) = ⟨2⟩` (`N_L = 2 * 3^(L - 1)`). -/
noncomputable def mSin (L : ℕ) (f : ZMod (3 ^ L) → ℝ) (m : ℕ) : ℝ :=
  ((2 * 3 ^ (L - 1) : ℝ)⁻¹) *
    ∑ t ∈ Finset.range (2 * 3 ^ (L - 1)),
      ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ L)) ^ t)) *
        Real.sin (2 * Real.pi * ((m * t : ℕ) : ℝ) / (2 * 3 ^ (L - 1) : ℝ))

/-- Pure-`ℝ` multiplicative Mellin squared magnitude `|M̂_f(m)|^2 = mCos^2 + mSin^2`. -/
noncomputable def mMagSq (L : ℕ) (f : ZMod (3 ^ L) → ℝ) (m : ℕ) : ℝ :=
  mCos L f m ^ 2 + mSin L f m ^ 2

/-- Mellin `rhs`-preconditioning operator `(I - q U_2) f (u) = f(u) - q * f(2 u)`. -/
noncomputable def mellinPrecond (q : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (u : ZMod (3 ^ N)) : ℝ :=
  f u - q * f (2 * u)

open Classical in
/-- Exact discrete logarithm base `2` on `U_3(L)` (`0` on `S_0`). -/
noncomputable def dlog2Three (L : ℕ) (u : ZMod (3 ^ L)) : ℕ :=
  if h : ∃ t ∈ Finset.range (2 * 3 ^ (L - 1)), (2 : ZMod (3 ^ L)) ^ t = u then
    Classical.choose h
  else 0

/-- Single primitive Mellin character `χ_1(2^t) = cos(2 π t / (2 * 3^(L - 1)))` (`0` on `S_0`). -/
noncomputable def chi1Mellin (L : ℕ) (u : ZMod (3 ^ L)) : ℝ :=
  if u.val % 3 = 0 then 0
  else Real.cos (2 * Real.pi * (dlog2Three L u : ℝ) / (2 * 3 ^ (L - 1) : ℝ))

private lemma dlog2Three_two_pow (L : ℕ) (hL : 1 ≤ L) (t : ℕ) (ht : t < 2 * 3 ^ (L - 1)) :
    dlog2Three L ((2 : ZMod (3 ^ L)) ^ t) = t := by
  have hex : ∃ s ∈ Finset.range (2 * 3 ^ (L - 1)), (2 : ZMod (3 ^ L)) ^ s = (2 : ZMod (3 ^ L)) ^ t :=
    ⟨t, Finset.mem_range.mpr ht, rfl⟩
  unfold dlog2Three; simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  exact (two_pow_image_eq_unitSet3 L hL).2 hspec.1 (Finset.mem_range.mpr ht) hspec.2

private lemma chi1Mellin_two_pow (L : ℕ) (hL : 1 ≤ L) (t : ℕ) :
    chi1Mellin L ((2 : ZMod (3 ^ L)) ^ t) =
      Real.cos (2 * Real.pi * (t : ℝ) / (2 * 3 ^ (L - 1) : ℝ)) := by
  set N := 2 * 3 ^ (L - 1)
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hmem : (2 : ZMod (3 ^ L)) ^ t ∈ unitSet3 L := by
    unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : (2 : ZMod (3 ^ L)) ^ t = ((2 ^ t : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    exact two_pow_mod3_ne_zero t
  have hne0 : ((2 : ZMod (3 ^ L)) ^ t).val % 3 ≠ 0 := (Finset.mem_filter.mp hmem).2
  have hper : (2 : ZMod (3 ^ L)) ^ N = 1 := by
    have h1 := (two_pow_mod_three_pow_eq_one_iff L hL N).mpr (dvd_refl N)
    apply ZMod.val_injective (3 ^ L)
    have h1_lt : 1 < 3 ^ L := by
      have : 3 ^ 1 ≤ 3 ^ L := Nat.pow_le_pow_right (by decide) hL; omega
    have hcast : (2 : ZMod (3 ^ L)) ^ N = ((2 ^ N : ℕ) : ZMod (3 ^ L)) := by push_cast; rfl
    have h1v : (1 : ZMod (3 ^ L)).val = 1 := by
      have e : (1 : ZMod (3 ^ L)) = ((1 : ℕ) : ZMod (3 ^ L)) := by norm_num
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]
    rw [hcast, ZMod.val_natCast, h1, h1v]
  have hpow_mod : (2 : ZMod (3 ^ L)) ^ t = (2 : ZMod (3 ^ L)) ^ (t % N) := by
    have hdm : t = N * (t / N) + t % N := (Nat.div_add_mod t N).symm
    conv_lhs => rw [hdm]
    rw [pow_add, pow_mul, hper, one_pow, one_mul]
  unfold chi1Mellin; simp only [hne0, ↓reduceIte]
  rw [hpow_mod, dlog2Three_two_pow L hL (t % N) (Nat.mod_lt t hN_pos)]
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hNcast : (2 * 3 ^ (L - 1) : ℝ) = (N : ℝ) := by dsimp only [N]; push_cast; rfl
  rw [hNcast]
  have hdmR : (t : ℝ) = ((t % N : ℕ) : ℝ) + ((t / N : ℕ) : ℝ) * (N : ℝ) := by
    have := Nat.div_add_mod t N
    have hR : (N : ℝ) * ((t / N : ℕ) : ℝ) + ((t % N : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast this
    linarith
  have hcast_q : (((t / N : ℕ) : ℤ) : ℝ) = ((t / N : ℕ) : ℝ) := Int.cast_natCast _
  have hang : 2 * Real.pi * (t : ℝ) / (N : ℝ) =
      2 * Real.pi * ((t % N : ℕ) : ℝ) / (N : ℝ) + (((t / N : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hcast_q, hdmR]; field_simp [hNne]
  rw [hang, cos_two_pi_int_mul_add]

private lemma meanSq3_eq_two_thirds_meanSqUnit (L : ℕ) (hL : 1 ≤ L) (f : ZMod (3 ^ L) → ℝ)
    (hs0 : ∀ y : ZMod (3 ^ L), y.val % 3 = 0 → f y = 0) :
    meanSq3 L f = (2 / 3 : ℝ) * meanSqUnit L f := by
  unfold meanSq3 meanSqUnit
  have hsum : ∑ x : ZMod (3 ^ L), f x ^ 2 = ∑ u ∈ unitSet3 L, f u ^ 2 := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have hy0 : y.val % 3 = 0 := by
      by_contra hne
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
    rw [hs0 y hy0]; ring
  rw [hsum]
  have h3s : (3 : ℝ) ^ L = 3 * (3 : ℝ) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ' (3 : ℝ) (L - 1)]
  rw [h3s]
  have hne : (3 : ℝ) ^ (L - 1) ≠ 0 := by positivity
  field_simp [hne]

private lemma mellin_parseval_exact (L : ℕ) (hL : 1 ≤ L) (f : ZMod (3 ^ L) → ℝ)
    (hs0 : ∀ y : ZMod (3 ^ L), y.val % 3 = 0 → f y = 0) :
    ∑ m ∈ Finset.range (2 * 3 ^ (L - 1)), mMagSq L f m = (2 / 3 : ℝ) * meanSq3 L f := by
  set N := 2 * 3 ^ (L - 1)
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hNcast : (2 * 3 ^ (L - 1) : ℝ) = (N : ℝ) := by dsimp only [N]; push_cast; rfl
  have hp := discrete_parseval_range N hN_pos (fun t => (2 / 3 : ℝ) * f ((2 : ZMod (3 ^ L)) ^ t))
  have hlhs : ∑ m ∈ Finset.range N, mMagSq L f m =
      ∑ m ∈ Finset.range N,
        (((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ L)) ^ t)) *
            Real.cos (2 * Real.pi * ((m * t : ℕ) : ℝ) / (N : ℝ))) ^ 2 +
         ((N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ L)) ^ t)) *
            Real.sin (2 * Real.pi * ((m * t : ℕ) : ℝ) / (N : ℝ))) ^ 2) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold mMagSq mCos mSin; rw [hNcast]
  rw [hlhs, hp]
  have hsum_t : ∑ t ∈ Finset.range N, ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ L)) ^ t)) ^ 2 =
      (4 / 9 : ℝ) * ∑ u ∈ unitSet3 L, f u ^ 2 := by
    have hpt : ∀ t ∈ Finset.range N, ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ L)) ^ t)) ^ 2 =
        (4 / 9 : ℝ) * f ((2 : ZMod (3 ^ L)) ^ t) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hbij := two_pow_image_eq_unitSet3 L hL
    rw [← hbij.1, Finset.sum_image (fun a ha b hb hab => hbij.2 ha hb hab)]
  rw [hsum_t, meanSq3_eq_two_thirds_meanSqUnit L hL f hs0]
  unfold meanSqUnit; rw [hNcast]; ring

/-- Key `3`-adic Mellin fiber-shift lemma: for `k ≥ 1`, `N' = 2 * 3^(k - 1)`, as `j` runs over
`{0, 1, 2}`, `(2 : ZMod (3 ^ (k + 1))) ^ (t + j * N')` permutes the EXACT `3`-fiber above `2^t (mod 3^k)`. -/
private lemma two_pow_mellin_fiber_perm (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ∃ (x : ZMod (3 ^ k)) (q b : ℕ), b % 3 ≠ 0 ∧
      x = projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ t) ∧
      ∀ j : ℕ, j < 3 →
        (2 : ZMod (3 ^ (k + 1))) ^ (t + j * (2 * 3 ^ (k - 1))) =
          ((x.val + ((q + b * j) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
  let M' := 3 ^ k
  have hM'_pos : 0 < M' := pow_pos (by decide) k
  let N' := 2 * 3 ^ (k - 1)
  rcases four_pow_three_pow_lte (k - 1) with ⟨a, ha, hamod⟩
  have h2N' : 2 ^ N' = 1 + a * M' := by
    have h1 : 2 ^ N' = 4 ^ (3 ^ (k - 1)) := by dsimp only [N']; rw [pow_mul]; norm_num
    rw [h1, ha, show k - 1 + 1 = k by omega]
  let u0 : ZMod (3 ^ (k + 1)) := (2 : ZMod (3 ^ (k + 1))) ^ t
  let x : ZMod (3 ^ k) := projMod3 k u0
  let q := u0.val / M'
  have hx_val : x.val = u0.val % M' := by
    dsimp only [x, M']; unfold projMod3
    conv_lhs => rw [← ZMod.natCast_zmod_val u0]
    rw [map_natCast, ZMod.val_natCast]
  have hu0_dm : u0.val = x.val + q * M' := by
    dsimp only [q]; rw [hx_val]; have := Nat.div_add_mod u0.val M'; linarith
  have hu0_ne : u0.val % 3 ≠ 0 := by
    have hcast : u0 = ((2 ^ t : ℕ) : ZMod (3 ^ (k + 1))) := by dsimp only [u0]; push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    exact two_pow_mod3_ne_zero t
  have hb_ne : (u0.val * a) % 3 ≠ 0 := by
    intro h0
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h0) with hd | hd
    · exact hu0_ne (Nat.mod_eq_zero_of_dvd hd)
    · exact hamod (Nat.mod_eq_zero_of_dvd hd)
  refine ⟨x, q, u0.val * a, hb_ne, rfl, fun j hj => ?_⟩
  have hM'sq : 3 ^ (k + 1) ∣ M' * M' := by
    have h1 : M' * M' = 3 ^ (2 * k) := by dsimp only [M']; rw [← pow_add]; congr 1; omega
    rw [h1]; exact pow_dvd_pow 3 (by omega)
  have h2N'_pow : ((2 ^ (j * N') : ℕ) : ZMod (3 ^ (k + 1))) =
      ((1 + j * a * M' : ℕ) : ZMod (3 ^ (k + 1))) := by
    rw [mul_comm j N', pow_mul, h2N']
    interval_cases j
    · simp
    · simp
    · have hexp : (1 + a * M') ^ 2 = (1 + 2 * a * M') + a ^ 2 * (M' * M') := by ring
      rw [hexp, Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hM'sq, mul_zero, add_zero]
  have h3M' : 3 ^ (k + 1) = 3 * M' := pow_succ' 3 k
  calc (2 : ZMod (3 ^ (k + 1))) ^ (t + j * N')
      = u0 * ((2 ^ (j * N') : ℕ) : ZMod (3 ^ (k + 1))) := by
          change (2 : ZMod (3 ^ (k + 1))) ^ (t + j * N') =
            (2 : ZMod (3 ^ (k + 1))) ^ t * ((2 ^ (j * N') : ℕ) : ZMod (3 ^ (k + 1)))
          push_cast; exact pow_add (2 : ZMod (3 ^ (k + 1))) t (j * N')
    _ = ((u0.val : ℕ) : ZMod (3 ^ (k + 1))) * ((1 + j * a * M' : ℕ) : ZMod (3 ^ (k + 1))) := by
          rw [ZMod.natCast_zmod_val, h2N'_pow]
    _ = ((x.val + (q + u0.val * a * j) * M' : ℕ) : ZMod (3 ^ (k + 1))) := by
          have hnat : u0.val * (1 + j * a * M') = x.val + (q + u0.val * a * j) * M' := by
            calc u0.val * (1 + j * a * M') = u0.val + u0.val * (j * a * M') := by ring
              _ = (x.val + q * M') + u0.val * (j * a * M') := by rw [← hu0_dm]
              _ = x.val + (q + u0.val * a * j) * M' := by ring
          rw [← Nat.cast_mul, hnat]
    _ = ((x.val + ((q + u0.val * a * j) % 3) * M' : ℕ) : ZMod (3 ^ (k + 1))) := by
          have hdm3 : q + u0.val * a * j = 3 * ((q + u0.val * a * j) / 3) + (q + u0.val * a * j) % 3 :=
            (Nat.div_add_mod _ 3).symm
          have hnat : x.val + (q + u0.val * a * j) * M' =
              3 ^ (k + 1) * ((q + u0.val * a * j) / 3) + (x.val + ((q + u0.val * a * j) % 3) * M') := by
            calc x.val + (q + u0.val * a * j) * M'
                = x.val + (3 * ((q + u0.val * a * j) / 3) + (q + u0.val * a * j) % 3) * M' := by rw [← hdm3]
              _ = (3 * M') * ((q + u0.val * a * j) / 3) + (x.val + ((q + u0.val * a * j) % 3) * M') := by ring
              _ = 3 ^ (k + 1) * ((q + u0.val * a * j) / 3) + (x.val + ((q + u0.val * a * j) % 3) * M') := by
                  rw [← h3M']
          rw [hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

private lemma sum_range_three_mul (N' : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range (3 * N'), g t =
      ∑ s ∈ Finset.range N', ∑ j ∈ Finset.range 3, g (s + j * N') := by
  have hbij : Finset.range (3 * N') =
      (Finset.range N' ×ˢ Finset.range 3).image (fun p : ℕ × ℕ => p.1 + p.2 * N') := by
    ext t; simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product]
    constructor
    · intro ht
      have hpos : 0 < N' := by
        by_contra h0; have : N' = 0 := by omega
        subst this; omega
      have hq : t / N' < 3 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      refine ⟨(t % N', t / N'), ⟨Nat.mod_lt t hpos, hq⟩, ?_⟩
      have := Nat.div_add_mod t N'; linarith
    · rintro ⟨⟨s, j⟩, ⟨hs, hj⟩, rfl⟩
      nlinarith
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2 * N') (Finset.range N' ×ˢ Finset.range 3 : Finset (ℕ × ℕ)) := by
    rintro ⟨s1, j1⟩ h1 ⟨s2, j2⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at h1 h2
    dsimp only at heq
    have hpos : 0 < N' := by omega
    have hs : s1 = s2 := by
      have hm := congrArg (· % N') heq
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hm
      exact hm
    have hj : j1 = j2 := Nat.eq_of_mul_eq_mul_right hpos (by omega)
    exact Prod.ext hs hj
  rw [hbij, Finset.sum_image hinj, Finset.sum_product]

private lemma mellin_proj_zero_on_prim (k : ℕ) (hk : 1 ≤ k)
    (g : ZMod (3 ^ k) → ℝ) (m : ℕ) (hm : m % 3 ≠ 0) :
    mCos (k + 1) (fun y => g (projMod3 k y)) m = 0 ∧
    mSin (k + 1) (fun y => g (projMod3 k y)) m = 0 := by
  let N' := 2 * 3 ^ (k - 1)
  have hN'_pos : 0 < N' := by dsimp only [N']; positivity
  have h3N' : 2 * 3 ^ (k + 1 - 1) = 3 * N' := by
    dsimp only [N']; rw [Nat.add_sub_cancel]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ' 3 (k - 1)]
    ring
  have hnd : ¬ ((3 : ℕ) : ℤ) ∣ (m : ℤ) := by intro h; have : 3 ∣ m := Int.ofNat_dvd.mp h; omega
  have h3R : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have hproj_eq : ∀ (s j : ℕ), j < 3 →
      projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N')) =
        projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ s) := fun s j hj => by
    rcases two_pow_mellin_fiber_perm k hk s with ⟨x, q, b, _, hx, hperm⟩
    rw [hperm j hj, projMod3_fiber_lift, hx]
  have hN'ne : (N' : ℝ) ≠ 0 := by positivity
  have h3N'R : (2 * 3 ^ (k + 1 - 1) : ℝ) = 3 * (N' : ℝ) := by
    have : ((2 * 3 ^ (k + 1 - 1) : ℕ) : ℝ) = ((3 * N' : ℕ) : ℝ) := by exact_mod_cast h3N'
    push_cast at this; exact this
  constructor
  · unfold mCos; rw [h3N', sum_range_three_mul N', h3N'R]
    have hzero : ∀ s ∈ Finset.range N',
        ∑ j ∈ Finset.range 3,
          ((2 / 3 : ℝ) * g (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N')))) *
            Real.cos (2 * Real.pi * ((m * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ))) = 0 := by
      intro s _
      have hpt : ∀ j ∈ Finset.range 3,
          ((2 / 3 : ℝ) * g (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N')))) *
            Real.cos (2 * Real.pi * ((m * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ))) =
          ((2 / 3 : ℝ) * g (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ s))) *
            Real.cos (2 * Real.pi * ((m * s : ℕ) : ℝ) / (3 * (N' : ℝ)) +
              2 * Real.pi * ((j : ℝ) * (m : ℝ)) / 3) := fun j hj => by
        rw [hproj_eq s j (Finset.mem_range.mp hj)]; congr 2
        push_cast; field_simp [hN'ne]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have hdir := sum_cos_shift_dirichlet 3 (by decide) (m : ℤ) hnd
        (2 * Real.pi * ((m * s : ℕ) : ℝ) / (3 * (N' : ℝ)))
      rw [h3R] at hdir; simp only [Int.cast_natCast] at hdir; rw [hdir, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · unfold mSin; rw [h3N', sum_range_three_mul N', h3N'R]
    have hzero : ∀ s ∈ Finset.range N',
        ∑ j ∈ Finset.range 3,
          ((2 / 3 : ℝ) * g (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N')))) *
            Real.sin (2 * Real.pi * ((m * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ))) = 0 := by
      intro s _
      have hpt : ∀ j ∈ Finset.range 3,
          ((2 / 3 : ℝ) * g (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N')))) *
            Real.sin (2 * Real.pi * ((m * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ))) =
          ((2 / 3 : ℝ) * g (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ s))) *
            Real.sin (2 * Real.pi * ((m * s : ℕ) : ℝ) / (3 * (N' : ℝ)) +
              2 * Real.pi * ((j : ℝ) * (m : ℝ)) / 3) := fun j hj => by
        rw [hproj_eq s j (Finset.mem_range.mp hj)]; congr 2
        push_cast; field_simp [hN'ne]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have hdir := sum_sin_shift_dirichlet 3 (by decide) (m : ℤ) hnd
        (2 * Real.pi * ((m * s : ℕ) : ℝ) / (3 * (N' : ℝ)))
      rw [h3R] at hdir; simp only [Int.cast_natCast] at hdir; rw [hdir, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma mellin_fiberZero_zero_on_mult3 (k : ℕ) (hk : 1 ≤ k)
    (f : ZMod (3 ^ (k + 1)) → ℝ) (havg : ∀ x : ZMod (3 ^ k), avgFiber3 k f x = 0)
    (m : ℕ) (hm : m % 3 = 0) :
    mCos (k + 1) f m = 0 ∧ mSin (k + 1) f m = 0 := by
  let N' := 2 * 3 ^ (k - 1)
  have hN'_pos : 0 < N' := by dsimp only [N']; positivity
  have hN'ne : (N' : ℝ) ≠ 0 := by positivity
  have h3N' : 2 * 3 ^ (k + 1 - 1) = 3 * N' := by
    dsimp only [N']; rw [Nat.add_sub_cancel]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ' 3 (k - 1)]
    ring
  have h3N'R : (2 * 3 ^ (k + 1 - 1) : ℝ) = 3 * (N' : ℝ) := by
    have : ((2 * 3 ^ (k + 1 - 1) : ℕ) : ℝ) = ((3 * N' : ℕ) : ℝ) := by exact_mod_cast h3N'
    push_cast at this; exact this
  rcases Nat.dvd_of_mod_eq_zero hm with ⟨c, rfl⟩
  have hsum_f : ∀ s : ℕ, ∑ j ∈ Finset.range 3, f ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N')) = 0 := by
    intro s
    rcases two_pow_mellin_fiber_perm k hk s with ⟨x, q, b, hb, _, hperm⟩
    have hpt : ∀ j ∈ Finset.range 3,
        f ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N')) =
          f (((x.val + ((q + b * j) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) :=
      fun j hj => congrArg f (hperm j (Finset.mem_range.mp hj))
    rw [Finset.sum_congr rfl hpt,
      sum_range_three_perm (fun r => f (((x.val + r * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) q b hb]
    have hx0 := havg x; unfold avgFiber3 at hx0; linarith
  constructor
  · unfold mCos; rw [h3N', sum_range_three_mul N', h3N'R]
    have hzero : ∀ s ∈ Finset.range N',
        ∑ j ∈ Finset.range 3,
          ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N'))) *
            Real.cos (2 * Real.pi * ((3 * c * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ))) = 0 := by
      intro s _
      have hpt : ∀ j ∈ Finset.range 3,
          ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N'))) *
            Real.cos (2 * Real.pi * ((3 * c * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ))) =
          ((2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((c * s : ℕ) : ℝ) / (N' : ℝ))) *
            f ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N')) := fun j _ => by
        have hang : 2 * Real.pi * ((3 * c * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ)) =
            2 * Real.pi * ((c * s : ℕ) : ℝ) / (N' : ℝ) + (((c * j : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; field_simp [hN'ne]
        rw [hang, cos_two_pi_int_mul_add]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hsum_f s, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · unfold mSin; rw [h3N', sum_range_three_mul N', h3N'R]
    have hzero : ∀ s ∈ Finset.range N',
        ∑ j ∈ Finset.range 3,
          ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N'))) *
            Real.sin (2 * Real.pi * ((3 * c * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ))) = 0 := by
      intro s _
      have hpt : ∀ j ∈ Finset.range 3,
          ((2 / 3 : ℝ) * f ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N'))) *
            Real.sin (2 * Real.pi * ((3 * c * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ))) =
          ((2 / 3 : ℝ) * Real.sin (2 * Real.pi * ((c * s : ℕ) : ℝ) / (N' : ℝ))) *
            f ((2 : ZMod (3 ^ (k + 1))) ^ (s + j * N')) := fun j _ => by
        have hang : 2 * Real.pi * ((3 * c * (s + j * N') : ℕ) : ℝ) / (3 * (N' : ℝ)) =
            2 * Real.pi * ((c * s : ℕ) : ℝ) / (N' : ℝ) + (((c * j : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; field_simp [hN'ne]
        rw [hang, sin_two_pi_int_mul_add]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hsum_f s, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma avgFiber3_chi1Mellin (k : ℕ) (hk : 1 ≤ k) (x : ZMod (3 ^ k)) :
    avgFiber3 k (chi1Mellin (k + 1)) x = 0 := by
  by_cases hx0 : x.val % 3 = 0
  · unfold avgFiber3
    have hzero : ∀ j ∈ Finset.range 3,
        chi1Mellin (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 0 := fun j _ => by
      have hm : (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = 0 := by
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
        have h3k : 3 ^ k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
        rw [Nat.add_mod, Nat.mul_mod, h3k, hx0]; simp
      unfold chi1Mellin; simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · -- x ∈ U_3(k), so lift x to u = (x.val : ZMod (3^(k+1))) ∈ U_3(k+1), write u = 2^s
    have hu_mem : ((x.val : ℕ) : ZMod (3 ^ (k + 1))) ∈ unitSet3 (k + 1) := by
      unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : x.val < 3 ^ (k + 1) := lt_trans x.val_lt (by rw [pow_succ' 3 k]; have := pow_pos (by decide : 0 < 3) k; omega)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact hx0
    rw [← (two_pow_image_eq_unitSet3 (k + 1) (by omega)).1] at hu_mem
    rcases Finset.mem_image.mp hu_mem with ⟨s, _, hs_eq⟩
    rcases two_pow_mellin_fiber_perm k hk s with ⟨x', q, b, hb, hx', hperm⟩
    have hxx' : x' = x := by
      rw [hx', hs_eq]
      unfold projMod3; rw [map_natCast, ZMod.natCast_zmod_val]
    subst hxx'
    let N' := 2 * 3 ^ (k - 1)
    have hN'_pos : 0 < N' := by dsimp only [N']; positivity
    have hN'ne : (N' : ℝ) ≠ 0 := by positivity
    have h3N' : 2 * 3 ^ (k + 1 - 1) = 3 * N' := by
      dsimp only [N']; rw [Nat.add_sub_cancel]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ' 3 (k - 1)]
      ring
    have h3N'R : (2 * 3 ^ (k + 1 - 1) : ℝ) = 3 * (N' : ℝ) := by
      have : ((2 * 3 ^ (k + 1 - 1) : ℕ) : ℝ) = ((3 * N' : ℕ) : ℝ) := by exact_mod_cast h3N'
      push_cast at this; exact this
    unfold avgFiber3
    rw [← sum_range_three_perm (fun r => chi1Mellin (k + 1) (((x'.val + r * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) q b hb]
    have hpt : ∀ j ∈ Finset.range 3,
        chi1Mellin (k + 1) (((x'.val + ((q + b * j) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
          Real.cos (2 * Real.pi * (s : ℝ) / (3 * (N' : ℝ)) + 2 * Real.pi * ((j : ℝ) * (1 : ℝ)) / 3) := fun j hj => by
      have h1 := hperm j (Finset.mem_range.mp hj)
      rw [← h1, chi1Mellin_two_pow (k + 1) (by omega), h3N'R]
      congr 1; dsimp only [N']; push_cast; field_simp [hN'ne]
    rw [Finset.sum_congr rfl hpt]
    have hnd : ¬ ((3 : ℕ) : ℤ) ∣ (1 : ℤ) := by decide
    have hdir := sum_cos_shift_dirichlet 3 (by decide) (1 : ℤ) hnd (2 * Real.pi * (s : ℝ) / (3 * (N' : ℝ)))
    have h3R : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3R] at hdir; simp only [Int.cast_one] at hdir; rw [hdir, mul_zero]

private lemma mellinPrecond_stepOp3V_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ)
    (f : ZMod (3 ^ L) → ℝ) (y : ZMod (3 ^ (L + 1))) :
    mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L f) y =
      if y.val % 3 = 2 then
        (3 * p) * f ((((2 : ZMod (3 ^ (L + 1))) * y - 1).val / 3 : ℕ) : ZMod (3 ^ L))
      else 0 := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  set U := resolventP3 q L f
  have h2y_mod : (2 * y).val % 3 = (2 * y.val) % 3 := by
    simpa only [pow_one] using val_mod3_two_pow_mul (L + 1) 1 (by omega) y
  have hy_cases : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
  unfold mellinPrecond stepOp3V
  change liftEP3 1 p L U y - q * liftEP3 1 p L U (2 * y) = _
  rcases hy_cases with h0 | h1 | h2
  · have h20 : (2 * y).val % 3 = 0 := by rw [h2y_mod, Nat.mul_mod, h0]
    unfold liftEP3; simp only [h0, h20, ↓reduceIte]; norm_num
  · have h22 : (2 * y).val % 3 = 2 := by rw [h2y_mod, Nat.mul_mod, h1]
    have hy_ne0 : y.val % 3 ≠ 0 := by omega
    have hy_ne2 : y.val % 3 ≠ 2 := by omega
    have h2y_ne0 : (2 * y).val % 3 ≠ 0 := by omega
    have ha_y : (2 ^ 1 * y.val) % 3 ≠ 1 := by rw [pow_one, Nat.mul_mod, h1]; decide
    have ha_2y : (2 ^ 1 * (2 * y).val) % 3 = 1 := by rw [pow_one, Nat.mul_mod, h22]
    unfold liftEP3; simp only [hy_ne0, hy_ne2, h2y_ne0, ha_y, ha_2y, ↓reduceIte]
    have harg : (2 : ZMod (3 ^ (L + 1))) ^ (1 + 1) * y - 1 =
        (2 : ZMod (3 ^ (L + 1))) ^ 1 * (2 * y) - 1 := by ring
    rw [harg]; dsimp only [q]; ring
  · have h21 : (2 * y).val % 3 = 1 := by rw [h2y_mod, Nat.mul_mod, h2]
    have h2y_ne0 : (2 * y).val % 3 ≠ 0 := by omega
    have ha_y : (2 ^ 1 * y.val) % 3 = 1 := by rw [pow_one, Nat.mul_mod, h2]
    have ha_2y : (2 ^ 1 * (2 * y).val) % 3 ≠ 1 := by rw [pow_one, Nat.mul_mod, h21]; decide
    have h2_ne0 : (2 : ℕ) ≠ 0 := by decide
    unfold liftEP3; simp only [h2, h2_ne0, h2y_ne0, ha_y, ha_2y, ↓reduceIte]
    let x : ZMod (3 ^ L) := ((((2 : ZMod (3 ^ (L + 1))) * y - 1).val / 3 : ℕ) : ZMod (3 ^ L))
    have hy_emb : y = branchEmbThree 1 L x := by
      have hmem : y ∈ Finset.univ.filter (fun z : ZMod (3 ^ (L + 1)) => (2 ^ 1 * z.val) % 3 = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, ha_y⟩
      rw [← branchEmbThree_image_eq_act 1 L] at hmem
      rcases Finset.mem_image.mp hmem with ⟨x0, _, rfl⟩
      have hx0 : x = x0 := by
        dsimp only [x]; unfold branchEmbThree
        have hpow : (2 : ZMod (3 ^ (L + 1))) *
            ((inv2Three (L + 1)) ^ 1 * ((3 * x0.val + 1 : ℕ) : ZMod (3 ^ (L + 1)))) - 1 =
            ((3 * x0.val : ℕ) : ZMod (3 ^ (L + 1))) := by
          rw [pow_one, ← mul_assoc, two_mul_inv2Three, one_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        have hlt : 3 * x0.val < 3 ^ (L + 1) := by have := x0.val_lt; rw [pow_succ']; omega
        rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
      rw [hx0]
    have hx_t4 : ((((2 : ZMod (3 ^ (L + 1))) ^ (1 + 1) * (2 * y) - 1).val / 3 : ℕ) : ZMod (3 ^ L)) =
        t4Map3 L x := by
      rw [hy_emb]; unfold branchEmbThree t4Map3
      have hpow : (2 : ZMod (3 ^ (L + 1))) ^ (1 + 1) *
          (2 * ((inv2Three (L + 1)) ^ 1 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (L + 1))))) - 1 =
          ((3 * (4 * x.val + 1) : ℕ) : ZMod (3 ^ (L + 1))) := by
        have h1 : (2 : ZMod (3 ^ (L + 1))) ^ (1 + 1) *
            (2 * ((inv2Three (L + 1)) ^ 1 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (L + 1))))) =
            4 * (((2 : ZMod (3 ^ (L + 1))) * inv2Three (L + 1)) *
              ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (L + 1)))) := by ring
        rw [h1, two_mul_inv2Three, one_mul]; push_cast; ring
      rw [hpow, ZMod.val_natCast, pow_succ' 3 L, Nat.mul_mod_mul_left,
        Nat.mul_div_right _ (by decide)]
      apply ZMod.val_injective (3 ^ L)
      have hR : (4 : ZMod (3 ^ L)) * x + 1 = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ L)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        push_cast; rfl
      rw [hR]; simp only [ZMod.val_natCast, Nat.mod_mod]
    have hpow1 : (2 : ZMod (3 ^ (L + 1))) ^ 1 = 2 := pow_one _
    rw [hx_t4, hpow1]
    have hres := resolventP3_eq q hq0 hq1 L f x
    change U x - q ^ 2 * U (t4Map3 L x) = f x at hres
    dsimp only [q] at hres ⊢
    change 3 * p * U x - (1 - p) * (3 * p * (1 - p) * U (t4Map3 L x)) = 3 * p * f x
    linear_combination (3 * p) * hres

private lemma meanSqUnit_mellinPrecond_stepOp3V (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ) (hL : 1 ≤ L)
    (f : ZMod (3 ^ L) → ℝ) (hs0 : ∀ y : ZMod (3 ^ L), y.val % 3 = 0 → f y = 0) :
    meanSqUnit (L + 1) (mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L f)) =
      3 * p ^ 2 * meanSqUnit L f := by
  have hS2 : Finset.univ.filter (fun y : ZMod (3 ^ (L + 1)) => y.val % 3 = 2) =
      Finset.univ.image (branchEmbThree 1 L) := by
    rw [branchEmbThree_image_eq_act 1 L]
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_one]; omega
  unfold meanSqUnit
  have hsum : ∑ u ∈ unitSet3 (L + 1), mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L f) u ^ 2 =
      ∑ u ∈ Finset.univ.filter (fun y : ZMod (3 ^ (L + 1)) => y.val % 3 = 2),
        mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L f) u ^ 2 := by
    symm; apply Finset.sum_subset
    · intro u hu; unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
    · intro u _ hnot
      have hne2 : u.val % 3 ≠ 2 := fun h2 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2⟩)
      rw [mellinPrecond_stepOp3V_eq p hp0 hp1 L f u]; simp only [hne2, ↓reduceIte]; ring
  rw [hsum, hS2, Finset.sum_image (fun a _ b _ h => branchEmbThree_inj 1 L h)]
  have hpt : ∀ x : ZMod (3 ^ L),
      mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L f) (branchEmbThree 1 L x) ^ 2 =
        (9 * p ^ 2) * f x ^ 2 := by
    intro x
    have hmem : branchEmbThree 1 L x ∈ Finset.univ.filter (fun y : ZMod (3 ^ (L + 1)) => y.val % 3 = 2) := by
      rw [hS2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have h2 : (branchEmbThree 1 L x).val % 3 = 2 := (Finset.mem_filter.mp hmem).2
    rw [mellinPrecond_stepOp3V_eq p hp0 hp1 L f (branchEmbThree 1 L x)]
    simp only [h2, ↓reduceIte]
    have hpre : ((((2 : ZMod (3 ^ (L + 1))) * branchEmbThree 1 L x - 1).val / 3 : ℕ) : ZMod (3 ^ L)) = x := by
      unfold branchEmbThree
      have hpow : (2 : ZMod (3 ^ (L + 1))) *
          ((inv2Three (L + 1)) ^ 1 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (L + 1)))) - 1 =
          ((3 * x.val : ℕ) : ZMod (3 ^ (L + 1))) := by
        rw [pow_one, ← mul_assoc, two_mul_inv2Three, one_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hlt : 3 * x.val < 3 ^ (L + 1) := by have := x.val_lt; rw [pow_succ']; omega
      rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
    rw [hpre]; ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
  have hunit : ∑ x : ZMod (3 ^ L), f x ^ 2 = ∑ u ∈ unitSet3 L, f u ^ 2 := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have hy0 : y.val % 3 = 0 := by
      by_contra hne; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
    rw [hs0 y hy0]; ring
  rw [hunit, Nat.add_sub_cancel]
  have h3s : (3 : ℝ) ^ L = 3 * (3 : ℝ) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ' (3 : ℝ) (L - 1)]
  rw [h3s]
  have hne : (3 : ℝ) ^ (L - 1) ≠ 0 := by positivity
  field_simp [hne]; norm_num

private lemma meanSqUnit_mellinPrecond_chi1 (p : ℝ) (L : ℕ) (hL : 2 ≤ L) :
    meanSqUnit L (chi1Mellin L) = 1 / 2 ∧
    meanSqUnit L (mellinPrecond (1 - p) L (chi1Mellin L)) =
      (1 / 2 : ℝ) * (p ^ 2 + 4 * (1 - p) * Real.sin (Real.pi / (2 * 3 ^ (L - 1) : ℝ)) ^ 2) := by
  set N := 2 * 3 ^ (L - 1)
  have hN_ge : 6 ≤ N := by
    dsimp only [N]
    have : 3 ^ 1 ≤ 3 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hN_pos : 0 < N := by omega
  have hNcast : (2 * 3 ^ (L - 1) : ℝ) = (N : ℝ) := by dsimp only [N]; push_cast; rfl
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hbij := two_pow_image_eq_unitSet3 L (by omega)
  have hcos_sq : ∑ t ∈ Finset.range N, Real.cos (2 * Real.pi * (t : ℝ) / (N : ℝ)) ^ 2 = (N : ℝ) / 2 := by
    have hpt : ∀ t ∈ Finset.range N, Real.cos (2 * Real.pi * (t : ℝ) / (N : ℝ)) ^ 2 =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (0 + 2 * Real.pi * ((t : ℝ) * ((2 : ℤ) : ℝ)) / (N : ℝ)) := fun t _ => by
      have h1 := Real.cos_two_mul (2 * Real.pi * (t : ℝ) / (N : ℝ))
      have h2 : 2 * (2 * Real.pi * (t : ℝ) / (N : ℝ)) =
          0 + 2 * Real.pi * ((t : ℝ) * ((2 : ℤ) : ℝ)) / (N : ℝ) := by push_cast; ring
      rw [h2] at h1; linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hnd : ¬ (N : ℤ) ∣ (2 : ℤ) := by
      rintro ⟨k, hk⟩
      have : (N : ℤ) ≥ 6 := by exact_mod_cast hN_ge
      have : k = 0 := by nlinarith
      rw [this, mul_zero] at hk; omega
    rw [sum_cos_shift_dirichlet N hN_pos 2 hnd 0, mul_zero, add_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]; ring
  have hcos_shift : ∑ t ∈ Finset.range N,
      Real.cos (2 * Real.pi * (t : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ)) =
      ((N : ℝ) / 2) * Real.cos (2 * Real.pi / (N : ℝ)) := by
    have hpt : ∀ t ∈ Finset.range N,
        Real.cos (2 * Real.pi * (t : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ)) =
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi / (N : ℝ)) +
          (1 / 2 : ℝ) * Real.cos (2 * Real.pi / (N : ℝ) + 2 * Real.pi * ((t : ℝ) * ((2 : ℤ) : ℝ)) / (N : ℝ)) := fun t _ => by
      have ha := Real.cos_add (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ)) (2 * Real.pi * (t : ℝ) / (N : ℝ))
      have hb := Real.cos_sub (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ)) (2 * Real.pi * (t : ℝ) / (N : ℝ))
      have e1 : 2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ) + 2 * Real.pi * (t : ℝ) / (N : ℝ) =
          2 * Real.pi / (N : ℝ) + 2 * Real.pi * ((t : ℝ) * ((2 : ℤ) : ℝ)) / (N : ℝ) := by push_cast; ring
      have e2 : 2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ) - 2 * Real.pi * (t : ℝ) / (N : ℝ) =
          2 * Real.pi / (N : ℝ) := by push_cast; ring
      rw [e1] at ha; rw [e2] at hb; linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hnd : ¬ (N : ℤ) ∣ (2 : ℤ) := by
      rintro ⟨k, hk⟩
      have : (N : ℤ) ≥ 6 := by exact_mod_cast hN_ge
      have : k = 0 := by nlinarith
      rw [this, mul_zero] at hk; omega
    rw [sum_cos_shift_dirichlet N hN_pos 2 hnd (2 * Real.pi / (N : ℝ)), mul_zero, add_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hcos_sq_shift : ∑ t ∈ Finset.range N, Real.cos (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 = (N : ℝ) / 2 := by
    have hpt : ∀ t ∈ Finset.range N, Real.cos (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (4 * Real.pi / (N : ℝ) + 2 * Real.pi * ((t : ℝ) * ((2 : ℤ) : ℝ)) / (N : ℝ)) := fun t _ => by
      have h1 := Real.cos_two_mul (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ))
      have h2 : 2 * (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ)) =
          4 * Real.pi / (N : ℝ) + 2 * Real.pi * ((t : ℝ) * ((2 : ℤ) : ℝ)) / (N : ℝ) := by push_cast; ring
      rw [h2] at h1; linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hnd : ¬ (N : ℤ) ∣ (2 : ℤ) := by
      rintro ⟨k, hk⟩
      have : (N : ℤ) ≥ 6 := by exact_mod_cast hN_ge
      have : k = 0 := by nlinarith
      rw [this, mul_zero] at hk; omega
    rw [sum_cos_shift_dirichlet N hN_pos 2 hnd (4 * Real.pi / (N : ℝ)), mul_zero, add_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  constructor
  · unfold meanSqUnit
    rw [← hbij.1, Finset.sum_image (fun a ha b hb hab => hbij.2 ha hb hab), hNcast]
    have hpt : ∀ t ∈ Finset.range N, chi1Mellin L ((2 : ZMod (3 ^ L)) ^ t) ^ 2 =
        Real.cos (2 * Real.pi * (t : ℝ) / (N : ℝ)) ^ 2 := fun t _ => by
      rw [chi1Mellin_two_pow L (by omega) t, hNcast]
    rw [Finset.sum_congr rfl hpt, hcos_sq]; field_simp [hNne]
  · unfold meanSqUnit mellinPrecond
    rw [← hbij.1, Finset.sum_image (fun a ha b hb hab => hbij.2 ha hb hab), hNcast]
    have hpt : ∀ t ∈ Finset.range N,
        (chi1Mellin L ((2 : ZMod (3 ^ L)) ^ t) - (1 - p) * chi1Mellin L (2 * (2 : ZMod (3 ^ L)) ^ t)) ^ 2 =
        Real.cos (2 * Real.pi * (t : ℝ) / (N : ℝ)) ^ 2 -
        2 * (1 - p) * (Real.cos (2 * Real.pi * (t : ℝ) / (N : ℝ)) *
          Real.cos (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ))) +
        (1 - p) ^ 2 * Real.cos (2 * Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 := fun t _ => by
      have h2t : 2 * (2 : ZMod (3 ^ L)) ^ t = (2 : ZMod (3 ^ L)) ^ (t + 1) := (pow_succ' _ t).symm
      rw [h2t, chi1Mellin_two_pow L (by omega) t, chi1Mellin_two_pow L (by omega) (t + 1), hNcast]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hcos_sq, hcos_shift, hcos_sq_shift]
    have hcos_sin : Real.cos (2 * Real.pi / (N : ℝ)) = 1 - 2 * Real.sin (Real.pi / (N : ℝ)) ^ 2 := by
      have h1 := Real.cos_two_mul' (Real.pi / (N : ℝ))
      have h2 := Real.sin_sq_add_cos_sq (Real.pi / (N : ℝ))
      have h3 : 2 * (Real.pi / (N : ℝ)) = 2 * Real.pi / (N : ℝ) := by ring
      rw [h3] at h1; linarith
    rw [hcos_sin]; field_simp [hNne]; ring

/-- **Theorem 1.1 (`[ML3A / ML1]` Multiplicative Mellin Conductor-Shell Parseval & FORMAL BARRIER `#57`)**:
1. **Exact `U_3(L) = ⟨2⟩` Bijection (`∀ L ≥ 1`)**: `(Finset.range (2 * 3 ^ (L - 1))).image (2^·) = unitSet3 L`
   injectively (`|U_3(L)| = 2 * 3^(L - 1)`);
2. **Exact Mellin Parseval & Conductor-Shell Parseval (`∀ L ≥ 2, v_min, p ∈ (0, 1)`)**:
   - Full Parseval: `∀ f` vanishing on `S_0`, `∑ m ∈ Finset.range (2 * 3 ^ (L - 1)), mMagSq L f m = (2 / 3) * meanSq3 L f`;
   - Conductor-Shell Parseval: `∑ m ∈ (Finset.range (2 * 3 ^ (L - 1))).filter (fun m => m % 3 ≠ 0), mMagSq L (hP3 v_min p L) m = (2 / 3) * shellL2P3 v_min p (L - 1)`;
3. **FORMAL BARRIER `#57` Part 1 (Unitary `L^2` Isometry)**:
   For ALL `L ≥ 1, p ∈ (0, 1)` and ALL `S_0`-vanishing `f`, the unweighted Mellin operator ratio equals
   the physical `L^2` ratio `meanSq3 (L + 1) (stepOp3V 1 p L f) / meanSq3 L f` identically;
4. **FORMAL BARRIER `#57` Part 2 (Exact Closed-Form Mellin `rhs`-Preconditioned `√3` Spike on `χ_1 ∈ V_L`)**:
   - `chi1Mellin L` vanishes on `S_0` AND satisfies `avgFiber3 (L - 1) (chi1Mellin L) = 0` (`∈ V_L`!);
   - Exact closed form for EVERY `L ≥ 2` and EVERY `p ∈ (0, 1)`:
     `meanSqUnit (L + 1) (mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L (chi1Mellin L))) /
        meanSqUnit L (mellinPrecond (1 - p) L (chi1Mellin L))
      = 3 * p ^ 2 / (p ^ 2 + 4 * (1 - p) * Real.sin (Real.pi / (2 * 3 ^ (L - 1) : ℝ)) ^ 2)`;
   - Asymptotic `√3` Spike: for EVERY `p ∈ (0, 1)` and EVERY `ε > 0`, `∃ L_0 ≥ 2, ∀ L ≥ L_0`,
     `3 - ε < ratio < 3` (norm `→ √3` across ALL `γ`!)! -/
theorem exact_mellin_conductor_shell_parseval_and_formal_barrier_57 :
    (∀ (L : ℕ), 1 ≤ L →
      (Finset.range (2 * 3 ^ (L - 1))).image (fun t => (2 : ZMod (3 ^ L)) ^ t) = unitSet3 L ∧
      Set.InjOn (fun t : ℕ => (2 : ZMod (3 ^ L)) ^ t) (Finset.range (2 * 3 ^ (L - 1)))) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (f : ZMod (3 ^ L) → ℝ),
      (∀ y : ZMod (3 ^ L), y.val % 3 = 0 → f y = 0) →
      ∑ m ∈ Finset.range (2 * 3 ^ (L - 1)), mMagSq L f m = (2 / 3 : ℝ) * meanSq3 L f) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      ∑ m ∈ (Finset.range (2 * 3 ^ k)).filter (fun m => m % 3 ≠ 0),
        mMagSq (k + 1) (hP3 v_min p (k + 1)) m = (2 / 3 : ℝ) * shellL2P3 v_min p k) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (p : ℝ), 0 < p → p < 1 → ∀ (f : ZMod (3 ^ L) → ℝ),
      (∀ y : ZMod (3 ^ L), y.val % 3 = 0 → f y = 0) →
      (∑ m ∈ Finset.range (2 * 3 ^ L), mMagSq (L + 1) (stepOp3V 1 p L f) m) /
        (∑ m ∈ Finset.range (2 * 3 ^ (L - 1)), mMagSq L f m) =
      meanSq3 (L + 1) (stepOp3V 1 p L f) / meanSq3 L f) ∧
    (∀ (k : ℕ), 1 ≤ k →
      (∀ y : ZMod (3 ^ (k + 1)), y.val % 3 = 0 → chi1Mellin (k + 1) y = 0) ∧
      (∀ x : ZMod (3 ^ k), avgFiber3 k (chi1Mellin (k + 1)) x = 0)) ∧
    (∀ (L : ℕ), 2 ≤ L → ∀ (p : ℝ), 0 < p → p < 1 →
      meanSqUnit (L + 1) (mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L (chi1Mellin L))) /
        meanSqUnit L (mellinPrecond (1 - p) L (chi1Mellin L)) =
      3 * p ^ 2 / (p ^ 2 + 4 * (1 - p) * Real.sin (Real.pi / (2 * 3 ^ (L - 1) : ℝ)) ^ 2)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (ε : ℝ), 0 < ε → ∃ L0 : ℕ, 2 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L →
      3 - ε <
        meanSqUnit (L + 1) (mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L (chi1Mellin L))) /
          meanSqUnit L (mellinPrecond (1 - p) L (chi1Mellin L)) ∧
      meanSqUnit (L + 1) (mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L (chi1Mellin L))) /
        meanSqUnit L (mellinPrecond (1 - p) L (chi1Mellin L)) < 3) := by
  have hchi1_s0 : ∀ (L : ℕ) (y : ZMod (3 ^ L)), y.val % 3 = 0 → chi1Mellin L y = 0 := fun L y hy0 => by
    unfold chi1Mellin; simp only [hy0, ↓reduceIte]
  have hexact_ratio : ∀ (L : ℕ), 2 ≤ L → ∀ (p : ℝ), 0 < p → p < 1 →
      meanSqUnit (L + 1) (mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L (chi1Mellin L))) /
        meanSqUnit L (mellinPrecond (1 - p) L (chi1Mellin L)) =
      3 * p ^ 2 / (p ^ 2 + 4 * (1 - p) * Real.sin (Real.pi / (2 * 3 ^ (L - 1) : ℝ)) ^ 2) := by
    intro L hL p hp0 hp1
    have hnum := meanSqUnit_mellinPrecond_stepOp3V p hp0 hp1 L (by omega) (chi1Mellin L) (hchi1_s0 L)
    have hden := meanSqUnit_mellinPrecond_chi1 p L hL
    rw [hnum, hden.1, hden.2]
    have hden_pos : 0 < p ^ 2 + 4 * (1 - p) * Real.sin (Real.pi / (2 * 3 ^ (L - 1) : ℝ)) ^ 2 := by
      have h1 : 0 ≤ 4 * (1 - p) * Real.sin (Real.pi / (2 * 3 ^ (L - 1) : ℝ)) ^ 2 := by
        have : 0 ≤ 1 - p := by linarith
        positivity
      nlinarith [sq_pos_of_pos hp0]
    field_simp [ne_of_gt hden_pos]
  refine ⟨two_pow_image_eq_unitSet3, mellin_parseval_exact, ?_, ?_, ?_, hexact_ratio, ?_⟩
  · -- Conductor-Shell Parseval
    intro v_min p hp0 hp1 k hk
    have hs0_d : ∀ y : ZMod (3 ^ (k + 1)), y.val % 3 = 0 → deltaYP3 v_min p k y = 0 := fun y hy0 => by
      unfold deltaYP3
      have hy_proj : (projMod3 k y).val % 3 = 0 := by
        unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val y]
        rw [map_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hy0
      rw [hP3_zero_on_s0 v_min p k y hy0]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hP3_zero_on_s0 v_min p m (projMod3 (m + 1) y) hy_proj, sub_self]
    have havg_d : ∀ x : ZMod (3 ^ k), avgFiber3 k (deltaYP3 v_min p k) x = 0 := fun x => by
      unfold avgFiber3 deltaYP3
      have hpt : ∀ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
            hP3 v_min p k (projMod3 k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) =
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) - hP3 v_min p k x :=
        fun j _ => by rw [projMod3_fiber_lift]
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_sub]
      have h1 := avgFiber3_hP3 v_min p hp0 hp1 k x; unfold avgFiber3 at h1; linarith
    have hprim_eq : ∀ m ∈ (Finset.range (2 * 3 ^ k)).filter (fun m => m % 3 ≠ 0),
        mMagSq (k + 1) (hP3 v_min p (k + 1)) m = mMagSq (k + 1) (deltaYP3 v_min p k) m := by
      intro m hm
      have hne3 : m % 3 ≠ 0 := (Finset.mem_filter.mp hm).2
      have h0 := mellin_proj_zero_on_prim k hk (hP3 v_min p k) m hne3
      have hc : mCos (k + 1) (deltaYP3 v_min p k) m =
          mCos (k + 1) (hP3 v_min p (k + 1)) m - mCos (k + 1) (fun y => hP3 v_min p k (projMod3 k y)) m := by
        unfold mCos deltaYP3
        have hpt : ∀ t ∈ Finset.range (2 * 3 ^ (k + 1 - 1)),
            (2 / 3 : ℝ) * (hP3 v_min p (k + 1) ((2 : ZMod (3 ^ (k + 1))) ^ t) -
              hP3 v_min p k (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ t))) *
              Real.cos (2 * Real.pi * ((m * t : ℕ) : ℝ) / (2 * 3 ^ (k + 1 - 1) : ℝ)) =
            (2 / 3 : ℝ) * hP3 v_min p (k + 1) ((2 : ZMod (3 ^ (k + 1))) ^ t) *
              Real.cos (2 * Real.pi * ((m * t : ℕ) : ℝ) / (2 * 3 ^ (k + 1 - 1) : ℝ)) -
            (2 / 3 : ℝ) * hP3 v_min p k (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ t)) *
              Real.cos (2 * Real.pi * ((m * t : ℕ) : ℝ) / (2 * 3 ^ (k + 1 - 1) : ℝ)) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, mul_sub]
      have hs : mSin (k + 1) (deltaYP3 v_min p k) m =
          mSin (k + 1) (hP3 v_min p (k + 1)) m - mSin (k + 1) (fun y => hP3 v_min p k (projMod3 k y)) m := by
        unfold mSin deltaYP3
        have hpt : ∀ t ∈ Finset.range (2 * 3 ^ (k + 1 - 1)),
            (2 / 3 : ℝ) * (hP3 v_min p (k + 1) ((2 : ZMod (3 ^ (k + 1))) ^ t) -
              hP3 v_min p k (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ t))) *
              Real.sin (2 * Real.pi * ((m * t : ℕ) : ℝ) / (2 * 3 ^ (k + 1 - 1) : ℝ)) =
            (2 / 3 : ℝ) * hP3 v_min p (k + 1) ((2 : ZMod (3 ^ (k + 1))) ^ t) *
              Real.sin (2 * Real.pi * ((m * t : ℕ) : ℝ) / (2 * 3 ^ (k + 1 - 1) : ℝ)) -
            (2 / 3 : ℝ) * hP3 v_min p k (projMod3 k ((2 : ZMod (3 ^ (k + 1))) ^ t)) *
              Real.sin (2 * Real.pi * ((m * t : ℕ) : ℝ) / (2 * 3 ^ (k + 1 - 1) : ℝ)) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, mul_sub]
      rw [h0.1, sub_zero] at hc; rw [h0.2, sub_zero] at hs
      unfold mMagSq; rw [hc, hs]
    rw [Finset.sum_congr rfl hprim_eq]
    have hfull : ∑ m ∈ (Finset.range (2 * 3 ^ k)).filter (fun m => m % 3 ≠ 0),
          mMagSq (k + 1) (deltaYP3 v_min p k) m =
        ∑ m ∈ Finset.range (2 * 3 ^ k), mMagSq (k + 1) (deltaYP3 v_min p k) m := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m hm hnot
      have hm3 : m % 3 = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hm, hne⟩)
      have h0 := mellin_fiberZero_zero_on_mult3 k hk (deltaYP3 v_min p k) havg_d m hm3
      unfold mMagSq; rw [h0.1, h0.2]; ring
    rw [hfull]
    have hp := mellin_parseval_exact (k + 1) (by omega) (deltaYP3 v_min p k) hs0_d
    rw [Nat.add_sub_cancel] at hp
    rw [hp]; rfl
  · -- Barrier #57 Part 1: Unitary L^2 Isometry
    intro L hL p hp0 hp1 f hs0
    have hs0_step : ∀ y : ZMod (3 ^ (L + 1)), y.val % 3 = 0 → stepOp3V 1 p L f y = 0 := fun y hy0 => by
      unfold stepOp3V liftEP3; simp only [hy0, ↓reduceIte]
    have h1 := mellin_parseval_exact (L + 1) (by omega) (stepOp3V 1 p L f) hs0_step
    rw [Nat.add_sub_cancel] at h1
    have h2 := mellin_parseval_exact L hL f hs0
    rw [h1, h2]
    exact mul_div_mul_left _ _ (by norm_num : (2 / 3 : ℝ) ≠ 0)
  · -- chi1Mellin ∈ V_{k+1}
    intro k hk
    exact ⟨hchi1_s0 (k + 1), avgFiber3_chi1Mellin k hk⟩
  · -- Barrier #57 Part 2: Asymptotic √3 Spike for ALL p ∈ (0, 1)
    intro p hp0 hp1 ε hε
    have hq0 : 0 < 1 - p := by linarith
    -- Choose L0 ≥ 2 large enough that 4 (1 - p) π^2 / (2 * 3^(L0 - 1))^2 < ε p^2 / 3
    rcases exists_nat_gt (12 * (1 - p) * Real.pi ^ 2 / (ε * p ^ 2)) with ⟨B, hB⟩
    refine ⟨max 2 (B + 2), le_max_left 2 _, fun L hL => ?_⟩
    have hL2 : 2 ≤ L := le_trans (le_max_left 2 _) hL
    have hLB : B + 2 ≤ L := le_trans (le_max_right 2 _) hL
    rw [hexact_ratio L hL2 p hp0 hp1]
    set x := Real.pi / (2 * 3 ^ (L - 1) : ℝ)
    have hN_ge : 6 ≤ 2 * 3 ^ (L - 1) := by
      have : 3 ^ 1 ≤ 3 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hN_pos : (0 : ℝ) < (2 * 3 ^ (L - 1) : ℝ) := by positivity
    have hx_pos : 0 < x := div_pos Real.pi_pos hN_pos
    have hx_lt_pi : x < Real.pi := by
      dsimp only [x]; rw [div_lt_iff₀ hN_pos]
      have hN6 : (6 : ℝ) ≤ (2 * 3 ^ (L - 1) : ℝ) := by exact_mod_cast hN_ge
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi
    have hsin_le : Real.sin x ≤ x := Real.sin_le (le_of_lt hx_pos)
    have hden_pos : 0 < p ^ 2 + 4 * (1 - p) * Real.sin x ^ 2 := by
      nlinarith [sq_pos_of_pos hp0, sq_pos_of_pos hsin_pos]
    constructor
    · -- 3 - ε < 3 p^2 / (p^2 + 4 q sin^2 x)
      rw [lt_div_iff₀ hden_pos]
      have h3_gt : (B : ℝ) < (2 * 3 ^ (L - 1) : ℝ) ^ 2 := by
        have hnat : B < 3 ^ (L - 1) := by
          have h1 : ∀ n : ℕ, n < 3 ^ n := fun n => by
            induction n with
            | zero => decide
            | succ m ih => rw [pow_succ' 3 m]; omega
          have := h1 (L - 1); omega
        have h1R : (B : ℝ) < (3 ^ (L - 1) : ℝ) := by exact_mod_cast hnat
        have hge1 : (1 : ℝ) ≤ (3 ^ (L - 1) : ℝ) := by exact_mod_cast Nat.one_le_pow (L - 1) 3 (by decide)
        nlinarith
      have hterm_lt : 4 * (1 - p) * Real.sin x ^ 2 < ε * p ^ 2 / 3 := by
        have hsq_le : Real.sin x ^ 2 ≤ Real.pi ^ 2 / (2 * 3 ^ (L - 1) : ℝ) ^ 2 := by
          have : Real.sin x ^ 2 ≤ x ^ 2 := by nlinarith
          dsimp only [x] at this; rwa [div_pow] at this
        have hmul_le : 4 * (1 - p) * Real.sin x ^ 2 ≤
            4 * (1 - p) * (Real.pi ^ 2 / (2 * 3 ^ (L - 1) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (by linarith)
        have hB' : 12 * (1 - p) * Real.pi ^ 2 / (ε * p ^ 2) < (2 * 3 ^ (L - 1) : ℝ) ^ 2 :=
          lt_trans hB h3_gt
        have hmul_gt := (div_lt_iff₀ (mul_pos hε (sq_pos_of_pos hp0))).mp hB'
        have hdiv_lt : 4 * (1 - p) * (Real.pi ^ 2 / (2 * 3 ^ (L - 1) : ℝ) ^ 2) < ε * p ^ 2 / 3 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (sq_pos_of_pos hN_pos) (by norm_num)]
          linarith
        linarith
      have hε_part : (3 - ε) * (4 * (1 - p) * Real.sin x ^ 2) < ε * p ^ 2 := by
        have hnn : 0 ≤ 4 * (1 - p) * Real.sin x ^ 2 := by positivity
        nlinarith
      linarith
    · -- 3 p^2 / (p^2 + 4 q sin^2 x) < 3
      rw [div_lt_iff₀ hden_pos]
      nlinarith [sq_pos_of_pos hsin_pos]



/-!
## Section 2: `[MM3B / MN3B]` FORMAL BARRIER `#58` — Exact Doob `h`-Transform Markov Data
## Processing (`‖ℱ_L‖_2^2 ≤ 1`), Pure-Wavelet `(4y + 1)`-Cycle Witness (`O(9^{-L})`), &
## THE SELF-DESTRUCTING FISHER PARADOX (`W_L^{(3)}`)
-/

/-- Exact `h`-weighted expectation `E_h[f] = (3 ^ N)⁻¹ ∑_x h(x) f(x)` on `ZMod (3 ^ N)`. -/
noncomputable def hMean3 (N : ℕ) (h f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), h x * f x

/-- Exact Doob `h`-transform Markov operator `K_N g (y) = T(h_N · g)(y) / h_{N+1}(y)` (`0` on `S_0`). -/
noncomputable def doobK (v_min : ℕ) (p : ℝ) (N : ℕ) (g : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else stepOp3V v_min p N (fun x => hP3 v_min p N x * g x) y / hP3 v_min p (N + 1) y

/-- Exact Fisher-metric operator `ℱ_N v (y) = T(√h_N · v)(y) / √h_{N+1}(y)` (`0` on `S_0`). -/
noncomputable def fisherOp (v_min : ℕ) (p : ℝ) (N : ℕ) (v : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else stepOp3V v_min p N (fun x => Real.sqrt (hP3 v_min p N x) * v x) y /
    Real.sqrt (hP3 v_min p (N + 1) y)

/-- Pure-wavelet `(4y + 1)`-cycle cosine witness `gStar3 L (T_4^n 0) = cos(2 π n / 3 ^ L)`. -/
noncomputable def gStar3 (L : ℕ) (y : ZMod (3 ^ L)) : ℝ :=
  Real.cos (2 * Real.pi * (cycleIdx3 L y : ℝ) / (3 ^ L : ℝ))

/-- Pure-wavelet `(4y + 1)`-cycle sine witness `sStar3 L (T_4^n 0) = sin(2 π n / 3 ^ L)`. -/
noncomputable def sStar3 (L : ℕ) (y : ZMod (3 ^ L)) : ℝ :=
  Real.sin (2 * Real.pi * (cycleIdx3 L y : ℝ) / (3 ^ L : ℝ))

/-- Exact `h_{k+1}`-conditional fiber mean `μ_φ(y) = avgFiber3 k (h_{k+1} · φ)(proj y) / h_k(proj y)`. -/
noncomputable def hCondMean3 (v_min : ℕ) (p : ℝ) (k : ℕ) (φ : ZMod (3 ^ (k + 1)) → ℝ)
    (y : ZMod (3 ^ (k + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else avgFiber3 k (fun z => hP3 v_min p (k + 1) z * φ z) (projMod3 k y) /
    hP3 v_min p k (projMod3 k y)

/-- Exact level-`k` Fisher `χ^2` divergence `I_k = E_{U_3(k+1)}[(h_{k+1} - h_k ∘ proj)^2 / h_k ∘ proj]`. -/
noncomputable def fisherDiv3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((3 ^ (k + 1) : ℝ)⁻¹) *
    ∑ y ∈ unitSet3 (k + 1), deltaYP3 v_min p k y ^ 2 / hP3 v_min p k (projMod3 k y)

/-- Explicit `p`-dependent constant `gapConst3 p = 8 π^2 / ((1 - q^2)^2 (1 - q^6))` (`q = 1 - p`). -/
noncomputable def gapConst3 (p : ℝ) : ℝ :=
  8 * Real.pi ^ 2 / ((1 - (1 - p) ^ 2) ^ 2 * (1 - ((1 - p) ^ 2) ^ 3))

/-! ### Finite Weighted Variance & Elementary Lipschitz / Moment Helpers -/

private lemma weighted_var_le_sq_diff {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (c : ℝ)
    (hS : 0 < ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * z i ^ 2 - (∑ i ∈ s, w i * z i) ^ 2 / (∑ i ∈ s, w i) ≤
      ∑ i ∈ s, w i * (z i - c) ^ 2 := by
  set S := ∑ i ∈ s, w i
  set M := ∑ i ∈ s, w i * z i
  set μ := M / S
  have hSne : S ≠ 0 := ne_of_gt hS
  have hμS : μ * S = M := div_mul_cancel₀ M hSne
  have hdiff : ∑ i ∈ s, w i * (z i - c) ^ 2 - (∑ i ∈ s, w i * z i ^ 2 - M ^ 2 / S) =
      S * (μ - c) ^ 2 := by
    have hexp : ∑ i ∈ s, w i * (z i - c) ^ 2 =
        ∑ i ∈ s, w i * z i ^ 2 - 2 * c * M + c ^ 2 * S := by
      have hpt : ∀ i ∈ s, w i * (z i - c) ^ 2 =
          w i * z i ^ 2 - (2 * c) * (w i * z i) + c ^ 2 * w i := fun i _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp]
    have hμsq : S * μ ^ 2 = M ^ 2 / S := by dsimp only [μ]; field_simp [hSne]
    have hμlin : S * (2 * c * μ) = 2 * c * M := by dsimp only [μ]; field_simp [hSne]
    have halg : S * (μ - c) ^ 2 = S * μ ^ 2 - S * (2 * c * μ) + c ^ 2 * S := by ring
    rw [halg, hμsq, hμlin]; ring
  have hnn : 0 ≤ S * (μ - c) ^ 2 := mul_nonneg (le_of_lt hS) (sq_nonneg _)
  linarith

private lemma weighted_sq_div_le {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hS : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * z i) ^ 2 / (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * z i ^ 2 := by
  set S := ∑ i ∈ s, w i
  set M := ∑ i ∈ s, w i * z i
  set μ := M / S
  have hSne : S ≠ 0 := ne_of_gt hS
  have hexp : ∑ i ∈ s, w i * (z i - μ) ^ 2 = ∑ i ∈ s, w i * z i ^ 2 - M ^ 2 / S := by
    have hpt : ∀ i ∈ s, w i * (z i - μ) ^ 2 =
        w i * z i ^ 2 - (2 * μ) * (w i * z i) + μ ^ 2 * w i := fun i _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [μ]; field_simp [hSne]; ring
  have hnn : 0 ≤ ∑ i ∈ s, w i * (z i - μ) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  linarith

private lemma abs_sin_le_abs_real (x : ℝ) : |Real.sin x| ≤ |x| :=
  Real.abs_sin_le_abs

private lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := abs_sin_le_abs_real _
  have h3 : |(a - b) / 2| = |a - b| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnn1 : 0 ≤ |Real.sin ((a - b) / 2)| := abs_nonneg _
  calc 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|
      ≤ 2 * 1 * |Real.sin ((a - b) / 2)| := by nlinarith
    _ ≤ 2 * 1 * |(a - b) / 2| := by nlinarith
    _ = |a - b| := by rw [h3]; ring

private lemma abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := abs_sin_le_abs_real _
  have h3 : |(a - b) / 2| = |a - b| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnn2 : 0 ≤ |Real.sin ((a - b) / 2)| := abs_nonneg _
  calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
      ≤ 2 * |Real.sin ((a - b) / 2)| * 1 := by nlinarith
    _ ≤ 2 * |(a - b) / 2| * 1 := by nlinarith
    _ = |a - b| := by rw [h3]; ring

private lemma geom_sum_le_inv (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (M : ℕ) :
    ∑ r ∈ Finset.range M, α ^ r ≤ (1 - α)⁻¹ := by
  have hden : 0 < 1 - α := by linarith
  have hid : (1 - α) * ∑ r ∈ Finset.range M, α ^ r = 1 - α ^ M := by
    induction M with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  have hpow : 0 ≤ α ^ M := pow_nonneg (le_of_lt h0) M
  rw [← one_div, le_div_iff₀ hden, mul_comm]; linarith

private lemma geom_first_moment_le (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (M : ℕ) :
    ∑ r ∈ Finset.range M, (r : ℝ) * α ^ r ≤ α / (1 - α) ^ 2 := by
  have hden : 0 < 1 - α := by linarith
  have hid : (1 - α) * ∑ r ∈ Finset.range M, (r : ℝ) * α ^ r =
      α * ∑ r ∈ Finset.range M, α ^ r - (M : ℝ) * α ^ M := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast; rw [pow_succ']; ring
  have hMnn : 0 ≤ (M : ℝ) * α ^ M := mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (le_of_lt h0) M)
  have h0sum := geom_sum_le_inv α h0 h1 M
  have hle : (1 - α) * ∑ r ∈ Finset.range M, (r : ℝ) * α ^ r ≤ α * (1 - α)⁻¹ := by
    have : α * ∑ r ∈ Finset.range M, α ^ r ≤ α * (1 - α)⁻¹ := mul_le_mul_of_nonneg_left h0sum (le_of_lt h0)
    linarith
  rw [le_div_iff₀ (sq_pos_of_pos hden)]
  have hmul : (1 - α) * ((1 - α) * ∑ r ∈ Finset.range M, (r : ℝ) * α ^ r) ≤
      (1 - α) * (α * (1 - α)⁻¹) := mul_le_mul_of_nonneg_left hle (le_of_lt hden)
  have hrhs : (1 - α) * (α * (1 - α)⁻¹) = α := by field_simp [ne_of_gt hden]
  nlinarith

private lemma geom_second_moment_le (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (M : ℕ) :
    ∑ r ∈ Finset.range M, (r : ℝ) ^ 2 * α ^ r ≤ 2 / (1 - α) ^ 3 := by
  have hden : 0 < 1 - α := by linarith
  have hid : (1 - α) * ∑ r ∈ Finset.range M, (r : ℝ) ^ 2 * α ^ r =
      2 * α * ∑ r ∈ Finset.range M, (r : ℝ) * α ^ r + α * ∑ r ∈ Finset.range M, α ^ r -
        (M : ℝ) ^ 2 * α ^ M := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast; rw [pow_succ']; ring
  have hMnn : 0 ≤ (M : ℝ) ^ 2 * α ^ M := mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt h0) M)
  have h0s := geom_sum_le_inv α h0 h1 M
  have h1s := geom_first_moment_le α h0 h1 M
  have hle : (1 - α) * ∑ r ∈ Finset.range M, (r : ℝ) ^ 2 * α ^ r ≤
      2 * α * (α / (1 - α) ^ 2) + α * (1 - α)⁻¹ := by
    have h1' := mul_le_mul_of_nonneg_left h1s (by linarith : 0 ≤ 2 * α)
    have h0' := mul_le_mul_of_nonneg_left h0s (le_of_lt h0)
    linarith
  have hpoly : 2 * α * (α / (1 - α) ^ 2) + α * (1 - α)⁻¹ ≤ 2 / (1 - α) ^ 2 := by
    have hne : 1 - α ≠ 0 := ne_of_gt hden
    have heq : 2 / (1 - α) ^ 2 - (2 * α * (α / (1 - α) ^ 2) + α * (1 - α)⁻¹) =
        ((1 - α) * (2 + α)) / (1 - α) ^ 2 := by field_simp [hne]; ring
    have hnn : 0 ≤ ((1 - α) * (2 + α)) / (1 - α) ^ 2 := by positivity
    linarith
  have hle2 : (1 - α) * ∑ r ∈ Finset.range M, (r : ℝ) ^ 2 * α ^ r ≤ 2 / (1 - α) ^ 2 :=
    le_trans hle hpoly
  rw [le_div_iff₀ (pow_pos hden 3)]
  have hmul : (1 - α) ^ 2 * ((1 - α) * ∑ r ∈ Finset.range M, (r : ℝ) ^ 2 * α ^ r) ≤
      (1 - α) ^ 2 * (2 / (1 - α) ^ 2) := mul_le_mul_of_nonneg_left hle2 (sq_nonneg _)
  have hrhs : (1 - α) ^ 2 * (2 / (1 - α) ^ 2) = 2 := by field_simp [ne_of_gt hden]
  have hlhs : (1 - α) ^ 2 * ((1 - α) * ∑ r ∈ Finset.range M, (r : ℝ) ^ 2 * α ^ r) =
      (∑ r ∈ Finset.range M, (r : ℝ) ^ 2 * α ^ r) * (1 - α) ^ 3 := by ring
  linarith

/-! ### Exact Doob `h`-Transform Linearity, Data Processing, & Fisher Operator Contraction -/

private lemma stepOp3V_add (v_min : ℕ) (p : ℝ) (N : ℕ) (f g : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) :
    stepOp3V v_min p N (fun x => f x + g x) y =
      stepOp3V v_min p N f y + stepOp3V v_min p N g y := by
  have hres : ∀ x : ZMod (3 ^ N), resolventP3 (1 - p) N (fun z => f z + g z) x =
      resolventP3 (1 - p) N f x + resolventP3 (1 - p) N g x := fun x => by
    unfold resolventP3
    have hpt : ∀ r ∈ Finset.range (3 ^ N),
        ((1 - p) ^ 2) ^ r * (f (t4Iter3 N r x) + g (t4Iter3 N r x)) =
        ((1 - p) ^ 2) ^ r * f (t4Iter3 N r x) + ((1 - p) ^ 2) ^ r * g (t4Iter3 N r x) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, mul_add]
  unfold stepOp3V liftEP3
  split_ifs
  · ring
  · rw [hres]; ring
  · rw [hres]; ring

private lemma stepOp3V_sub (v_min : ℕ) (p : ℝ) (N : ℕ) (f g : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) :
    stepOp3V v_min p N (fun x => f x - g x) y =
      stepOp3V v_min p N f y - stepOp3V v_min p N g y := by
  have hres : ∀ x : ZMod (3 ^ N), resolventP3 (1 - p) N (fun z => f z - g z) x =
      resolventP3 (1 - p) N f x - resolventP3 (1 - p) N g x := fun x => by
    unfold resolventP3
    have hpt : ∀ r ∈ Finset.range (3 ^ N),
        ((1 - p) ^ 2) ^ r * (f (t4Iter3 N r x) - g (t4Iter3 N r x)) =
        ((1 - p) ^ 2) ^ r * f (t4Iter3 N r x) - ((1 - p) ^ 2) ^ r * g (t4Iter3 N r x) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, mul_sub]
  unfold stepOp3V liftEP3
  split_ifs
  · ring
  · rw [hres]; ring
  · rw [hres]; ring

private lemma doobK_add (v_min : ℕ) (p : ℝ) (N : ℕ) (a b : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) :
    doobK v_min p N (fun x => a x + b x) y = doobK v_min p N a y + doobK v_min p N b y := by
  unfold doobK; split_ifs
  · ring
  · have hfn : (fun x => hP3 v_min p N x * (a x + b x)) =
        (fun x => hP3 v_min p N x * a x + hP3 v_min p N x * b x) := by funext x; ring
    rw [hfn, stepOp3V_add, add_div]

private lemma doobK_sub (v_min : ℕ) (p : ℝ) (N : ℕ) (a b : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) :
    doobK v_min p N (fun x => a x - b x) y = doobK v_min p N a y - doobK v_min p N b y := by
  unfold doobK; split_ifs
  · ring
  · have hfn : (fun x => hP3 v_min p N x * (a x - b x)) =
        (fun x => hP3 v_min p N x * a x - hP3 v_min p N x * b x) := by funext x; ring
    rw [hfn, stepOp3V_sub, sub_div]

/-- Exact pointwise Cauchy–Schwarz / Jensen inequality for the Doob `h`-transform kernel:
`h_{N+1}(y) * (doobK g y)^2 ≤ stepOp3V (h_N * g^2) y` for EVERY `y : ZMod (3^(N+1))`! -/
private lemma hP3_mul_doobK_sq_le (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (g : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    hP3 v_min p (N + 1) y * doobK v_min p N g y ^ 2 ≤
      stepOp3V v_min p N (fun x => hP3 v_min p N x * g x ^ 2) y := by
  by_cases hy0 : y.val % 3 = 0
  · rw [hP3_zero_on_s0 v_min p N y hy0, zero_mul]
    unfold stepOp3V liftEP3; simp only [hy0, ↓reduceIte]; rfl
  · have hhy_pos : 0 < hP3 v_min p (N + 1) y := (hP3_pos_on_unit v_min p hp0 hp1 (N + 1)).2 (by omega) y hy0
    have hhn_nn : ∀ x : ZMod (3 ^ N), 0 ≤ hP3 v_min p N x := (hP3_pos_on_unit v_min p hp0 hp1 N).1
    have hq0 : 0 < 1 - p := by linarith
    have hq2_lt : (1 - p) ^ 2 < 1 := by nlinarith
    have hden_pos : 0 < 1 - ((1 - p) ^ 2) ^ (3 ^ N) := by
      have := pow_lt_one₀ (sq_nonneg (1 - p)) hq2_lt (by positivity : 3 ^ N ≠ 0); linarith
    have hkey : ∀ (c : ℝ) (x0 : ZMod (3 ^ N)), 0 < c →
        c * resolventP3 (1 - p) N (hP3 v_min p N) x0 = hP3 v_min p (N + 1) y →
        c * resolventP3 (1 - p) N (fun x => hP3 v_min p N x * g x) x0 =
          stepOp3V v_min p N (fun x => hP3 v_min p N x * g x) y →
        c * resolventP3 (1 - p) N (fun x => hP3 v_min p N x * g x ^ 2) x0 =
          stepOp3V v_min p N (fun x => hP3 v_min p N x * g x ^ 2) y →
        hP3 v_min p (N + 1) y * doobK v_min p N g y ^ 2 ≤
          stepOp3V v_min p N (fun x => hP3 v_min p N x * g x ^ 2) y := by
      intro c x0 hc hH hG hG2
      let w : ℕ → ℝ := fun r => c * (1 - ((1 - p) ^ 2) ^ (3 ^ N))⁻¹ * ((1 - p) ^ 2) ^ r *
        hP3 v_min p N (t4Iter3 N r x0)
      let z : ℕ → ℝ := fun r => g (t4Iter3 N r x0)
      have hw_nn : ∀ r ∈ Finset.range (3 ^ N), 0 ≤ w r := fun r _ => by
        dsimp only [w]; exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt (inv_pos.mpr hden_pos)))
          (pow_nonneg (sq_nonneg _) r)) (hhn_nn _)
      have hSw : ∑ r ∈ Finset.range (3 ^ N), w r = hP3 v_min p (N + 1) y := by
        rw [← hH]; unfold resolventP3
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by dsimp only [w]; ring)
      have hSwz : ∑ r ∈ Finset.range (3 ^ N), w r * z r =
          stepOp3V v_min p N (fun x => hP3 v_min p N x * g x) y := by
        rw [← hG]; unfold resolventP3
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by dsimp only [w, z]; ring)
      have hSwz2 : ∑ r ∈ Finset.range (3 ^ N), w r * z r ^ 2 =
          stepOp3V v_min p N (fun x => hP3 v_min p N x * g x ^ 2) y := by
        rw [← hG2]; unfold resolventP3
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by dsimp only [w, z]; ring)
      have hcs := weighted_sq_div_le (Finset.range (3 ^ N)) w z hw_nn (by rwa [hSw])
      rw [hSw, hSwz, hSwz2] at hcs
      unfold doobK; simp only [hy0, ↓reduceIte]
      have hlhs : hP3 v_min p (N + 1) y *
            (stepOp3V v_min p N (fun x => hP3 v_min p N x * g x) y / hP3 v_min p (N + 1) y) ^ 2 =
          stepOp3V v_min p N (fun x => hP3 v_min p N x * g x) y ^ 2 / hP3 v_min p (N + 1) y := by
        field_simp [ne_of_gt hhy_pos]
      rw [hlhs]; exact hcs
    by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · apply hkey (3 * p) ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
        (by positivity)
      · change _ = liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N)) y
        unfold liftEP3; simp only [hy0, hact, ↓reduceIte]
      · unfold stepOp3V liftEP3; simp only [hy0, hact, ↓reduceIte]
      · unfold stepOp3V liftEP3; simp only [hy0, hact, ↓reduceIte]
    · apply hkey (3 * p * (1 - p)) ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
        (by positivity)
      · change _ = liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N)) y
        unfold liftEP3; simp only [hy0, hact, ↓reduceIte]
      · unfold stepOp3V liftEP3; simp only [hy0, hact, ↓reduceIte]
      · unfold stepOp3V liftEP3; simp only [hy0, hact, ↓reduceIte]

/-- **Exact Doob `h`-Transform Markov Data Processing (`E_{h_{N+1}}[(K_N g)^2] ≤ E_{h_N}[g^2]`)**. -/
private lemma doobK_data_processing (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (g : ZMod (3 ^ N) → ℝ) :
    hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N g y ^ 2) ≤
      hMean3 N (hP3 v_min p N) (fun x => g x ^ 2) := by
  unfold hMean3
  have hsum_le : ∑ y : ZMod (3 ^ (N + 1)), hP3 v_min p (N + 1) y * doobK v_min p N g y ^ 2 ≤
      ∑ y : ZMod (3 ^ (N + 1)), stepOp3V v_min p N (fun x => hP3 v_min p N x * g x ^ 2) y :=
    Finset.sum_le_sum (fun y _ => hP3_mul_doobK_sq_le v_min p hp0 hp1 N g y)
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((3 ^ (N + 1) : ℝ)⁻¹))
  rwa [sum_stepOp3V_eq v_min p hp0 hp1 N (fun x => hP3 v_min p N x * g x ^ 2)] at hmul_le

/-- **Exact Fisher-Metric `L^2` Contraction (`meanSq3 (N+1) (fisherOp v) ≤ meanSq3 N v`)**. -/
private lemma fisherOp_l2_contraction (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (v : ZMod (3 ^ N) → ℝ) :
    meanSq3 (N + 1) (fisherOp v_min p N v) ≤ meanSq3 N v := by
  have hhn_nn : ∀ x : ZMod (3 ^ N), 0 ≤ hP3 v_min p N x := (hP3_pos_on_unit v_min p hp0 hp1 N).1
  let g : ZMod (3 ^ N) → ℝ := fun x =>
    if hP3 v_min p N x = 0 then 0 else v x / Real.sqrt (hP3 v_min p N x)
  have hhg : (fun x => hP3 v_min p N x * g x) =
      (fun x => Real.sqrt (hP3 v_min p N x) * v x) := by
    funext x; dsimp only [g]; split_ifs with h0
    · rw [h0, Real.sqrt_zero, zero_mul, zero_mul]
    · have hpos : 0 < hP3 v_min p N x := lt_of_le_of_ne (hhn_nn x) (Ne.symm h0)
      have hsq : Real.sqrt (hP3 v_min p N x) * Real.sqrt (hP3 v_min p N x) = hP3 v_min p N x :=
        Real.mul_self_sqrt (le_of_lt hpos)
      have hsne : Real.sqrt (hP3 v_min p N x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [hsne]; rw [Real.sq_sqrt (le_of_lt hpos)]; ring
  have hstep_eq : meanSq3 (N + 1) (fisherOp v_min p N v) =
      hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N g y ^ 2) := by
    unfold meanSq3 hMean3; congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy0 : y.val % 3 = 0
    · unfold fisherOp doobK; simp only [hy0, ↓reduceIte]; ring
    · have hhy_pos : 0 < hP3 v_min p (N + 1) y := (hP3_pos_on_unit v_min p hp0 hp1 (N + 1)).2 (by omega) y hy0
      have hs_sq : Real.sqrt (hP3 v_min p (N + 1) y) ^ 2 = hP3 v_min p (N + 1) y :=
        Real.sq_sqrt (le_of_lt hhy_pos)
      unfold fisherOp doobK; simp only [hy0, ↓reduceIte, hhg, div_pow, hs_sq]
      field_simp [ne_of_gt hhy_pos]
  have hupper : hMean3 N (hP3 v_min p N) (fun x => g x ^ 2) ≤ meanSq3 N v := by
    unfold hMean3 meanSq3
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum (fun x _ => ?_)
    dsimp only [g]; split_ifs with h0
    · rw [h0, zero_mul]; exact sq_nonneg _
    · have hpos : 0 < hP3 v_min p N x := lt_of_le_of_ne (hhn_nn x) (Ne.symm h0)
      have hs_sq : Real.sqrt (hP3 v_min p N x) ^ 2 = hP3 v_min p N x := Real.sq_sqrt (le_of_lt hpos)
      rw [div_pow, hs_sq, mul_div_cancel₀ _ h0]
  exact le_trans (by rw [hstep_eq]; exact doobK_data_processing v_min p hp0 hp1 N g) hupper

/-! ### Exact Pure-Wavelet `(4y + 1)`-Cycle Witness & `O(9^{-L})` Dirichlet Form Bound -/

private lemma t4Iter3_fiber_shift (k : ℕ) :
    ∃ a : ℕ, a % 3 ≠ 0 ∧ ∀ (x : ZMod (3 ^ (k + 1))) (j : ℕ),
      t4Iter3 (k + 1) (j * 3 ^ k) x = x + ((a * j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
  rcases four_pow_three_pow_lte k with ⟨a, ha, hamod⟩
  refine ⟨a, hamod, fun x j => ?_⟩
  induction j with
  | zero => simp [t4Iter3]
  | succ j ih =>
    rw [Nat.succ_mul, add_comm (j * 3 ^ k) (3 ^ k), t4Iter3_add, ih]
    rw [t4Iter3_closed_form]
    have h4_eq1 : (4 : ZMod (3 ^ (k + 1))) ^ (3 ^ k) = 1 := by
      have hcast : (4 : ZMod (3 ^ (k + 1))) ^ (3 ^ k) =
          ((4 ^ (3 ^ k) : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
      rw [hcast, ha, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    have hdiv3 : (4 ^ (3 ^ k) - 1) / 3 = a * 3 ^ k := by
      rw [ha, Nat.add_sub_cancel_left, pow_succ' 3 k,
        show a * (3 * 3 ^ k) = 3 * (a * 3 ^ k) by ring, Nat.mul_div_right _ (by decide)]
    rw [h4_eq1, one_mul, hdiv3]
    push_cast; ring

private lemma avgFiber3_gStar3_and_sStar3 (k : ℕ) (x : ZMod (3 ^ k)) :
    avgFiber3 k (gStar3 (k + 1)) x = 0 ∧ avgFiber3 k (sStar3 (k + 1)) x = 0 := by
  rcases t4Iter3_fiber_shift k with ⟨a, hamod, hshift⟩
  let y0 : ZMod (3 ^ (k + 1)) := ((x.val : ℕ) : ZMod (3 ^ (k + 1)))
  have hpt : ∀ j : ℕ, t4Iter3 (k + 1) (j * 3 ^ k) y0 =
      ((x.val + ((a * j) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
    intro j; rw [hshift y0 j]; dsimp only [y0]
    have hdm : a * j = 3 * ((a * j) / 3) + (a * j) % 3 := (Nat.div_add_mod (a * j) 3).symm
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    have hnat : x.val + a * j * 3 ^ k =
        3 ^ (k + 1) * ((a * j) / 3) + (x.val + ((a * j) % 3) * 3 ^ k) := by
      conv_lhs => rw [hdm]
      rw [h3]; ring
    rw [← Nat.cast_add, hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
  have h3sR : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := pow_succ' (3 : ℝ) k
  have hidx : ∀ j : ℕ, ∃ m : ℤ,
      2 * Real.pi * (cycleIdx3 (k + 1) (t4Iter3 (k + 1) (j * 3 ^ k) y0) : ℝ) / (3 ^ (k + 1) : ℝ) =
      (2 * Real.pi * (cycleIdx3 (k + 1) y0 : ℝ) / (3 ^ (k + 1) : ℝ) +
        2 * Real.pi * ((j : ℝ) * (1 : ℝ)) / 3) + (m : ℝ) * (2 * Real.pi) := fun j => by
    rw [cycleIdx3_t4Iter3]
    set n := cycleIdx3 (k + 1) y0 + j * 3 ^ k
    have hdm : (n : ℝ) = ((n % 3 ^ (k + 1) : ℕ) : ℝ) + ((n / 3 ^ (k + 1) : ℕ) : ℝ) * (3 : ℝ) ^ (k + 1) := by
      have h1 := Nat.div_add_mod n (3 ^ (k + 1))
      have h2 : (3 : ℝ) ^ (k + 1) * ((n / 3 ^ (k + 1) : ℕ) : ℝ) + ((n % 3 ^ (k + 1) : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast h1
      linarith
    refine ⟨- ((n / 3 ^ (k + 1) : ℕ) : ℤ), ?_⟩
    have hcast_q : (((- ((n / 3 ^ (k + 1) : ℕ) : ℤ) : ℤ) : ℝ)) = - ((n / 3 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast]
    have hrem : ((n % 3 ^ (k + 1) : ℕ) : ℝ) =
        (cycleIdx3 (k + 1) y0 : ℝ) + (j : ℝ) * (3 : ℝ) ^ k -
        ((n / 3 ^ (k + 1) : ℕ) : ℝ) * (3 : ℝ) ^ (k + 1) := by
      have hn : (n : ℝ) = (cycleIdx3 (k + 1) y0 : ℝ) + (j : ℝ) * (3 : ℝ) ^ k := by
        dsimp only [n]; push_cast; rfl
      linarith
    rw [hrem, hcast_q, h3sR]; field_simp [h3ne]; ring
  have hnd : ¬ ((3 : ℕ) : ℤ) ∣ (1 : ℤ) := by decide
  have h3R : ((3 : ℕ) : ℝ) = 3 := by norm_num
  constructor
  · unfold avgFiber3
    rw [← sum_range_three_perm (fun r => gStar3 (k + 1) (((x.val + r * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) 0 a hamod]
    have hterm : ∀ j ∈ Finset.range 3,
        gStar3 (k + 1) (((x.val + ((0 + a * j) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
        Real.cos (2 * Real.pi * (cycleIdx3 (k + 1) y0 : ℝ) / (3 ^ (k + 1) : ℝ) +
          2 * Real.pi * ((j : ℝ) * ((1 : ℤ) : ℝ)) / ((3 : ℕ) : ℝ)) := fun j _ => by
      simp only [zero_add, Int.cast_one, h3R]
      rw [← hpt j]; unfold gStar3
      rcases hidx j with ⟨m, hm⟩
      rw [hm, cos_two_pi_int_mul_add]
    rw [Finset.sum_congr rfl hterm, sum_cos_shift_dirichlet 3 (by decide) 1 hnd _, mul_zero]
  · unfold avgFiber3
    rw [← sum_range_three_perm (fun r => sStar3 (k + 1) (((x.val + r * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) 0 a hamod]
    have hterm : ∀ j ∈ Finset.range 3,
        sStar3 (k + 1) (((x.val + ((0 + a * j) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
        Real.sin (2 * Real.pi * (cycleIdx3 (k + 1) y0 : ℝ) / (3 ^ (k + 1) : ℝ) +
          2 * Real.pi * ((j : ℝ) * ((1 : ℤ) : ℝ)) / ((3 : ℕ) : ℝ)) := fun j _ => by
      simp only [zero_add, Int.cast_one, h3R]
      rw [← hpt j]; unfold sStar3
      rcases hidx j with ⟨m, hm⟩
      rw [hm, sin_two_pi_int_mul_add]
    rw [Finset.sum_congr rfl hterm, sum_sin_shift_dirichlet 3 (by decide) 1 hnd _, mul_zero]

private lemma gStar3_sStar3_shift_sq_le (N r : ℕ) (x : ZMod (3 ^ N)) :
    (gStar3 N (t4Iter3 N r x) - gStar3 N x) ^ 2 ≤ 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (9 : ℝ) ^ N ∧
    (sStar3 N (t4Iter3 N r x) - sStar3 N x) ^ 2 ≤ 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (9 : ℝ) ^ N := by
  have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
  have h9eq : ((3 : ℝ) ^ N) ^ 2 = (9 : ℝ) ^ N := by
    rw [← pow_mul, mul_comm N 2, pow_mul]; norm_num
  set n := cycleIdx3 N x + r
  have hdm : ((n % 3 ^ N : ℕ) : ℝ) =
      (cycleIdx3 N x : ℝ) + (r : ℝ) - ((n / 3 ^ N : ℕ) : ℝ) * (3 : ℝ) ^ N := by
    have h1 := Nat.div_add_mod n (3 ^ N)
    have h2 : (3 : ℝ) ^ N * ((n / 3 ^ N : ℕ) : ℝ) + ((n % 3 ^ N : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast h1
    have hn : (n : ℝ) = (cycleIdx3 N x : ℝ) + (r : ℝ) := by dsimp only [n]; push_cast; rfl
    linarith
  have hcast_q : (((- ((n / 3 ^ N : ℕ) : ℤ) : ℤ) : ℝ)) = - ((n / 3 ^ N : ℕ) : ℝ) := by
    rw [Int.cast_neg, Int.cast_natCast]
  have hang : 2 * Real.pi * (cycleIdx3 N (t4Iter3 N r x) : ℝ) / (3 ^ N : ℝ) =
      2 * Real.pi * ((cycleIdx3 N x : ℝ) + (r : ℝ)) / (3 ^ N : ℝ) +
        ((- ((n / 3 ^ N : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [cycleIdx3_t4Iter3, hdm, hcast_q]; field_simp [h3ne]; ring
  have hdiff_eq : 2 * Real.pi * ((cycleIdx3 N x : ℝ) + (r : ℝ)) / (3 ^ N : ℝ) -
      2 * Real.pi * (cycleIdx3 N x : ℝ) / (3 ^ N : ℝ) = 2 * Real.pi * (r : ℝ) / (3 ^ N : ℝ) := by
    field_simp [h3ne]; ring
  have habs_bound : |2 * Real.pi * (r : ℝ) / (3 ^ N : ℝ)| = 2 * Real.pi * (r : ℝ) / (3 ^ N : ℝ) :=
    abs_of_nonneg (by positivity)
  have hsq_rhs : (2 * Real.pi * (r : ℝ) / (3 ^ N : ℝ)) ^ 2 = 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (9 : ℝ) ^ N := by
    rw [div_pow, h9eq]; ring
  constructor
  · unfold gStar3; rw [hang, cos_two_pi_int_mul_add]
    have hle := abs_cos_sub_cos_le (2 * Real.pi * ((cycleIdx3 N x : ℝ) + (r : ℝ)) / (3 ^ N : ℝ))
      (2 * Real.pi * (cycleIdx3 N x : ℝ) / (3 ^ N : ℝ))
    rw [hdiff_eq, habs_bound] at hle
    have hsq : |Real.cos (2 * Real.pi * ((cycleIdx3 N x : ℝ) + (r : ℝ)) / (3 ^ N : ℝ)) -
          Real.cos (2 * Real.pi * (cycleIdx3 N x : ℝ) / (3 ^ N : ℝ))| ^ 2 ≤
        (2 * Real.pi * (r : ℝ) / (3 ^ N : ℝ)) ^ 2 := by nlinarith [abs_nonneg (Real.cos (2 * Real.pi * ((cycleIdx3 N x : ℝ) + (r : ℝ)) / (3 ^ N : ℝ)) - Real.cos (2 * Real.pi * (cycleIdx3 N x : ℝ) / (3 ^ N : ℝ)))]
    rwa [sq_abs, hsq_rhs] at hsq
  · unfold sStar3; rw [hang, sin_two_pi_int_mul_add]
    have hle := abs_sin_sub_sin_le (2 * Real.pi * ((cycleIdx3 N x : ℝ) + (r : ℝ)) / (3 ^ N : ℝ))
      (2 * Real.pi * (cycleIdx3 N x : ℝ) / (3 ^ N : ℝ))
    rw [hdiff_eq, habs_bound] at hle
    have hsq : |Real.sin (2 * Real.pi * ((cycleIdx3 N x : ℝ) + (r : ℝ)) / (3 ^ N : ℝ)) -
          Real.sin (2 * Real.pi * (cycleIdx3 N x : ℝ) / (3 ^ N : ℝ))| ^ 2 ≤
        (2 * Real.pi * (r : ℝ) / (3 ^ N : ℝ)) ^ 2 := by nlinarith [abs_nonneg (Real.sin (2 * Real.pi * ((cycleIdx3 N x : ℝ) + (r : ℝ)) / (3 ^ N : ℝ)) - Real.sin (2 * Real.pi * (cycleIdx3 N x : ℝ) / (3 ^ N : ℝ)))]
    rwa [sq_abs, hsq_rhs] at hsq

/-- Exact Dirichlet-form `O(9^{-N})` upper bound for ANY `φ` satisfying the shift-Lipschitz bound
`(φ(T_4^r x) - φ(x))^2 ≤ 4 π^2 r^2 / 9^N`. -/
private lemma dirichlet_bound_of_shift_sq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) (φ : ZMod (3 ^ N) → ℝ)
    (hshift : ∀ (r : ℕ) (x : ZMod (3 ^ N)),
      (φ (t4Iter3 N r x) - φ x) ^ 2 ≤ 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (9 : ℝ) ^ N) :
    hMean3 N (hP3 v_min p N) (fun x => φ x ^ 2) -
      hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N φ y ^ 2) ≤
      gapConst3 p / (9 : ℝ) ^ N := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hden_pos : 0 < 1 - (q ^ 2) ^ (3 ^ N) := by
    have := pow_lt_one₀ (le_of_lt hq2_pos) hq2_lt (by positivity : 3 ^ N ≠ 0); linarith
  have hhn_nn : ∀ x : ZMod (3 ^ N), 0 ≤ hP3 v_min p N x := (hP3_pos_on_unit v_min p hp0 hp1 N).1
  -- Rewrite Dirichlet form as average of pointwise local variances
  have hDir_eq : hMean3 N (hP3 v_min p N) (fun x => φ x ^ 2) -
        hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N φ y ^ 2) =
      ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)),
        (stepOp3V v_min p N (fun x => hP3 v_min p N x * φ x ^ 2) y -
          hP3 v_min p (N + 1) y * doobK v_min p N φ y ^ 2) := by
    unfold hMean3
    rw [← sum_stepOp3V_eq v_min p hp0 hp1 N (fun x => hP3 v_min p N x * φ x ^ 2),
      ← mul_sub, ← Finset.sum_sub_distrib]
  -- Define upper bound function U(x) = (1 - (q^2)^(3^N))⁻¹ ∑_{r < 3^N} (q^2)^r * r^2 * h_N(T_4^r x)
  let U : ZMod (3 ^ N) → ℝ := fun x =>
    (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
      ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * (r : ℝ) ^ 2 * hP3 v_min p N (t4Iter3 N r x)
  -- Pointwise local variance ≤ (4 π^2 / 9^N) * liftEP3 v_min p N U y
  have hpt_le : ∀ y : ZMod (3 ^ (N + 1)),
      stepOp3V v_min p N (fun x => hP3 v_min p N x * φ x ^ 2) y -
        hP3 v_min p (N + 1) y * doobK v_min p N φ y ^ 2 ≤
      (4 * Real.pi ^ 2 / (9 : ℝ) ^ N) * liftEP3 v_min p N U y := by
    intro y
    by_cases hy0 : y.val % 3 = 0
    · rw [hP3_zero_on_s0 v_min p N y hy0, zero_mul]
      unfold stepOp3V liftEP3; simp only [hy0, ↓reduceIte]; linarith
    · have hhy_pos : 0 < hP3 v_min p (N + 1) y := (hP3_pos_on_unit v_min p hp0 hp1 (N + 1)).2 (by omega) y hy0
      have hbranch : ∀ (c : ℝ) (x0 : ZMod (3 ^ N)), 0 < c →
          c * resolventP3 q N (hP3 v_min p N) x0 = hP3 v_min p (N + 1) y →
          c * resolventP3 q N (fun x => hP3 v_min p N x * φ x) x0 =
            stepOp3V v_min p N (fun x => hP3 v_min p N x * φ x) y →
          c * resolventP3 q N (fun x => hP3 v_min p N x * φ x ^ 2) x0 =
            stepOp3V v_min p N (fun x => hP3 v_min p N x * φ x ^ 2) y →
          c * U x0 = liftEP3 v_min p N U y →
          stepOp3V v_min p N (fun x => hP3 v_min p N x * φ x ^ 2) y -
            hP3 v_min p (N + 1) y * doobK v_min p N φ y ^ 2 ≤
          (4 * Real.pi ^ 2 / (9 : ℝ) ^ N) * liftEP3 v_min p N U y := by
        intro c x0 hc hH hG hG2 hU
        let w : ℕ → ℝ := fun r => c * (1 - (q ^ 2) ^ (3 ^ N))⁻¹ * (q ^ 2) ^ r *
          hP3 v_min p N (t4Iter3 N r x0)
        let z : ℕ → ℝ := fun r => φ (t4Iter3 N r x0)
        have hw_nn : ∀ r ∈ Finset.range (3 ^ N), 0 ≤ w r := fun r _ => by
          dsimp only [w]; exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt (inv_pos.mpr hden_pos)))
            (pow_nonneg (le_of_lt hq2_pos) r)) (hhn_nn _)
        have hSw : ∑ r ∈ Finset.range (3 ^ N), w r = hP3 v_min p (N + 1) y := by
          rw [← hH]; unfold resolventP3; rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => by dsimp only [w]; ring)
        have hSwz : ∑ r ∈ Finset.range (3 ^ N), w r * z r =
            stepOp3V v_min p N (fun x => hP3 v_min p N x * φ x) y := by
          rw [← hG]; unfold resolventP3; rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => by dsimp only [w, z]; ring)
        have hSwz2 : ∑ r ∈ Finset.range (3 ^ N), w r * z r ^ 2 =
            stepOp3V v_min p N (fun x => hP3 v_min p N x * φ x ^ 2) y := by
          rw [← hG2]; unfold resolventP3; rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => by dsimp only [w, z]; ring)
        have hvar := weighted_var_le_sq_diff (Finset.range (3 ^ N)) w z (φ x0) (by rwa [hSw])
        rw [hSw, hSwz, hSwz2] at hvar
        have hdoob : hP3 v_min p (N + 1) y * doobK v_min p N φ y ^ 2 =
            stepOp3V v_min p N (fun x => hP3 v_min p N x * φ x) y ^ 2 / hP3 v_min p (N + 1) y := by
          unfold doobK; simp only [hy0, ↓reduceIte]; field_simp [ne_of_gt hhy_pos]
        rw [hdoob]
        refine le_trans hvar ?_
        have hsum_le : ∑ r ∈ Finset.range (3 ^ N), w r * (z r - φ x0) ^ 2 ≤
            ∑ r ∈ Finset.range (3 ^ N), w r * (4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (9 : ℝ) ^ N) :=
          Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (hshift r x0) (hw_nn r hr))
        refine le_trans hsum_le ?_
        rw [← hU]; dsimp only [U, w]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl (fun r _ => by ring))
      by_cases hact : (2 ^ v_min * y.val) % 3 = 1
      · apply hbranch (3 * p) ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
          (by positivity)
        · change _ = liftEP3 v_min p N (resolventP3 q N (hP3 v_min p N)) y
          unfold liftEP3; simp only [hy0, hact, ↓reduceIte]
        · dsimp only [q]; unfold stepOp3V liftEP3; simp only [hy0, hact, ↓reduceIte]
        · dsimp only [q]; unfold stepOp3V liftEP3; simp only [hy0, hact, ↓reduceIte]
        · unfold liftEP3; simp only [hy0, hact, ↓reduceIte]
      · apply hbranch (3 * p * (1 - p))
          ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) (by positivity)
        · change _ = liftEP3 v_min p N (resolventP3 q N (hP3 v_min p N)) y
          unfold liftEP3; simp only [hy0, hact, ↓reduceIte]
        · dsimp only [q]; unfold stepOp3V liftEP3; simp only [hy0, hact, ↓reduceIte]
        · dsimp only [q]; unfold stepOp3V liftEP3; simp only [hy0, hact, ↓reduceIte]
        · unfold liftEP3; simp only [hy0, hact, ↓reduceIte]
  -- Sum over y and evaluate ∑ liftEP3 U = 3(1-q^2) ∑ U exactly
  have hsum_U : ∑ x : ZMod (3 ^ N), U x =
      (1 - (q ^ 2) ^ (3 ^ N))⁻¹ * (3 ^ N : ℝ) * ∑ r ∈ Finset.range (3 ^ N), (r : ℝ) ^ 2 * (q ^ 2) ^ r := by
    dsimp only [U]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range (3 ^ N),
        ∑ x : ZMod (3 ^ N), (q ^ 2) ^ r * (r : ℝ) ^ 2 * hP3 v_min p N (t4Iter3 N r x) =
        (3 ^ N : ℝ) * ((r : ℝ) ^ 2 * (q ^ 2) ^ r) := fun r _ => by
      rw [← Finset.mul_sum,
        Fintype.sum_bijective (t4Iter3 N r) (t4Iter3_bijective N r) _ _ (fun _ => rfl)]
      have hm1 := hP3_mean_one v_min p hp0 hp1 N
      have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
      have hsum_h : ∑ x : ZMod (3 ^ N), hP3 v_min p N x = (3 : ℝ) ^ N := by
        have := congrArg ((3 : ℝ) ^ N * ·) hm1
        rw [← mul_assoc, mul_inv_cancel₀ h3ne, one_mul, mul_one] at this; exact this
      rw [hsum_h]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; ring
  rw [hDir_eq]
  have hsum1 : ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)),
        (stepOp3V v_min p N (fun x => hP3 v_min p N x * φ x ^ 2) y -
          hP3 v_min p (N + 1) y * doobK v_min p N φ y ^ 2) ≤
      ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)),
        (4 * Real.pi ^ 2 / (9 : ℝ) ^ N) * liftEP3 v_min p N U y :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => hpt_le y)) (by positivity)
  refine le_trans hsum1 ?_
  rw [← Finset.mul_sum, sum_liftEP3_eq, hsum_U]
  have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
  have h1q2 : p * (2 - p) = 1 - q ^ 2 := by dsimp only [q]; ring
  have hsimp : ((3 ^ (N + 1) : ℝ)⁻¹) *
        ((4 * Real.pi ^ 2 / (9 : ℝ) ^ N) *
          (3 * p * (2 - p) * ((1 - (q ^ 2) ^ (3 ^ N))⁻¹ * (3 ^ N : ℝ) *
            ∑ r ∈ Finset.range (3 ^ N), (r : ℝ) ^ 2 * (q ^ 2) ^ r))) =
      (4 * Real.pi ^ 2 / (9 : ℝ) ^ N) * ((1 - q ^ 2) * (1 - (q ^ 2) ^ (3 ^ N))⁻¹) *
        ∑ r ∈ Finset.range (3 ^ N), (r : ℝ) ^ 2 * (q ^ 2) ^ r := by
    rw [pow_succ' (3 : ℝ) N, show 3 * p * (2 - p) = 3 * (p * (2 - p)) by ring, h1q2]
    field_simp [h3ne]
  rw [hsimp]
  have hmom := geom_second_moment_le (q ^ 2) hq2_pos hq2_lt (3 ^ N)
  have hq3_ge : 3 ≤ 3 ^ N := by
    have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN; omega
  have hpow_le : (q ^ 2) ^ (3 ^ N) ≤ (q ^ 2) ^ 3 :=
    pow_le_pow_of_le_one (le_of_lt hq2_pos) (le_of_lt hq2_lt) hq3_ge
  have hden3_pos : 0 < 1 - (q ^ 2) ^ 3 := by
    have := pow_lt_one₀ (le_of_lt hq2_pos) hq2_lt (by decide : 3 ≠ 0); linarith
  have hinv_le : (1 - (q ^ 2) ^ (3 ^ N))⁻¹ ≤ (1 - (q ^ 2) ^ 3)⁻¹ :=
    (inv_le_inv₀ hden_pos hden3_pos).mpr (by linarith)
  have h1q2_pos : 0 < 1 - q ^ 2 := by linarith
  have hstep1 : (4 * Real.pi ^ 2 / (9 : ℝ) ^ N) * ((1 - q ^ 2) * (1 - (q ^ 2) ^ (3 ^ N))⁻¹) *
        ∑ r ∈ Finset.range (3 ^ N), (r : ℝ) ^ 2 * (q ^ 2) ^ r ≤
      (4 * Real.pi ^ 2 / (9 : ℝ) ^ N) * ((1 - q ^ 2) * (1 - (q ^ 2) ^ 3)⁻¹) *
        (2 / (1 - q ^ 2) ^ 3) := by
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (3 ^ N), (r : ℝ) ^ 2 * (q ^ 2) ^ r :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hq2_pos) r))
    have hc_le : (4 * Real.pi ^ 2 / (9 : ℝ) ^ N) * ((1 - q ^ 2) * (1 - (q ^ 2) ^ (3 ^ N))⁻¹) ≤
        (4 * Real.pi ^ 2 / (9 : ℝ) ^ N) * ((1 - q ^ 2) * (1 - (q ^ 2) ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le (le_of_lt h1q2_pos)) (by positivity)
    exact mul_le_mul hc_le hmom hsum_nn (by positivity)
  refine le_trans hstep1 (le_of_eq ?_)
  unfold gapConst3; dsimp only [q]
  have h1q2_ne : 1 - (1 - p) ^ 2 ≠ 0 := ne_of_gt h1q2_pos
  have hden3_ne : 1 - ((1 - p) ^ 2) ^ 3 ≠ 0 := ne_of_gt hden3_pos
  have h9_ne : (9 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [h1q2_ne, hden3_ne, h9_ne]; ring

/-! ### Self-Destructing Fisher Paradox Helpers (`h`-Fiber Orthogonality & Cauchy–Schwarz) -/

private lemma projMod3_mod3 (k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ (k + 1))) :
    (projMod3 k y).val % 3 = y.val % 3 := by
  unfold projMod3
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  rw [map_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma hCondMean3_fiber_orthog (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) (φ : ZMod (3 ^ (k + 1)) → ℝ) :
    (∀ x : ZMod (3 ^ k),
      avgFiber3 k (fun y => hP3 v_min p (k + 1) y * (φ y - hCondMean3 v_min p k φ y)) x = 0) ∧
    hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) =
      hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) -
        hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => hCondMean3 v_min p k φ y ^ 2) := by
  have hy_mod : ∀ (x : ZMod (3 ^ k)) (j : ℕ),
      (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = x.val % 3 := fun x j => by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    have h3k : 3 ^ k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    rw [Nat.add_mod, Nat.mul_mod, h3k]; simp
  have horth : ∀ x : ZMod (3 ^ k),
      avgFiber3 k (fun y => hP3 v_min p (k + 1) y * (φ y - hCondMean3 v_min p k φ y)) x = 0 := by
    intro x
    by_cases hx0 : x.val % 3 = 0
    · unfold avgFiber3
      have hzero : ∀ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            (φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
              hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) = 0 := fun j _ => by
        rw [hP3_zero_on_s0 v_min p k _ (by rw [hy_mod x j, hx0]), zero_mul]
      rw [Finset.sum_eq_zero hzero, mul_zero]
    · have hhx_pos : 0 < hP3 v_min p k x := (hP3_pos_on_unit v_min p hp0 hp1 k).2 hk x hx0
      set μ := avgFiber3 k (fun z => hP3 v_min p (k + 1) z * φ z) x / hP3 v_min p k x
      have hconst : ∀ j ∈ Finset.range 3,
          hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = μ := fun j _ => by
        unfold hCondMean3
        have hne : (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 ≠ 0 := by
          rw [hy_mod x j]; exact hx0
        simp only [hne, ↓reduceIte, projMod3_fiber_lift]; rfl
      unfold avgFiber3
      have hpt : ∀ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            (φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
              hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) =
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
          μ * hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) := fun j hj => by
        rw [hconst j hj]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub,
        show (3 : ℝ)⁻¹ * (μ * ∑ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) =
        μ * avgFiber3 k (hP3 v_min p (k + 1)) x by unfold avgFiber3; ring]
      rw [avgFiber3_hP3 v_min p hp0 hp1 k x]
      change avgFiber3 k (fun z => hP3 v_min p (k + 1) z * φ z) x - μ * hP3 v_min p k x = 0
      dsimp only [μ]; rw [div_mul_cancel₀ _ (ne_of_gt hhx_pos), sub_self]
  refine ⟨horth, ?_⟩
  -- Pythagoras: E_h[(φ - μ)^2] = E_h[φ^2] - E_h[μ^2] because E_h[(φ - μ) * μ] = 0!
  have hcross : ∑ y : ZMod (3 ^ (k + 1)),
      hP3 v_min p (k + 1) y * ((φ y - hCondMean3 v_min p k φ y) * hCondMean3 v_min p k φ y) = 0 := by
    rw [sum_zmod_eq_sum_fiber]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hx0 : x.val % 3 = 0
    · refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [hP3_zero_on_s0 v_min p k _ (by rw [hy_mod x j, hx0]), zero_mul]
    · set μ := avgFiber3 k (fun z => hP3 v_min p (k + 1) z * φ z) x / hP3 v_min p k x
      have hpt : ∀ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            ((φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
              hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) *
              hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) =
          μ * (hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            (φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
              hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))))) := fun j _ => by
        have hc : hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = μ := by
          unfold hCondMean3
          have hne : (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 ≠ 0 := by
            rw [hy_mod x j]; exact hx0
          simp only [hne, ↓reduceIte, projMod3_fiber_lift]; rfl
        rw [hc]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have ho := horth x; unfold avgFiber3 at ho
      have hsum0 : ∑ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            (φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
              hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) = 0 := by
        linarith
      rw [hsum0, mul_zero]
  unfold hMean3
  have hexp : ∑ y : ZMod (3 ^ (k + 1)), hP3 v_min p (k + 1) y * φ y ^ 2 =
      ∑ y : ZMod (3 ^ (k + 1)), hP3 v_min p (k + 1) y * (φ y - hCondMean3 v_min p k φ y) ^ 2 +
      2 * ∑ y : ZMod (3 ^ (k + 1)),
        hP3 v_min p (k + 1) y * ((φ y - hCondMean3 v_min p k φ y) * hCondMean3 v_min p k φ y) +
      ∑ y : ZMod (3 ^ (k + 1)), hP3 v_min p (k + 1) y * hCondMean3 v_min p k φ y ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  rw [hexp, hcross]; ring

/-- Exact Cauchy–Schwarz bound: for ANY fiber-zero `φ` with `|φ| ≤ 1`,
`E_{h_{k+1}}[(hCondMean3 φ)^2] ≤ fisherDiv3 v_min p k`! -/
private lemma hCondMean3_sq_le_fisherDiv3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) (φ : ZMod (3 ^ (k + 1)) → ℝ)
    (havg : ∀ x : ZMod (3 ^ k), avgFiber3 k φ x = 0)
    (hbd : ∀ y : ZMod (3 ^ (k + 1)), φ y ^ 2 ≤ 1) :
    hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => hCondMean3 v_min p k φ y ^ 2) ≤
      fisherDiv3 v_min p k := by
  have hy_mod : ∀ (x : ZMod (3 ^ k)) (j : ℕ),
      (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = x.val % 3 := fun x j => by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    have h3k : 3 ^ k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    rw [Nat.add_mod, Nat.mul_mod, h3k]; simp
  -- 3-term Cauchy–Schwarz: (a0 b0 + a1 b1 + a2 b2)^2 ≤ (a0^2 + a1^2 + a2^2)(b0^2 + b1^2 + b2^2)
  have hcs3 : ∀ a b : ℕ → ℝ, (∑ j ∈ Finset.range 3, a j * b j) ^ 2 ≤
      (∑ j ∈ Finset.range 3, a j ^ 2) * (∑ j ∈ Finset.range 3, b j ^ 2) := fun a b => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
      sq_nonneg (a 1 * b 2 - a 2 * b 1)]
  -- Express fisherDiv3 via fiber decomposition
  have hfish_fib : fisherDiv3 v_min p k = ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ k),
      if x.val % 3 = 0 then 0
      else (∑ j ∈ Finset.range 3,
        deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2) / hP3 v_min p k x := by
    unfold fisherDiv3; congr 1
    have hfull : ∑ y ∈ unitSet3 (k + 1), deltaYP3 v_min p k y ^ 2 / hP3 v_min p k (projMod3 k y) =
        ∑ y : ZMod (3 ^ (k + 1)),
          if y.val % 3 = 0 then 0 else deltaYP3 v_min p k y ^ 2 / hP3 v_min p k (projMod3 k y) := by
      unfold unitSet3; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hy0 : y.val % 3 = 0 <;> simp [hy0]
    rw [hfull, sum_zmod_eq_sum_fiber]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx0 : x.val % 3 = 0
    · simp only [hx0, ↓reduceIte]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hm := hy_mod x j; simp only [hm, hx0, ↓reduceIte]
    · simp only [hx0, ↓reduceIte, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hne : (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 ≠ 0 := by rw [hy_mod x j]; exact hx0
      simp only [hne, ↓reduceIte, projMod3_fiber_lift]
  rw [hfish_fib]; unfold hMean3
  rw [sum_zmod_eq_sum_fiber]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hx0 : x.val % 3 = 0
  · simp only [hx0, ↓reduceIte]
    have hzero : ∀ j ∈ Finset.range 3,
        hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
          hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 = 0 := fun j _ => by
      rw [hP3_zero_on_s0 v_min p k _ (by rw [hy_mod x j, hx0]), zero_mul]
    rw [Finset.sum_eq_zero hzero]
  · simp only [hx0, ↓reduceIte]
    have hhx_pos : 0 < hP3 v_min p k x := (hP3_pos_on_unit v_min p hp0 hp1 k).2 hk x hx0
    set μ := avgFiber3 k (fun z => hP3 v_min p (k + 1) z * φ z) x / hP3 v_min p k x
    have hconst : ∀ j ∈ Finset.range 3,
        hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = μ := fun j _ => by
      unfold hCondMean3
      have hne : (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 ≠ 0 := by rw [hy_mod x j]; exact hx0
      simp only [hne, ↓reduceIte, projMod3_fiber_lift]; rfl
    have hlhs_eq : ∑ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 =
        3 * avgFiber3 k (fun z => hP3 v_min p (k + 1) z * φ z) x ^ 2 / hP3 v_min p k x := by
      have hpt : ∀ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            hCondMean3 v_min p k φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 =
          μ ^ 2 * hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) := fun j hj => by
        rw [hconst j hj]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have havg_h := avgFiber3_hP3 v_min p hp0 hp1 k x; unfold avgFiber3 at havg_h
      have hsum_h : ∑ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 3 * hP3 v_min p k x := by
        linarith
      rw [hsum_h]; dsimp only [μ]; field_simp [ne_of_gt hhx_pos]
    rw [hlhs_eq]
    -- Use avgFiber3 k φ x = 0 to replace h_{k+1} by deltaYP3 k
    have hshift_avg : avgFiber3 k (fun z => hP3 v_min p (k + 1) z * φ z) x =
        (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) := by
      unfold avgFiber3 deltaYP3
      have hpt : ∀ j ∈ Finset.range 3,
          (hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
            hP3 v_min p k (projMod3 k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))))) *
            φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
          hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
          hP3 v_min p k x * φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) := fun j _ => by
        rw [projMod3_fiber_lift]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h0 := havg x; unfold avgFiber3 at h0
      have hsum0 : ∑ j ∈ Finset.range 3, φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 0 := by linarith
      rw [hsum0, mul_zero, sub_zero]
    rw [hshift_avg]
    have hcs := hcs3
      (fun j => deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))))
      (fun j => φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))))
    have hφ3 : ∑ j ∈ Finset.range 3, φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 ≤ 3 := by
      have h1 := Finset.sum_le_sum (s := Finset.range 3)
        (fun j _ => hbd (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))))
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using h1
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range 3,
        deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hnum_le : 3 * ((3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
            φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) ^ 2 ≤
        ∑ j ∈ Finset.range 3, deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 := by
      have hmul : (∑ j ∈ Finset.range 3,
            deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
              φ (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) ^ 2 ≤
          3 * ∑ j ∈ Finset.range 3,
            deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 := by
        nlinarith
      nlinarith
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt hhx_pos)

/-- Exact Dirichlet parallelogram bound: for ANY `a, b : ZMod (3^N) → ℝ`,
`Dir(a - b) ≤ 2 * Dir(a) + 2 * E_{h_N}[b^2]`! -/
private lemma dirichlet_sub_le (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (a b : ZMod (3 ^ N) → ℝ) :
    (hMean3 N (hP3 v_min p N) (fun x => (a x - b x) ^ 2) -
      hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N (fun x => a x - b x) y ^ 2)) ≤
    2 * (hMean3 N (hP3 v_min p N) (fun x => a x ^ 2) -
      hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N a y ^ 2)) +
    2 * hMean3 N (hP3 v_min p N) (fun x => b x ^ 2) := by
  have hpara_L : hMean3 N (hP3 v_min p N) (fun x => (a x - b x) ^ 2) +
        hMean3 N (hP3 v_min p N) (fun x => (a x + b x) ^ 2) =
      2 * hMean3 N (hP3 v_min p N) (fun x => a x ^ 2) +
      2 * hMean3 N (hP3 v_min p N) (fun x => b x ^ 2) := by
    unfold hMean3
    rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc, mul_comm 2 ((3 ^ N : ℝ)⁻¹), mul_assoc,
      ← mul_assoc 2, mul_comm 2 ((3 ^ N : ℝ)⁻¹), mul_assoc, ← mul_add]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have hpara_R : hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N (fun x => a x - b x) y ^ 2) +
        hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N (fun x => a x + b x) y ^ 2) =
      2 * hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N a y ^ 2) +
      2 * hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N b y ^ 2) := by
    unfold hMean3
    rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc, mul_comm 2 ((3 ^ (N + 1) : ℝ)⁻¹), mul_assoc,
      ← mul_assoc 2, mul_comm 2 ((3 ^ (N + 1) : ℝ)⁻¹), mul_assoc, ← mul_add]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp only; rw [doobK_sub, doobK_add]; ring
  have hdp_add := doobK_data_processing v_min p hp0 hp1 N (fun x => a x + b x)
  have hkb_nn : 0 ≤ hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N b y ^ 2) := by
    unfold hMean3
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun y _ => mul_nonneg ((hP3_pos_on_unit v_min p hp0 hp1 (N + 1)).1 y) (sq_nonneg _)))
  linarith

/-- **Theorem 2.1 (`[MM3B / MN3B]` FORMAL BARRIER `#58` — Doob `h`-Transform Markov Data
Processing, Pure-Wavelet `(4y + 1)`-Cycle Witness, & THE SELF-DESTRUCTING FISHER PARADOX)**:
1. **Strict Positivity & Mass Conservation (`∀ v_min, p ∈ (0, 1), N`)**:
   `hP3 v_min p N ≥ 0`, strictly `> 0` on ALL `unitSet3 N` (`N ≥ 1`), and `((3^N)⁻¹) ∑ hP3 = 1`;
2. **Exact Doob `h`-Transform Markov Data Processing (`‖ℱ_N‖_2^2 ≤ 1`, Escaping Barriers `#50–#57`)**:
   `E_{h_{N+1}}[(doobK g)^2] ≤ E_{h_N}[g^2]` AND `meanSq3 (N + 1) (fisherOp v) ≤ meanSq3 N v`
   unconditionally for EVERY `v_min, p ∈ (0, 1), N, g, v`;
3. **Pure-Wavelet `(4y + 1)`-Cycle Witness (`W_{k+1}^{(1)}`)**:
   For EVERY `k ≥ 1`, `gStar3 (k + 1)` & `sStar3 (k + 1)` BOTH satisfy `avgFiber3 k = 0` (`∈ W_{k+1}^{(1)}`)
   and `gStar3^2 + sStar3^2 = 1`, AND for EVERY `v_min, p ∈ (0, 1)`, AT LEAST ONE
   `φ ∈ {gStar3 (k + 1), sStar3 (k + 1)}` satisfies `1 / 2 ≤ E_{h_{k+1}}[φ^2]` and
   `1 - E_{h_{k+2}}[(K_{k+1} φ)^2] / E_{h_{k+1}}[φ^2] ≤ 2 * gapConst3 p / 9 ^ (k + 1)`;
4. **THE SELF-DESTRUCTING FISHER PARADOX (`W_{k+1}^{(3)}`)**:
   For EVERY `v_min, p ∈ (0, 1), k ≥ 1`, the `h`-orthogonal projection
   `φ_proj := φ - hCondMean3 v_min p k φ` of that witness satisfies:
   - Exact `h`-fiber orthogonality (`∀ x, avgFiber3 k (h_{k+1} * φ_proj) x = 0`);
   - Exact Cauchy–Schwarz projection energy bound `E_{h_{k+1}}[(hCondMean3 φ)^2] ≤ fisherDiv3 v_min p k`;
   - Whenever `fisherDiv3 v_min p k < 1 / 2`: `0 < E_{h_{k+1}}[φ_proj^2]` AND
     `1 - E_{h_{k+2}}[(K_{k+1} φ_proj)^2] / E_{h_{k+1}}[φ_proj^2]
       ≤ (2 * gapConst3 p / 9 ^ (k + 1) + 2 * fisherDiv3 v_min p k) / (1 / 2 - fisherDiv3 v_min p k)`! -/
theorem formal_barrier_58_doob_h_data_processing_cycle_witness_and_self_destructing_fisher_paradox :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ),
      (∀ x : ZMod (3 ^ N), 0 ≤ hP3 v_min p N x) ∧
      (1 ≤ N → ∀ y : ZMod (3 ^ N), y.val % 3 ≠ 0 → 0 < hP3 v_min p N y) ∧
      ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), hP3 v_min p N x = 1) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ) (g v : ZMod (3 ^ N) → ℝ),
      hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N g y ^ 2) ≤
        hMean3 N (hP3 v_min p N) (fun x => g x ^ 2) ∧
      meanSq3 (N + 1) (fisherOp v_min p N v) ≤ meanSq3 N v) ∧
    (∀ (k : ℕ), 1 ≤ k →
      (∀ x : ZMod (3 ^ k), avgFiber3 k (gStar3 (k + 1)) x = 0 ∧ avgFiber3 k (sStar3 (k + 1)) x = 0) ∧
      (∀ y : ZMod (3 ^ (k + 1)), gStar3 (k + 1) y ^ 2 + sStar3 (k + 1) y ^ 2 = 1)) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      ∃ φ : ZMod (3 ^ (k + 1)) → ℝ,
        (φ = gStar3 (k + 1) ∨ φ = sStar3 (k + 1)) ∧
        1 / 2 ≤ hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) ∧
        1 - hMean3 (k + 2) (hP3 v_min p (k + 2)) (fun y => doobK v_min p (k + 1) φ y ^ 2) /
            hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) ≤
          2 * gapConst3 p / (9 : ℝ) ^ (k + 1) ∧
        (∀ x : ZMod (3 ^ k),
          avgFiber3 k (fun y => hP3 v_min p (k + 1) y * (φ y - hCondMean3 v_min p k φ y)) x = 0) ∧
        hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => hCondMean3 v_min p k φ y ^ 2) ≤
          fisherDiv3 v_min p k ∧
        (fisherDiv3 v_min p k < 1 / 2 →
          0 < hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) ∧
          1 - hMean3 (k + 2) (hP3 v_min p (k + 2))
              (fun y => doobK v_min p (k + 1) (fun z => φ z - hCondMean3 v_min p k φ z) y ^ 2) /
              hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) ≤
            (2 * gapConst3 p / (9 : ℝ) ^ (k + 1) + 2 * fisherDiv3 v_min p k) /
              (1 / 2 - fisherDiv3 v_min p k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v_min p hp0 hp1 N
    have hp := hP3_pos_on_unit v_min p hp0 hp1 N
    exact ⟨hp.1, hp.2, hP3_mean_one v_min p hp0 hp1 N⟩
  · intro v_min p hp0 hp1 N g v
    exact ⟨doobK_data_processing v_min p hp0 hp1 N g, fisherOp_l2_contraction v_min p hp0 hp1 N v⟩
  · intro k _
    refine ⟨fun x => avgFiber3_gStar3_and_sStar3 k x, fun y => ?_⟩
    unfold gStar3 sStar3
    rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  · intro v_min p hp0 hp1 k hk
    have hsum1 : hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => gStar3 (k + 1) y ^ 2) +
        hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => sStar3 (k + 1) y ^ 2) = 1 := by
      unfold hMean3
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hpt : ∀ y : ZMod (3 ^ (k + 1)),
          hP3 v_min p (k + 1) y * gStar3 (k + 1) y ^ 2 +
            hP3 v_min p (k + 1) y * sStar3 (k + 1) y ^ 2 =
          hP3 v_min p (k + 1) y := fun y => by
        unfold gStar3 sStar3
        have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * (cycleIdx3 (k + 1) y : ℝ) / (3 ^ (k + 1) : ℝ))
        linear_combination hP3 v_min p (k + 1) y * h1
      rw [Finset.sum_congr rfl (fun y _ => hpt y)]
      exact hP3_mean_one v_min p hp0 hp1 (k + 1)
    -- Pick whichever of gStar3, sStar3 has E_h[φ^2] ≥ 1/2
    have hchoice : ∃ φ : ZMod (3 ^ (k + 1)) → ℝ,
        (φ = gStar3 (k + 1) ∨ φ = sStar3 (k + 1)) ∧
        1 / 2 ≤ hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) := by
      by_cases hg : 1 / 2 ≤ hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => gStar3 (k + 1) y ^ 2)
      · exact ⟨gStar3 (k + 1), Or.inl rfl, hg⟩
      · exact ⟨sStar3 (k + 1), Or.inr rfl, by linarith⟩
    rcases hchoice with ⟨φ, hφ_or, hφ_ge⟩
    have hφ_avg : ∀ x : ZMod (3 ^ k), avgFiber3 k φ x = 0 := fun x => by
      rcases hφ_or with rfl | rfl
      · exact (avgFiber3_gStar3_and_sStar3 k x).1
      · exact (avgFiber3_gStar3_and_sStar3 k x).2
    have hφ_bd : ∀ y : ZMod (3 ^ (k + 1)), φ y ^ 2 ≤ 1 := fun y => by
      rcases hφ_or with rfl | rfl
      · unfold gStar3; exact Real.cos_sq_le_one _
      · unfold sStar3; exact Real.sin_sq_le_one _
    have hφ_shift : ∀ (r : ℕ) (x : ZMod (3 ^ (k + 1))),
        (φ (t4Iter3 (k + 1) r x) - φ x) ^ 2 ≤ 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (9 : ℝ) ^ (k + 1) := by
      intro r x
      rcases hφ_or with rfl | rfl
      · exact (gStar3_sStar3_shift_sq_le (k + 1) r x).1
      · exact (gStar3_sStar3_shift_sq_le (k + 1) r x).2
    have hDir_φ : hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun x => φ x ^ 2) -
          hMean3 (k + 2) (hP3 v_min p (k + 2)) (fun y => doobK v_min p (k + 1) φ y ^ 2) ≤
        gapConst3 p / (9 : ℝ) ^ (k + 1) :=
      dirichlet_bound_of_shift_sq v_min p hp0 hp1 (k + 1) (by omega) φ hφ_shift
    have hφ_pos : 0 < hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) := by linarith
    have hgap_φ : 1 - hMean3 (k + 2) (hP3 v_min p (k + 2)) (fun y => doobK v_min p (k + 1) φ y ^ 2) /
          hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) ≤
        2 * gapConst3 p / (9 : ℝ) ^ (k + 1) := by
      have heq : 1 - hMean3 (k + 2) (hP3 v_min p (k + 2)) (fun y => doobK v_min p (k + 1) φ y ^ 2) /
            hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) =
          (hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) -
            hMean3 (k + 2) (hP3 v_min p (k + 2)) (fun y => doobK v_min p (k + 1) φ y ^ 2)) /
            hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) := by
        field_simp [ne_of_gt hφ_pos]
      rw [heq, div_le_iff₀ hφ_pos]
      have hgc_nn : 0 ≤ gapConst3 p / (9 : ℝ) ^ (k + 1) := by
        unfold gapConst3
        have hq0 : 0 < 1 - p := by linarith
        have hq2_lt : (1 - p) ^ 2 < 1 := by nlinarith
        have h1 : 0 < 1 - (1 - p) ^ 2 := by linarith
        have h3 : 0 < 1 - ((1 - p) ^ 2) ^ 3 := by
          have := pow_lt_one₀ (sq_nonneg (1 - p)) hq2_lt (by decide : 3 ≠ 0); linarith
        positivity
      have h2gc : 2 * gapConst3 p / (9 : ℝ) ^ (k + 1) = 2 * (gapConst3 p / (9 : ℝ) ^ (k + 1)) := by ring
      rw [h2gc]; nlinarith
    have horth := hCondMean3_fiber_orthog v_min p hp0 hp1 k hk φ
    have hμ_le := hCondMean3_sq_le_fisherDiv3 v_min p hp0 hp1 k hk φ hφ_avg hφ_bd
    refine ⟨φ, hφ_or, hφ_ge, hgap_φ, horth.1, hμ_le, fun hfish_lt => ?_⟩
    have hproj_ge : 1 / 2 - fisherDiv3 v_min p k ≤
        hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) := by
      rw [horth.2]; linarith
    have hden_pos : 0 < 1 / 2 - fisherDiv3 v_min p k := by linarith
    have hproj_pos : 0 < hMean3 (k + 1) (hP3 v_min p (k + 1))
        (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) := lt_of_lt_of_le hden_pos hproj_ge
    refine ⟨hproj_pos, ?_⟩
    have hDir_proj : (hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun x => (φ x - hCondMean3 v_min p k φ x) ^ 2) -
          hMean3 (k + 2) (hP3 v_min p (k + 2))
            (fun y => doobK v_min p (k + 1) (fun z => φ z - hCondMean3 v_min p k φ z) y ^ 2)) ≤
        2 * (hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun x => φ x ^ 2) -
          hMean3 (k + 2) (hP3 v_min p (k + 2)) (fun y => doobK v_min p (k + 1) φ y ^ 2)) +
        2 * hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun x => hCondMean3 v_min p k φ x ^ 2) :=
      dirichlet_sub_le v_min p hp0 hp1 (k + 1) φ (hCondMean3 v_min p k φ)
    have hDir_bound : hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) -
          hMean3 (k + 2) (hP3 v_min p (k + 2))
            (fun y => doobK v_min p (k + 1) (fun z => φ z - hCondMean3 v_min p k φ z) y ^ 2) ≤
        2 * gapConst3 p / (9 : ℝ) ^ (k + 1) + 2 * fisherDiv3 v_min p k := by
      have h2gc : 2 * gapConst3 p / (9 : ℝ) ^ (k + 1) = 2 * (gapConst3 p / (9 : ℝ) ^ (k + 1)) := by ring
      rw [h2gc]; linarith
    have hnum_nn : 0 ≤ 2 * gapConst3 p / (9 : ℝ) ^ (k + 1) + 2 * fisherDiv3 v_min p k := by
      have hDir_nn : 0 ≤ hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) -
          hMean3 (k + 2) (hP3 v_min p (k + 2))
            (fun y => doobK v_min p (k + 1) (fun z => φ z - hCondMean3 v_min p k φ z) y ^ 2) := by
        have := doobK_data_processing v_min p hp0 hp1 (k + 1) (fun z => φ z - hCondMean3 v_min p k φ z)
        linarith
      linarith
    have heq : 1 - hMean3 (k + 2) (hP3 v_min p (k + 2))
            (fun y => doobK v_min p (k + 1) (fun z => φ z - hCondMean3 v_min p k φ z) y ^ 2) /
          hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) =
        (hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) -
          hMean3 (k + 2) (hP3 v_min p (k + 2))
            (fun y => doobK v_min p (k + 1) (fun z => φ z - hCondMean3 v_min p k φ z) y ^ 2)) /
          hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) := by
      field_simp [ne_of_gt hproj_pos]
    rw [heq]
    calc (hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) -
            hMean3 (k + 2) (hP3 v_min p (k + 2))
              (fun y => doobK v_min p (k + 1) (fun z => φ z - hCondMean3 v_min p k φ z) y ^ 2)) /
            hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2)
        ≤ (2 * gapConst3 p / (9 : ℝ) ^ (k + 1) + 2 * fisherDiv3 v_min p k) /
            hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) :=
          div_le_div_of_nonneg_right hDir_bound (le_of_lt hproj_pos)
      _ ≤ (2 * gapConst3 p / (9 : ℝ) ^ (k + 1) + 2 * fisherDiv3 v_min p k) /
            (1 / 2 - fisherDiv3 v_min p k) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hproj_ge



/-!
## Section 3: `5x + 1` Hull–Dobell `(16 w + 3)`-Cycle `O(25^{-L})` Analogue (`[MN3B]`),
## `2`-Line Superharmonic `L^∞` Barrier `#52(q = ∞)` (`[MN3A]`), &
## Exact Universal `f`-Divergence Hierarchy + `L^∞`-Bounded Log-Sobolev Equivalence (`[ML3B]`)
-/

/-- The `5x + 1` Hull–Dobell full-cycle affine map `w ↦ 16 w + 3` on `ZMod (5 ^ N)`. -/
def t16Map5 (N : ℕ) (x : ZMod (5 ^ N)) : ZMod (5 ^ N) := 16 * x + 3

/-- The `n`-th iterate `(16 w + 3)^[n]` on `ZMod (5 ^ N)`. -/
def t16Iter5 (N n : ℕ) (x : ZMod (5 ^ N)) : ZMod (5 ^ N) := (t16Map5 N)^[n] x

/-- Exact `5`-fiber arithmetic average on `ZMod (5 ^ (k + 1))`. -/
noncomputable def avgFiber5 (k : ℕ) (f : ZMod (5 ^ (k + 1)) → ℝ) (x : ZMod (5 ^ k)) : ℝ :=
  (5 : ℝ)⁻¹ * ∑ j ∈ Finset.range 5, f (((x.val + j * 5 ^ k : ℕ) : ZMod (5 ^ (k + 1))))

/-- Exact finite-modulus `3^k` Syracuse transfer operator `T_k` on `U_3(k)` (`[MN3A]`). -/
noncomputable def tMod3 (p : ℝ) (k : ℕ) (v : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) : ℝ :=
  (1 - p) * v (2 * u) +
    if u.val % 9 = 2 ∨ u.val % 9 = 8 then
      p * ∑ j ∈ Finset.range 3,
        v (((((2 : ZMod (3 ^ k)) * u - 1).val / 3 % 3 ^ (k - 1) + j * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k)))
    else 0

/-- Exact `L^∞` orbit-block superharmonic majorant `Φ_k^{(∞)}` on `U_3(k)` (`[MN3A]`). -/
noncomputable def phiInf3 (p : ℝ) (k : ℕ) (v : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) : ℝ :=
  (1 - p) * v (2 * u) +
    if u.val % 9 = 2 ∨ u.val % 9 = 8 then
      (3 * p) *
        max
          (v (((((2 : ZMod (3 ^ k)) * u - 1).val / 3 % 3 ^ (k - 1) + 0 * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))))
          (max
            (v (((((2 : ZMod (3 ^ k)) * u - 1).val / 3 % 3 ^ (k - 1) + 1 * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))))
            (v (((((2 : ZMod (3 ^ k)) * u - 1).val / 3 % 3 ^ (k - 1) + 2 * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k)))))
    else 0

/-- Exact level-`k` squared Hellinger divergence `E_{U_3(k+1)}[(√h_{k+1} - √(h_k ∘ proj))^2]`. -/
noncomputable def hellingerDiv3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((3 ^ (k + 1) : ℝ)⁻¹) *
    ∑ y ∈ unitSet3 (k + 1),
      (Real.sqrt (hP3 v_min p (k + 1) y) - Real.sqrt (hP3 v_min p k (projMod3 k y))) ^ 2

/-- Exact level-`k` forward KL divergence `E_{U_3(k+1)}[h_{k+1} log(h_{k+1} / (h_k ∘ proj))]`. -/
noncomputable def fwdKLDiv3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((3 ^ (k + 1) : ℝ)⁻¹) *
    ∑ y ∈ unitSet3 (k + 1),
      hP3 v_min p (k + 1) y * Real.log (hP3 v_min p (k + 1) y / hP3 v_min p k (projMod3 k y))

/-! ### Part 3A: `5x + 1` Hull–Dobell `(16 w + 3)` Full-Cycle Engine & `O(25^{-L})` Witness -/

private lemma five_pow_odd (N : ℕ) : 5 ^ N % 2 = 1 := by
  induction N with
  | zero => decide
  | succ N ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma isUnit_two_zmod5 (N : ℕ) : IsUnit (2 : ZMod (5 ^ N)) := by
  let inv2 : ZMod (5 ^ N) := (((5 ^ N + 1) / 2 : ℕ) : ZMod (5 ^ N))
  have hmul : (2 : ZMod (5 ^ N)) * inv2 = 1 := by
    dsimp only [inv2]
    have hodd := five_pow_odd N
    have h2 : 2 * ((5 ^ N + 1) / 2) = 5 ^ N + 1 := by omega
    calc (2 : ZMod (5 ^ N)) * (((5 ^ N + 1) / 2 : ℕ) : ZMod (5 ^ N))
        = ((2 * ((5 ^ N + 1) / 2) : ℕ) : ZMod (5 ^ N)) := by push_cast; rfl
      _ = ((5 ^ N + 1 : ℕ) : ZMod (5 ^ N)) := by rw [h2]
      _ = ((5 ^ N : ℕ) : ZMod (5 ^ N)) + 1 := by rw [Nat.cast_add, Nat.cast_one]
      _ = 1 := by rw [ZMod.natCast_self, zero_add]
  exact ⟨⟨2, inv2, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

private lemma isUnit_sixteen_zmod5 (N : ℕ) : IsUnit (16 : ZMod (5 ^ N)) := by
  have h := (isUnit_two_zmod5 N).pow 4
  norm_num at h; exact h

private lemma t16Iter5_closed_form (N n : ℕ) (x : ZMod (5 ^ N)) :
    t16Iter5 N n x = (16 : ZMod (5 ^ N)) ^ n * x + (((16 ^ n - 1) / 5 : ℕ) : ZMod (5 ^ N)) := by
  induction n with
  | zero => unfold t16Iter5; simp
  | succ n ih =>
    have hstep : t16Iter5 N (n + 1) x = 16 * t16Iter5 N n x + 3 := by
      unfold t16Iter5 t16Map5; rw [Function.iterate_succ_apply']
    rw [hstep, ih]
    have hdiv : 5 ∣ (16 ^ n - 1) := by have := sixteen_pow_mod5 n; omega
    have hge : 1 ≤ 16 ^ n := Nat.one_le_pow n 16 (by decide)
    have hnat : 16 * ((16 ^ n - 1) / 5) + 3 = (16 ^ (n + 1) - 1) / 5 := by
      have h1 : 5 * ((16 ^ n - 1) / 5) = 16 ^ n - 1 := Nat.mul_div_cancel' hdiv
      have h2 : 16 ^ (n + 1) = 16 * 16 ^ n := pow_succ' 16 n
      omega
    rw [← hnat]; push_cast; rw [pow_succ' (16 : ZMod (5 ^ N)) n]; ring

private lemma sixteen_pow_mod_five_pow_eq_one_iff (N n : ℕ) :
    16 ^ n % 5 ^ (N + 1) = 1 ↔ 5 ^ N ∣ n := by
  set M := 5 ^ N
  have hM_pos : 0 < M := pow_pos (by decide) N
  have h1_lt : 1 < 5 ^ (N + 1) := by
    have : 5 ^ 1 ≤ 5 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hM_eq1 : 16 ^ M % 5 ^ (N + 1) = 1 := by
    rcases sixteen_pow_five_pow_lte N with ⟨a, ha, _⟩
    dsimp only [M]
    rw [ha, mul_comm a (5 ^ (N + 1)), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1_lt]
  constructor
  · intro hmod
    set d := Nat.gcd n M
    have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n M
    have hd_dvd_M : d ∣ M := Nat.gcd_dvd_right n M
    have h16d_eq1 : 16 ^ d % 5 ^ (N + 1) = 1 := by
      have hpow_z : ∀ m : ℕ, 16 ^ m % 5 ^ (N + 1) = 1 → (16 : ZMod (5 ^ (N + 1))) ^ m = 1 := fun m hm => by
        apply ZMod.val_injective (5 ^ (N + 1))
        have hcast : (16 : ZMod (5 ^ (N + 1))) ^ m = ((16 ^ m : ℕ) : ZMod (5 ^ (N + 1))) := by push_cast; rfl
        have h1v : (1 : ZMod (5 ^ (N + 1))).val = 1 := by
          have e : (1 : ZMod (5 ^ (N + 1))) = ((1 : ℕ) : ZMod (5 ^ (N + 1))) := by norm_num
          rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]
        rw [hcast, ZMod.val_natCast, hm, h1v]
      have hzn := hpow_z n hmod
      have hzM := hpow_z M hM_eq1
      have hzd : (16 : ZMod (5 ^ (N + 1))) ^ d = 1 := by
        have hbez := Nat.gcd_eq_gcd_ab n M
        rcases isUnit_sixteen_zmod5 (N + 1) with ⟨u, hu⟩
        have hgn : u ^ n = 1 := Units.ext (by simp [hu, hzn])
        have hgM : u ^ M = 1 := Units.ext (by simp [hu, hzM])
        have hgd_z : u ^ (d : ℤ) = 1 := by
          rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hgn, hgM,
            one_zpow, one_zpow, one_mul]
        have hgd : u ^ d = 1 := by rwa [zpow_natCast] at hgd_z
        simpa [hu] using congrArg Units.val hgd
      have hv := congrArg ZMod.val hzd
      have hcast : (16 : ZMod (5 ^ (N + 1))) ^ d = ((16 ^ d : ℕ) : ZMod (5 ^ (N + 1))) := by push_cast; rfl
      have h1v : (1 : ZMod (5 ^ (N + 1))).val = 1 := by
        have e : (1 : ZMod (5 ^ (N + 1))) = ((1 : ℕ) : ZMod (5 ^ (N + 1))) := by norm_num
        rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt h1_lt]
      rwa [hcast, ZMod.val_natCast, h1v] at hv
    have hprime5 : Nat.Prime 5 := by decide
    rcases (Nat.dvd_prime_pow hprime5).mp hd_dvd_M with ⟨j, hj_le, hdj⟩
    have hj_eq : j = N := by
      by_contra hne
      have hj_lt : j < N := lt_of_le_of_ne hj_le hne
      have hd_dvd_prev : d ∣ 5 ^ (N - 1) := by rw [hdj]; exact pow_dvd_pow 5 (by omega)
      rcases hd_dvd_prev with ⟨c, hc⟩
      have hpow1 : 16 ^ (5 ^ (N - 1)) % 5 ^ (N + 1) = 1 := by
        rw [hc, pow_mul, Nat.pow_mod, h16d_eq1, one_pow, Nat.mod_eq_of_lt h1_lt]
      rcases sixteen_pow_five_pow_lte (N - 1) with ⟨a, ha, hamod⟩
      have hN1 : (N - 1) + 1 = N := by omega
      rw [ha, hN1] at hpow1
      have hdvd_a : 5 ^ (N + 1) ∣ a * 5 ^ N := by
        have := Nat.div_add_mod (1 + a * 5 ^ N) (5 ^ (N + 1))
        have hsub : 5 ^ (N + 1) ∣ (1 + a * 5 ^ N) - 1 := ⟨(1 + a * 5 ^ N) / 5 ^ (N + 1), by omega⟩
        simpa only [Nat.add_sub_cancel_left] using hsub
      rw [pow_succ' 5 N, mul_comm a] at hdvd_a
      have h5a : 5 ∣ a := (mul_dvd_mul_iff_left (by positivity : 5 ^ N ≠ 0)).mp (by rwa [mul_comm (5 ^ N) 5])
      exact hamod (Nat.mod_eq_zero_of_dvd h5a)
    dsimp only [M] at hdj ⊢
    rw [← hj_eq, ← hdj]; exact hd_dvd_n
  · rintro ⟨c, rfl⟩
    rw [pow_mul, Nat.pow_mod, hM_eq1, one_pow, Nat.mod_eq_of_lt h1_lt]

private lemma t16Iter5_zero_eq_iff (N n : ℕ) :
    t16Iter5 N n 0 = 0 ↔ 5 ^ N ∣ n := by
  have hdiv : 5 ∣ (16 ^ n - 1) := by have := sixteen_pow_mod5 n; omega
  have hge : 1 ≤ 16 ^ n := Nat.one_le_pow n 16 (by decide)
  have h5_eq : 5 * ((16 ^ n - 1) / 5) = 16 ^ n - 1 := Nat.mul_div_cancel' hdiv
  have hiff1 : t16Iter5 N n 0 = 0 ↔ 5 ^ (N + 1) ∣ (16 ^ n - 1) := by
    rw [t16Iter5_closed_form, mul_zero, zero_add, ZMod.natCast_eq_zero_iff]
    rw [pow_succ' 5 N, ← h5_eq, mul_dvd_mul_iff_left (by decide : 5 ≠ 0),
      Nat.mul_div_right _ (by decide)]
  rw [hiff1]
  have h1_lt : 1 < 5 ^ (N + 1) := by
    have : 5 ^ 1 ≤ 5 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hmod_iff : 5 ^ (N + 1) ∣ (16 ^ n - 1) ↔ 16 ^ n % 5 ^ (N + 1) = 1 := by
    constructor
    · rintro ⟨c, hc⟩
      have h1 : 16 ^ n = 5 ^ (N + 1) * c + 1 := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h1_lt]
    · intro hm
      have := Nat.div_add_mod (16 ^ n) (5 ^ (N + 1))
      exact ⟨16 ^ n / 5 ^ (N + 1), by omega⟩
  rw [hmod_iff, sixteen_pow_mod_five_pow_eq_one_iff]

private lemma t16Iter5_period (N : ℕ) (x : ZMod (5 ^ N)) :
    t16Iter5 N (5 ^ N) x = x := by
  have h0 : t16Iter5 N (5 ^ N) 0 = 0 := (t16Iter5_zero_eq_iff N (5 ^ N)).mpr (dvd_refl _)
  rcases sixteen_pow_five_pow_lte N with ⟨a, ha, _⟩
  have h16_eq1 : (16 : ZMod (5 ^ N)) ^ (5 ^ N) = 1 := by
    have hcast : (16 : ZMod (5 ^ N)) ^ (5 ^ N) = ((16 ^ (5 ^ N) : ℕ) : ZMod (5 ^ N)) := by push_cast; rfl
    rw [hcast, ha, pow_succ' 5 N, show a * (5 * 5 ^ N) = (a * 5) * 5 ^ N by ring,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  rw [t16Iter5_closed_form] at h0 ⊢
  rw [mul_zero, zero_add] at h0
  rw [h16_eq1, one_mul, h0, add_zero]

private lemma t16Map5_bijective (N : ℕ) : Function.Bijective (t16Map5 N) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y hxy => ?_, rfl⟩
  unfold t16Map5 at hxy
  have hsub : (16 : ZMod (5 ^ N)) * (x - y) = 0 := by linear_combination hxy
  exact sub_eq_zero.mp ((isUnit_sixteen_zmod5 N).mul_left_cancel (by rw [mul_zero]; exact hsub))

private lemma t16Iter5_add (N m n : ℕ) (x : ZMod (5 ^ N)) :
    t16Iter5 N (m + n) x = t16Iter5 N m (t16Iter5 N n x) := by
  unfold t16Iter5; exact Function.iterate_add_apply (t16Map5 N) m n x

/-- Exact Hull–Dobell full single-cycle bijection `n ↦ t16Iter5 N n 0` from `Fin (5 ^ N)` onto `ZMod (5 ^ N)`. -/
lemma t16Iter5_zero_bijective (N : ℕ) :
    Function.Bijective (fun n : Fin (5 ^ N) => t16Iter5 N n.val 0) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun a b hab => Fin.ext ?_, by simp [ZMod.card]⟩
  wlog hle : a.val ≤ b.val generalizing a b
  · exact (this b a hab.symm (le_of_not_ge hle)).symm
  have h0 : t16Iter5 N (b.val - a.val) 0 = 0 := by
    apply ((t16Map5_bijective N).iterate a.val).1
    change t16Iter5 N a.val (t16Iter5 N (b.val - a.val) 0) = t16Iter5 N a.val 0
    rw [← t16Iter5_add, Nat.add_sub_cancel' hle]; exact hab.symm
  have hdvd := (t16Iter5_zero_eq_iff N (b.val - a.val)).mp h0
  have hlt : b.val - a.val < 5 ^ N := by omega
  have hzero : b.val - a.val = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (by omega) hdvd; omega
  omega

/-- Exact unique `(16 w + 3)` cycle index `cycleIdx5 N y < 5 ^ N`. -/
noncomputable def cycleIdx5 (N : ℕ) (y : ZMod (5 ^ N)) : ℕ :=
  (Function.surjInv (t16Iter5_zero_bijective N).2 y).val

/-- `5x + 1` pure-wavelet `(16 w + 3)`-cycle cosine witness `gStar5 L (y_n) = cos(2 π n / 5^L)`. -/
noncomputable def gStar5 (L : ℕ) (y : ZMod (5 ^ L)) : ℝ :=
  Real.cos (2 * Real.pi * (cycleIdx5 L y : ℝ) / (5 ^ L : ℝ))

/-- `5x + 1` pure-wavelet `(16 w + 3)`-cycle sine witness `sStar5 L (y_n) = sin(2 π n / 5^L)`. -/
noncomputable def sStar5 (L : ℕ) (y : ZMod (5 ^ L)) : ℝ :=
  Real.sin (2 * Real.pi * (cycleIdx5 L y : ℝ) / (5 ^ L : ℝ))

private lemma cycleIdx5_t16Iter5 (N r : ℕ) (y : ZMod (5 ^ N)) :
    cycleIdx5 N (t16Iter5 N r y) = (cycleIdx5 N y + r) % 5 ^ N := by
  have hspec : t16Iter5 N (cycleIdx5 N y) 0 = y := Function.surjInv_eq (t16Iter5_zero_bijective N).2 y
  have hlt : cycleIdx5 N (t16Iter5 N r y) < 5 ^ N := (Function.surjInv (t16Iter5_zero_bijective N).2 _).isLt
  have hmod : t16Iter5 N (cycleIdx5 N y + r) 0 = t16Iter5 N ((cycleIdx5 N y + r) % 5 ^ N) 0 := by
    set n := cycleIdx5 N y + r
    have hdm : n = n % 5 ^ N + (n / 5 ^ N) * 5 ^ N := by have := Nat.div_add_mod n (5 ^ N); linarith
    have hper : ∀ k : ℕ, t16Iter5 N (k * 5 ^ N) 0 = 0 := fun k => by
      induction k with
      | zero => unfold t16Iter5; simp
      | succ k ih => rw [Nat.succ_mul, t16Iter5_add, t16Iter5_period, ih]
    conv_lhs => rw [hdm]
    rw [t16Iter5_add, hper]
  have heq : t16Iter5 N (cycleIdx5 N (t16Iter5 N r y)) 0 = t16Iter5 N ((cycleIdx5 N y + r) % 5 ^ N) 0 := by
    have hspec2 : t16Iter5 N (cycleIdx5 N (t16Iter5 N r y)) 0 = t16Iter5 N r y :=
      Function.surjInv_eq (t16Iter5_zero_bijective N).2 _
    conv_lhs => rw [hspec2, ← hspec, ← t16Iter5_add, add_comm r, hmod]
  have hfin : (⟨cycleIdx5 N (t16Iter5 N r y), hlt⟩ : Fin (5 ^ N)) =
      ⟨(cycleIdx5 N y + r) % 5 ^ N, Nat.mod_lt _ (pow_pos (by decide) N)⟩ :=
    (t16Iter5_zero_bijective N).1 heq
  exact congrArg Fin.val hfin

private lemma sum_range_five_perm (g : ℕ → ℝ) (q a : ℕ) (ha : a % 5 ≠ 0) :
    ∑ j ∈ Finset.range 5, g ((q + a * j) % 5) = ∑ j ∈ Finset.range 5, g j := by
  let f : Fin 5 → Fin 5 := fun j => ⟨(q + a * j.val) % 5, Nat.mod_lt _ (by decide)⟩
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun x y hxy => Fin.ext ?_, rfl⟩
    have hv : (q + a * x.val) % 5 = (q + a * y.val) % 5 := congrArg Fin.val hxy
    wlog hle : x.val ≤ y.val generalizing x y
    · exact (this y x hxy.symm hv.symm (le_of_not_ge hle)).symm
    have hdvd : 5 ∣ a * (y.val - x.val) := by
      have h1 : q + a * y.val = (q + a * x.val) + a * (y.val - x.val) := by
        rw [Nat.mul_sub_left_distrib]; have := Nat.mul_le_mul_left a hle; omega
      have h2 := Nat.div_add_mod (q + a * x.val) 5
      have h3 := Nat.div_add_mod (q + a * y.val) 5
      exact ⟨(q + a * y.val) / 5 - (q + a * x.val) / 5, by omega⟩
    have hprime5 : Nat.Prime 5 := by decide
    rcases (Nat.Prime.dvd_mul hprime5).mp hdvd with h5a | h5d
    · exfalso; exact ha (Nat.mod_eq_zero_of_dvd h5a)
    · have hlt : y.val - x.val < 5 := by omega
      have hz : y.val - x.val = 0 := by
        by_contra hne; have := Nat.le_of_dvd (by omega) h5d; omega
      omega
  rw [← Fin.sum_univ_eq_sum_range (fun j => g ((q + a * j) % 5)),
    ← Fin.sum_univ_eq_sum_range g]
  exact Fintype.sum_bijective f hbij _ _ (fun _ => rfl)

private lemma avgFiber5_gStar5_and_sStar5 (k : ℕ) (x : ZMod (5 ^ k)) :
    avgFiber5 k (gStar5 (k + 1)) x = 0 ∧ avgFiber5 k (sStar5 (k + 1)) x = 0 := by
  rcases sixteen_pow_five_pow_lte k with ⟨a, ha, hamod⟩
  have hshift : ∀ (y : ZMod (5 ^ (k + 1))) (j : ℕ),
      t16Iter5 (k + 1) (j * 5 ^ k) y = y + ((a * j * 5 ^ k : ℕ) : ZMod (5 ^ (k + 1))) := fun y j => by
    induction j with
    | zero => simp [t16Iter5]
    | succ j ih =>
      rw [Nat.succ_mul, add_comm (j * 5 ^ k) (5 ^ k), t16Iter5_add, ih, t16Iter5_closed_form]
      have h16_eq1 : (16 : ZMod (5 ^ (k + 1))) ^ (5 ^ k) = 1 := by
        have hcast : (16 : ZMod (5 ^ (k + 1))) ^ (5 ^ k) =
            ((16 ^ (5 ^ k) : ℕ) : ZMod (5 ^ (k + 1))) := by push_cast; rfl
        rw [hcast, ha, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      have hdiv5 : (16 ^ (5 ^ k) - 1) / 5 = a * 5 ^ k := by
        rw [ha, Nat.add_sub_cancel_left, pow_succ' 5 k,
          show a * (5 * 5 ^ k) = 5 * (a * 5 ^ k) by ring, Nat.mul_div_right _ (by decide)]
      rw [h16_eq1, one_mul, hdiv5]; push_cast; ring
  let y0 : ZMod (5 ^ (k + 1)) := ((x.val : ℕ) : ZMod (5 ^ (k + 1)))
  have hpt : ∀ j : ℕ, t16Iter5 (k + 1) (j * 5 ^ k) y0 =
      ((x.val + ((a * j) % 5) * 5 ^ k : ℕ) : ZMod (5 ^ (k + 1))) := fun j => by
    rw [hshift y0 j]; dsimp only [y0]
    have hdm : a * j = 5 * ((a * j) / 5) + (a * j) % 5 := (Nat.div_add_mod (a * j) 5).symm
    have h5 : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
    have hnat : x.val + a * j * 5 ^ k =
        5 ^ (k + 1) * ((a * j) / 5) + (x.val + ((a * j) % 5) * 5 ^ k) := by
      conv_lhs => rw [hdm]
      rw [h5]; ring
    rw [← Nat.cast_add, hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have h5ne : (5 : ℝ) ^ k ≠ 0 := by positivity
  have h5sR : (5 : ℝ) ^ (k + 1) = 5 * (5 : ℝ) ^ k := pow_succ' (5 : ℝ) k
  have hidx : ∀ j : ℕ, ∃ m : ℤ,
      2 * Real.pi * (cycleIdx5 (k + 1) (t16Iter5 (k + 1) (j * 5 ^ k) y0) : ℝ) / (5 ^ (k + 1) : ℝ) =
      (2 * Real.pi * (cycleIdx5 (k + 1) y0 : ℝ) / (5 ^ (k + 1) : ℝ) +
        2 * Real.pi * ((j : ℝ) * (1 : ℝ)) / 5) + (m : ℝ) * (2 * Real.pi) := fun j => by
    rw [cycleIdx5_t16Iter5]
    set n := cycleIdx5 (k + 1) y0 + j * 5 ^ k
    have hrem : ((n % 5 ^ (k + 1) : ℕ) : ℝ) =
        (cycleIdx5 (k + 1) y0 : ℝ) + (j : ℝ) * (5 : ℝ) ^ k -
        ((n / 5 ^ (k + 1) : ℕ) : ℝ) * (5 : ℝ) ^ (k + 1) := by
      have h1 := Nat.div_add_mod n (5 ^ (k + 1))
      have h2 : (5 : ℝ) ^ (k + 1) * ((n / 5 ^ (k + 1) : ℕ) : ℝ) + ((n % 5 ^ (k + 1) : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast h1
      have hn : (n : ℝ) = (cycleIdx5 (k + 1) y0 : ℝ) + (j : ℝ) * (5 : ℝ) ^ k := by dsimp only [n]; push_cast; rfl
      linarith
    refine ⟨- ((n / 5 ^ (k + 1) : ℕ) : ℤ), ?_⟩
    have hcast_q : (((- ((n / 5 ^ (k + 1) : ℕ) : ℤ) : ℤ) : ℝ)) = - ((n / 5 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hrem, hcast_q, h5sR]; field_simp [h5ne]; ring
  have hnd : ¬ ((5 : ℕ) : ℤ) ∣ (1 : ℤ) := by decide
  have h5R : ((5 : ℕ) : ℝ) = 5 := by norm_num
  constructor
  · unfold avgFiber5
    rw [← sum_range_five_perm (fun r => gStar5 (k + 1) (((x.val + r * 5 ^ k : ℕ) : ZMod (5 ^ (k + 1))))) 0 a hamod]
    have hterm : ∀ j ∈ Finset.range 5,
        gStar5 (k + 1) (((x.val + ((0 + a * j) % 5) * 5 ^ k : ℕ) : ZMod (5 ^ (k + 1)))) =
        Real.cos (2 * Real.pi * (cycleIdx5 (k + 1) y0 : ℝ) / (5 ^ (k + 1) : ℝ) +
          2 * Real.pi * ((j : ℝ) * ((1 : ℤ) : ℝ)) / ((5 : ℕ) : ℝ)) := fun j _ => by
      simp only [zero_add, Int.cast_one, h5R]; rw [← hpt j]; unfold gStar5
      rcases hidx j with ⟨m, hm⟩; rw [hm, cos_two_pi_int_mul_add]
    rw [Finset.sum_congr rfl hterm, sum_cos_shift_dirichlet 5 (by decide) 1 hnd _, mul_zero]
  · unfold avgFiber5
    rw [← sum_range_five_perm (fun r => sStar5 (k + 1) (((x.val + r * 5 ^ k : ℕ) : ZMod (5 ^ (k + 1))))) 0 a hamod]
    have hterm : ∀ j ∈ Finset.range 5,
        sStar5 (k + 1) (((x.val + ((0 + a * j) % 5) * 5 ^ k : ℕ) : ZMod (5 ^ (k + 1)))) =
        Real.sin (2 * Real.pi * (cycleIdx5 (k + 1) y0 : ℝ) / (5 ^ (k + 1) : ℝ) +
          2 * Real.pi * ((j : ℝ) * ((1 : ℤ) : ℝ)) / ((5 : ℕ) : ℝ)) := fun j _ => by
      simp only [zero_add, Int.cast_one, h5R]; rw [← hpt j]; unfold sStar5
      rcases hidx j with ⟨m, hm⟩; rw [hm, sin_two_pi_int_mul_add]
    rw [Finset.sum_congr rfl hterm, sum_sin_shift_dirichlet 5 (by decide) 1 hnd _, mul_zero]

private lemma gStar5_sStar5_shift_sq_le (N r : ℕ) (x : ZMod (5 ^ N)) :
    (gStar5 N (t16Iter5 N r x) - gStar5 N x) ^ 2 ≤ 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (25 : ℝ) ^ N ∧
    (sStar5 N (t16Iter5 N r x) - sStar5 N x) ^ 2 ≤ 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (25 : ℝ) ^ N := by
  have h5ne : (5 : ℝ) ^ N ≠ 0 := by positivity
  have h25eq : ((5 : ℝ) ^ N) ^ 2 = (25 : ℝ) ^ N := by
    rw [← pow_mul, mul_comm N 2, pow_mul]; norm_num
  set n := cycleIdx5 N x + r
  have hdm : ((n % 5 ^ N : ℕ) : ℝ) =
      (cycleIdx5 N x : ℝ) + (r : ℝ) - ((n / 5 ^ N : ℕ) : ℝ) * (5 : ℝ) ^ N := by
    have h1 := Nat.div_add_mod n (5 ^ N)
    have h2 : (5 : ℝ) ^ N * ((n / 5 ^ N : ℕ) : ℝ) + ((n % 5 ^ N : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
    have hn : (n : ℝ) = (cycleIdx5 N x : ℝ) + (r : ℝ) := by dsimp only [n]; push_cast; rfl
    linarith
  have hcast_q : (((- ((n / 5 ^ N : ℕ) : ℤ) : ℤ) : ℝ)) = - ((n / 5 ^ N : ℕ) : ℝ) := by
    rw [Int.cast_neg, Int.cast_natCast]
  have hang : 2 * Real.pi * (cycleIdx5 N (t16Iter5 N r x) : ℝ) / (5 ^ N : ℝ) =
      2 * Real.pi * ((cycleIdx5 N x : ℝ) + (r : ℝ)) / (5 ^ N : ℝ) +
        ((- ((n / 5 ^ N : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [cycleIdx5_t16Iter5, hdm, hcast_q]; field_simp [h5ne]; ring
  have hdiff_eq : 2 * Real.pi * ((cycleIdx5 N x : ℝ) + (r : ℝ)) / (5 ^ N : ℝ) -
      2 * Real.pi * (cycleIdx5 N x : ℝ) / (5 ^ N : ℝ) = 2 * Real.pi * (r : ℝ) / (5 ^ N : ℝ) := by
    field_simp [h5ne]; ring
  have habs_bound : |2 * Real.pi * (r : ℝ) / (5 ^ N : ℝ)| = 2 * Real.pi * (r : ℝ) / (5 ^ N : ℝ) :=
    abs_of_nonneg (by positivity)
  have hsq_rhs : (2 * Real.pi * (r : ℝ) / (5 ^ N : ℝ)) ^ 2 = 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (25 : ℝ) ^ N := by
    rw [div_pow, h25eq]; ring
  constructor
  · unfold gStar5; rw [hang, cos_two_pi_int_mul_add]
    have hle := abs_cos_sub_cos_le (2 * Real.pi * ((cycleIdx5 N x : ℝ) + (r : ℝ)) / (5 ^ N : ℝ))
      (2 * Real.pi * (cycleIdx5 N x : ℝ) / (5 ^ N : ℝ))
    rw [hdiff_eq, habs_bound] at hle
    have hsq : |Real.cos (2 * Real.pi * ((cycleIdx5 N x : ℝ) + (r : ℝ)) / (5 ^ N : ℝ)) -
          Real.cos (2 * Real.pi * (cycleIdx5 N x : ℝ) / (5 ^ N : ℝ))| ^ 2 ≤
        (2 * Real.pi * (r : ℝ) / (5 ^ N : ℝ)) ^ 2 := by nlinarith [abs_nonneg (Real.cos (2 * Real.pi * ((cycleIdx5 N x : ℝ) + (r : ℝ)) / (5 ^ N : ℝ)) - Real.cos (2 * Real.pi * (cycleIdx5 N x : ℝ) / (5 ^ N : ℝ)))]
    rwa [sq_abs, hsq_rhs] at hsq
  · unfold sStar5; rw [hang, sin_two_pi_int_mul_add]
    have hle := abs_sin_sub_sin_le (2 * Real.pi * ((cycleIdx5 N x : ℝ) + (r : ℝ)) / (5 ^ N : ℝ))
      (2 * Real.pi * (cycleIdx5 N x : ℝ) / (5 ^ N : ℝ))
    rw [hdiff_eq, habs_bound] at hle
    have hsq : |Real.sin (2 * Real.pi * ((cycleIdx5 N x : ℝ) + (r : ℝ)) / (5 ^ N : ℝ)) -
          Real.sin (2 * Real.pi * (cycleIdx5 N x : ℝ) / (5 ^ N : ℝ))| ^ 2 ≤
        (2 * Real.pi * (r : ℝ) / (5 ^ N : ℝ)) ^ 2 := by nlinarith [abs_nonneg (Real.sin (2 * Real.pi * ((cycleIdx5 N x : ℝ) + (r : ℝ)) / (5 ^ N : ℝ)) - Real.sin (2 * Real.pi * (cycleIdx5 N x : ℝ) / (5 ^ N : ℝ)))]
    rwa [sq_abs, hsq_rhs] at hsq

/-! ### Part 3B: `[MN3A]` `2`-Line Superharmonic `L^∞` Barrier `#52(q = ∞)` -/

private lemma tMod3_le_phiInf3 (p : ℝ) (hp0 : 0 < p) (k : ℕ) (v : ZMod (3 ^ k) → ℝ)
    (u : ZMod (3 ^ k)) :
    tMod3 p k v u ≤ phiInf3 p k v u := by
  unfold tMod3 phiInf3
  split_ifs
  · have h3sum : ∀ a b c : ℝ, a + b + c ≤ 3 * max a (max b c) := fun a b c => by
      have ha : a ≤ max a (max b c) := le_max_left _ _
      have hb : b ≤ max a (max b c) := le_trans (le_max_left _ _) (le_max_right _ _)
      have hc : c ≤ max a (max b c) := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hle := h3sum
      (v (((((2 : ZMod (3 ^ k)) * u - 1).val / 3 % 3 ^ (k - 1) + 0 * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))))
      (v (((((2 : ZMod (3 ^ k)) * u - 1).val / 3 % 3 ^ (k - 1) + 1 * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))))
      (v (((((2 : ZMod (3 ^ k)) * u - 1).val / 3 % 3 ^ (k - 1) + 2 * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))))
    nlinarith
  · exact le_refl _

private lemma sum_unitSet3_two_mul (k : ℕ) (hk : 1 ≤ k) (v : ZMod (3 ^ k) → ℝ) :
    ∑ u ∈ unitSet3 k, v (2 * u) = ∑ u ∈ unitSet3 k, v u := by
  have himg : (unitSet3 k).image (fun u : ZMod (3 ^ k) => 2 * u) = unitSet3 k := by
    have hsub : (unitSet3 k).image (fun u : ZMod (3 ^ k) => 2 * u) ⊆ unitSet3 k := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      unfold unitSet3 at hu ⊢; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hm : (2 * u).val % 3 = (2 * u.val) % 3 := by
        simpa only [pow_one] using val_mod3_two_pow_mul k 1 hk u
      rw [hm]; omega
    have hinj : Set.InjOn (fun u : ZMod (3 ^ k) => 2 * u) (unitSet3 k) := fun a _ b _ hab =>
      (isUnit_two_zmod3 k).mul_left_cancel hab
    have hcard : ((unitSet3 k).image (fun u : ZMod (3 ^ k) => 2 * u)).card = (unitSet3 k).card :=
      Finset.card_image_of_injOn hinj
    exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  have hinj : Set.InjOn (fun u : ZMod (3 ^ k) => 2 * u) (unitSet3 k) := fun a _ b _ hab =>
    (isUnit_two_zmod3 k).mul_left_cancel hab
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]

private lemma sum_tMod3_unitSet3 (p : ℝ) (k : ℕ) (hk : 2 ≤ k) (v : ZMod (3 ^ k) → ℝ) :
    ∑ u ∈ unitSet3 k, tMod3 p k v u = ∑ u ∈ unitSet3 k, v u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  unfold tMod3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_unitSet3_two_mul (m + 1) (by omega) v]
  have hact_eq : (unitSet3 (m + 1)).filter (fun u : ZMod (3 ^ (m + 1)) => u.val % 9 = 2 ∨ u.val % 9 = 8) =
      (unitSet3 m).image (branchEmbThree 1 m) := by
    have h9 : 9 ∣ 3 ^ (m + 1) := by
      have : 9 = 3 ^ 2 := by decide
      rw [this]; exact pow_dvd_pow 3 (by omega)
    ext u; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hu9⟩
      have hact1 : (2 ^ 1 * u.val) % 3 = 1 := by omega
      have hmem : u ∈ Finset.univ.image (branchEmbThree 1 m) := by
        rw [branchEmbThree_image_eq_act 1 m]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hact1⟩
      rcases Finset.mem_image.mp hmem with ⟨w, _, rfl⟩
      refine ⟨w, ?_, rfl⟩
      unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hw0
      -- If w.val % 3 = 0 then (3 * w.val + 1) % 9 = 1, so (2 * u) % 9 = 1, so u % 9 = 5, contradicting u % 9 ∈ {2, 8}!
      have h2u : (2 : ZMod (3 ^ (m + 1))) * branchEmbThree 1 m w = ((3 * w.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
        unfold branchEmbThree; rw [pow_one, ← mul_assoc, two_mul_inv2Three, one_mul]
      have hlt : 3 * w.val + 1 < 3 ^ (m + 1) := by have := w.val_lt; rw [pow_succ']; omega
      have h2u_val : ((2 : ZMod (3 ^ (m + 1))) * branchEmbThree 1 m w).val = 3 * w.val + 1 := by
        rw [h2u, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hmod9 : ((2 : ZMod (3 ^ (m + 1))) * branchEmbThree 1 m w).val % 9 =
          (2 * (branchEmbThree 1 m w).val) % 9 := by
        have heq : (2 : ZMod (3 ^ (m + 1))) * branchEmbThree 1 m w =
            ((2 * (branchEmbThree 1 m w).val : ℕ) : ZMod (3 ^ (m + 1))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (branchEmbThree 1 m w)]
          push_cast; rfl
        rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h9]
      rw [h2u_val] at hmod9
      have h3w9 : (3 * w.val + 1) % 9 = 1 := by omega
      omega
    · rintro ⟨w, hw, rfl⟩
      unfold unitSet3 at hw ⊢; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have h2u : (2 : ZMod (3 ^ (m + 1))) * branchEmbThree 1 m w = ((3 * w.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
        unfold branchEmbThree; rw [pow_one, ← mul_assoc, two_mul_inv2Three, one_mul]
      have hlt : 3 * w.val + 1 < 3 ^ (m + 1) := by have := w.val_lt; rw [pow_succ']; omega
      have hmod9 : (2 * (branchEmbThree 1 m w).val) % 9 = (3 * w.val + 1) % 9 := by
        have heq : (2 : ZMod (3 ^ (m + 1))) * branchEmbThree 1 m w =
            ((2 * (branchEmbThree 1 m w).val : ℕ) : ZMod (3 ^ (m + 1))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (branchEmbThree 1 m w)]
          push_cast; rfl
        have h1 : ((2 : ZMod (3 ^ (m + 1))) * branchEmbThree 1 m w).val % 9 =
            (2 * (branchEmbThree 1 m w).val) % 9 := by
          rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h9]
        rw [← h1, h2u, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have h3w9 : (3 * w.val + 1) % 9 = 4 ∨ (3 * w.val + 1) % 9 = 7 := by omega
      have hu9 : (branchEmbThree 1 m w).val % 9 = 2 ∨ (branchEmbThree 1 m w).val % 9 = 8 := by omega
      exact ⟨by omega, hu9⟩
  have hsum_act : ∑ u ∈ unitSet3 (m + 1),
        (if u.val % 9 = 2 ∨ u.val % 9 = 8 then
          p * ∑ j ∈ Finset.range 3,
            v (((((2 : ZMod (3 ^ (m + 1))) * u - 1).val / 3 % 3 ^ (m + 1 - 1) +
              j * 3 ^ (m + 1 - 1) : ℕ) : ZMod (3 ^ (m + 1))))
        else 0) = p * ∑ u ∈ unitSet3 (m + 1), v u := by
    rw [← Finset.sum_filter, hact_eq, Finset.sum_image (fun a _ b _ h => branchEmbThree_inj 1 m h),
      ← Finset.mul_sum]
    congr 1
    have hpt : ∀ w ∈ unitSet3 m,
        ∑ j ∈ Finset.range 3,
          v (((((2 : ZMod (3 ^ (m + 1))) * branchEmbThree 1 m w - 1).val / 3 % 3 ^ (m + 1 - 1) +
            j * 3 ^ (m + 1 - 1) : ℕ) : ZMod (3 ^ (m + 1)))) =
        ∑ j ∈ Finset.range 3, v (((w.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := fun w _ => by
      have hpow : (2 : ZMod (3 ^ (m + 1))) * branchEmbThree 1 m w - 1 =
          ((3 * w.val : ℕ) : ZMod (3 ^ (m + 1))) := by
        unfold branchEmbThree
        rw [pow_one, ← mul_assoc, two_mul_inv2Three, one_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hlt : 3 * w.val < 3 ^ (m + 1) := by have := w.val_lt; rw [pow_succ']; omega
      rw [Nat.add_sub_cancel, hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
        Nat.mul_div_right _ (by decide), Nat.mod_eq_of_lt w.val_lt]
    rw [Finset.sum_congr rfl hpt]
    -- Fiber sum over unitSet3 m equals sum over unitSet3 (m + 1)
    have hunit_fib : ∑ u ∈ unitSet3 (m + 1), v u =
        ∑ w ∈ unitSet3 m, ∑ j ∈ Finset.range 3, v (((w.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
      have h1 : ∑ u ∈ unitSet3 (m + 1), v u =
          ∑ u : ZMod (3 ^ (m + 1)), if u.val % 3 = 0 then 0 else v u := by
        unfold unitSet3; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun u _ => by by_cases h : u.val % 3 = 0 <;> simp [h])
      rw [h1, sum_zmod_eq_sum_fiber]
      have h2 : ∑ w ∈ unitSet3 m, ∑ j ∈ Finset.range 3, v (((w.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
          ∑ w : ZMod (3 ^ m), if w.val % 3 = 0 then 0 else
            ∑ j ∈ Finset.range 3, v (((w.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
        unfold unitSet3; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun w _ => by by_cases h : w.val % 3 = 0 <;> simp [h])
      rw [h2]; refine Finset.sum_congr rfl (fun w _ => ?_)
      have hy_mod : ∀ j : ℕ, (((w.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 = w.val % 3 := fun j => by
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
        have h3m : 3 ^ m % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
        rw [Nat.add_mod, Nat.mul_mod, h3m]; simp
      by_cases hw0 : w.val % 3 = 0
      · simp only [hw0, ↓reduceIte]
        refine Finset.sum_eq_zero (fun j _ => ?_); have hm' := hy_mod j; simp only [hm', hw0, ↓reduceIte]
      · simp only [hw0, ↓reduceIte]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hne : (((w.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 ≠ 0 := by rw [hy_mod j]; exact hw0
        simp only [hne, ↓reduceIte]
    exact hunit_fib.symm
  rw [hsum_act]; ring

/-! ### Part 3C: `[ML3B]` Exact Universal `f`-Divergence Hierarchy & `L^∞`-Bounded Log-Sobolev Equivalence -/

private lemma hellinger_le_kl_pointwise (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a * Real.log (a / b) - (a - b) := by
  have ht : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have hlog := Real.log_le_sub_one_of_pos ht
  have h2log : 2 * Real.log (Real.sqrt (b / a)) = -Real.log (a / b) := by
    rw [Real.log_sqrt (le_of_lt (div_pos hb ha)), show 2 * (Real.log (b / a) / 2) = Real.log (b / a) by ring,
      Real.log_div (ne_of_gt hb) (ne_of_gt ha), Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
    ring
  have hmul : a * Real.sqrt (b / a) = Real.sqrt a * Real.sqrt b := by
    rw [Real.sqrt_div (le_of_lt hb), mul_div_assoc',
      show a * Real.sqrt b / Real.sqrt a = (Real.sqrt a * Real.sqrt a) * Real.sqrt b / Real.sqrt a by
        rw [Real.mul_self_sqrt (le_of_lt ha)]]
    have hne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    field_simp [hne]
  have hsq : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
    rw [sub_sq, Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (le_of_lt hb)]; ring
  rw [hsq]
  have hstep : -Real.log (a / b) ≤ 2 * Real.sqrt (b / a) - 2 := by linarith
  have hstep2 := mul_le_mul_of_nonneg_left hstep (le_of_lt ha)
  linarith

private lemma kl_le_fisher_pointwise (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (a / b) - (a - b) ≤ (a - b) ^ 2 / b := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ha)
  have hrhs : a * (a / b - 1) - (a - b) = (a - b) ^ 2 / b := by
    field_simp [ne_of_gt hb]
  linarith

private lemma sum_deltaYP3_unitSet3_eq_zero (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ∑ y ∈ unitSet3 (k + 1), deltaYP3 v_min p k y = 0 := by
  have hfull : ∑ y ∈ unitSet3 (k + 1), deltaYP3 v_min p k y =
      ∑ y : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k y := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have hy0 : y.val % 3 = 0 := by
      by_contra hne; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
    unfold deltaYP3
    rw [hP3_zero_on_s0 v_min p k y hy0]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hP3_zero_on_s0 v_min p m (projMod3 (m + 1) y) (by rw [projMod3_mod3 (m + 1) (by omega) y, hy0]),
      sub_self]
  rw [hfull, sum_zmod_eq_sum_fiber]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  unfold deltaYP3
  have hpt : ∀ j ∈ Finset.range 3,
      hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) -
        hP3 v_min p k (projMod3 k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) =
      hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) - hP3 v_min p k x :=
    fun j _ => by rw [projMod3_fiber_lift]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_ofNat]
  have havg := avgFiber3_hP3 v_min p hp0 hp1 k x; unfold avgFiber3 at havg; linarith

/-- **Theorem 3.1 (`5x + 1` Hull–Dobell Cycle `O(25^{-L})` Analogue `[MN3B]`,
`2`-Line Superharmonic `L^∞` Barrier `#52(q = ∞)` `[MN3A]`, & Exact Universal `f`-Divergence
Hierarchy + `L^∞`-Bounded Log-Sobolev Equivalence `[ML3B]`)**:
1. **`5x + 1` Hull–Dobell `(16 w + 3)` Full-Cycle & `O(25^{-L})` Analogue (`[MN3B]`)**:
   - Exact bijection `n ↦ t16Iter5 N n 0` (`Fin (5^N) ≃ ZMod (5^N)`) for ALL `N`;
   - Exact `5`-fiber-zero pair `(gStar5 (k + 1), sStar5 (k + 1))` with `gStar5^2 + sStar5^2 = 1`
     and exact `O(25^{-L})` shift variance `≤ 4 π^2 r^2 / 25^L`;
2. **Superharmonic `L^∞` Barrier `#52(q = ∞)` (`[MN3A]`)**:
   - Pointwise majorization `tMod3 p k v u ≤ phiInf3 p k v u` (`p > 0`);
   - Exact unit-mass conservation `∑_{U_3(k)} tMod3 p k v = ∑_{U_3(k)} v` (`k ≥ 2`);
   - Impossibility of ANY sub-unit `L^∞` eigen-majorant (`∀ λ < 1`, `∀ v` with `0 < ∑_{U_3(k)} v`,
     `¬ ∀ u ∈ unitSet3 k, phiInf3 p k v u ≤ λ * v u`), PLUS strict `>` even at `λ = 1` if `v` is
     nonconstant on ANY active unit `3`-fiber!
   - Exact `γ = 0` (`p = 1/4, p_0 = 3/4`) witnesses: `119/100 < 3*(1/4)*(3/4 + (3/4)^2)/(1 - (3/4)^6)`
     AND `142/100 < 3*(1/4)*(1 + (3/4)^2)/(1 - (3/4)^6)`;
3. **Exact Universal `f`-Divergence Hierarchy (`[ML3B / MM3B]`)**:
   For EVERY `v_min : ℕ, p ∈ (0, 1), k ≥ 1`:
   `0 ≤ hellingerDiv3 v_min p k ≤ fwdKLDiv3 v_min p k ≤ fisherDiv3 v_min p k`;
4. **Exact `L^∞`-Bounded Log-Sobolev Equivalence (`[ML3B]`)**:
   Whenever `0 < m_lo ≤ h_k ≤ M_hi` on `U_3(k)` and `h_{k+1} ≤ M_hi` on `U_3(k + 1)`:
   `shellL2P3 v_min p k / (4 * M_hi) ≤ hellingerDiv3 v_min p k ≤ fwdKLDiv3 v_min p k ≤ fisherDiv3 v_min p k ≤ shellL2P3 v_min p k / m_lo`! -/
theorem five_x_plus_one_hull_dobell_cycle_superharmonic_linf_barrier_52_and_f_divergence_hierarchy :
    (∀ (N : ℕ), Function.Bijective (fun n : Fin (5 ^ N) => t16Iter5 N n.val 0)) ∧
    (∀ (k : ℕ),
      (∀ x : ZMod (5 ^ k), avgFiber5 k (gStar5 (k + 1)) x = 0 ∧ avgFiber5 k (sStar5 (k + 1)) x = 0) ∧
      (∀ y : ZMod (5 ^ (k + 1)), gStar5 (k + 1) y ^ 2 + sStar5 (k + 1) y ^ 2 = 1) ∧
      (∀ (r : ℕ) (x : ZMod (5 ^ (k + 1))),
        (gStar5 (k + 1) (t16Iter5 (k + 1) r x) - gStar5 (k + 1) x) ^ 2 ≤
          4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (25 : ℝ) ^ (k + 1) ∧
        (sStar5 (k + 1) (t16Iter5 (k + 1) r x) - sStar5 (k + 1) x) ^ 2 ≤
          4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (25 : ℝ) ^ (k + 1))) ∧
    (∀ (p : ℝ), 0 < p → ∀ (k : ℕ), 2 ≤ k → ∀ (v : ZMod (3 ^ k) → ℝ),
      (∀ u : ZMod (3 ^ k), tMod3 p k v u ≤ phiInf3 p k v u) ∧
      ∑ u ∈ unitSet3 k, tMod3 p k v u = ∑ u ∈ unitSet3 k, v u ∧
      (0 < ∑ u ∈ unitSet3 k, v u → ∀ (lam : ℝ), lam < 1 →
        ¬ ∀ u ∈ unitSet3 k, phiInf3 p k v u ≤ lam * v u) ∧
      ((∃ u0 ∈ unitSet3 k, (u0.val % 9 = 2 ∨ u0.val % 9 = 8) ∧
          tMod3 p k v u0 < phiInf3 p k v u0) →
        ¬ ∀ u ∈ unitSet3 k, phiInf3 p k v u ≤ v u)) ∧
    ((119 / 100 : ℝ) < 3 * (1 / 4 : ℝ) * ((3 / 4 : ℝ) + (3 / 4 : ℝ) ^ 2) / (1 - (3 / 4 : ℝ) ^ 6) ∧
     (142 / 100 : ℝ) < 3 * (1 / 4 : ℝ) * (1 + (3 / 4 : ℝ) ^ 2) / (1 - (3 / 4 : ℝ) ^ 6)) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      0 ≤ hellingerDiv3 v_min p k ∧
      hellingerDiv3 v_min p k ≤ fwdKLDiv3 v_min p k ∧
      fwdKLDiv3 v_min p k ≤ fisherDiv3 v_min p k) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      ∀ (m_lo M_hi : ℝ), 0 < m_lo → 0 < M_hi →
      (∀ x ∈ unitSet3 k, m_lo ≤ hP3 v_min p k x ∧ hP3 v_min p k x ≤ M_hi) →
      (∀ y ∈ unitSet3 (k + 1), hP3 v_min p (k + 1) y ≤ M_hi) →
      shellL2P3 v_min p k / (4 * M_hi) ≤ hellingerDiv3 v_min p k ∧
      fisherDiv3 v_min p k ≤ shellL2P3 v_min p k / m_lo) := by
  refine ⟨t16Iter5_zero_bijective, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨avgFiber5_gStar5_and_sStar5 k, fun y => ?_, gStar5_sStar5_shift_sq_le (k + 1)⟩
    unfold gStar5 sStar5; rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  · intro p hp0 k hk v
    have hle := tMod3_le_phiInf3 p hp0 k v
    have hsum := sum_tMod3_unitSet3 p k hk v
    refine ⟨hle, hsum, ?_, ?_⟩
    · intro hpos lam hlam hall
      have h1 : ∑ u ∈ unitSet3 k, tMod3 p k v u ≤ ∑ u ∈ unitSet3 k, phiInf3 p k v u :=
        Finset.sum_le_sum (fun u _ => hle u)
      have h2 : ∑ u ∈ unitSet3 k, phiInf3 p k v u ≤ ∑ u ∈ unitSet3 k, lam * v u :=
        Finset.sum_le_sum hall
      rw [hsum] at h1
      rw [← Finset.mul_sum] at h2
      nlinarith
    · rintro ⟨u0, hu0_mem, _, hlt⟩ hall
      have hlt_sum : ∑ u ∈ unitSet3 k, tMod3 p k v u < ∑ u ∈ unitSet3 k, phiInf3 p k v u :=
        Finset.sum_lt_sum (fun u _ => hle u) ⟨u0, hu0_mem, hlt⟩
      have hle_sum : ∑ u ∈ unitSet3 k, phiInf3 p k v u ≤ ∑ u ∈ unitSet3 k, v u :=
        Finset.sum_le_sum hall
      rw [hsum] at hlt_sum; linarith
  · constructor <;> norm_num
  · intro v_min p hp0 hp1 k hk
    have hsum0 := sum_deltaYP3_unitSet3_eq_zero v_min p hp0 hp1 k hk
    have hpos_pair : ∀ y ∈ unitSet3 (k + 1),
        0 < hP3 v_min p (k + 1) y ∧ 0 < hP3 v_min p k (projMod3 k y) := fun y hy => by
      have hyne : y.val % 3 ≠ 0 := (Finset.mem_filter.mp hy).2
      have hprojne : (projMod3 k y).val % 3 ≠ 0 := by rw [projMod3_mod3 k hk y]; exact hyne
      exact ⟨(hP3_pos_on_unit v_min p hp0 hp1 (k + 1)).2 (by omega) y hyne,
        (hP3_pos_on_unit v_min p hp0 hp1 k).2 hk (projMod3 k y) hprojne⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold hellingerDiv3
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    · unfold hellingerDiv3 fwdKLDiv3
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hle := Finset.sum_le_sum (s := unitSet3 (k + 1)) (fun y hy =>
        hellinger_le_kl_pointwise _ _ (hpos_pair y hy).1 (hpos_pair y hy).2)
      rw [Finset.sum_sub_distrib] at hle
      change _ ≤ (∑ y ∈ unitSet3 (k + 1), _) - ∑ y ∈ unitSet3 (k + 1), deltaYP3 v_min p k y at hle
      rwa [hsum0, sub_zero] at hle
    · unfold fwdKLDiv3 fisherDiv3
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hle := Finset.sum_le_sum (s := unitSet3 (k + 1)) (fun y hy =>
        kl_le_fisher_pointwise _ _ (hpos_pair y hy).1 (hpos_pair y hy).2)
      rw [Finset.sum_sub_distrib] at hle
      change (∑ y ∈ unitSet3 (k + 1), _) - ∑ y ∈ unitSet3 (k + 1), deltaYP3 v_min p k y ≤ _ at hle
      rwa [hsum0, sub_zero] at hle
  · intro v_min p hp0 hp1 k hk m_lo M_hi hmlo hMhi hbd_k hbd_k1
    have hshell_unit : shellL2P3 v_min p k =
        ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ y ∈ unitSet3 (k + 1), deltaYP3 v_min p k y ^ 2 := by
      unfold shellL2P3; congr 1
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      have hy0 : y.val % 3 = 0 := by
        by_contra hne; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
      unfold deltaYP3
      rw [hP3_zero_on_s0 v_min p k y hy0]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hP3_zero_on_s0 v_min p m (projMod3 (m + 1) y) (by rw [projMod3_mod3 (m + 1) (by omega) y, hy0]),
        sub_self]; ring
    constructor
    · rw [hshell_unit, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * M_hi)]
      unfold hellingerDiv3
      rw [show ((3 ^ (k + 1) : ℝ)⁻¹) * (∑ y ∈ unitSet3 (k + 1),
            (Real.sqrt (hP3 v_min p (k + 1) y) - Real.sqrt (hP3 v_min p k (projMod3 k y))) ^ 2) * (4 * M_hi) =
          ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ y ∈ unitSet3 (k + 1),
            (4 * M_hi) * (Real.sqrt (hP3 v_min p (k + 1) y) - Real.sqrt (hP3 v_min p k (projMod3 k y))) ^ 2 by
        rw [← Finset.mul_sum]; ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum (fun y hy => ?_)
      have hyne : y.val % 3 ≠ 0 := (Finset.mem_filter.mp hy).2
      have hpmem : projMod3 k y ∈ unitSet3 k := by
        unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [projMod3_mod3 k hk y]; exact hyne
      have ha_nn : 0 ≤ hP3 v_min p (k + 1) y := (hP3_pos_on_unit v_min p hp0 hp1 (k + 1)).1 y
      have hb_nn : 0 ≤ hP3 v_min p k (projMod3 k y) := (hP3_pos_on_unit v_min p hp0 hp1 k).1 _
      have ha_le : Real.sqrt (hP3 v_min p (k + 1) y) ≤ Real.sqrt M_hi :=
        Real.sqrt_le_sqrt (hbd_k1 y hy)
      have hb_le : Real.sqrt (hP3 v_min p k (projMod3 k y)) ≤ Real.sqrt M_hi :=
        Real.sqrt_le_sqrt (hbd_k (projMod3 k y) hpmem).2
      have hsum_sq : (Real.sqrt (hP3 v_min p (k + 1) y) + Real.sqrt (hP3 v_min p k (projMod3 k y))) ^ 2 ≤ 4 * M_hi := by
        have h1 : 0 ≤ Real.sqrt (hP3 v_min p (k + 1) y) + Real.sqrt (hP3 v_min p k (projMod3 k y)) :=
          add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have h2 : Real.sqrt (hP3 v_min p (k + 1) y) + Real.sqrt (hP3 v_min p k (projMod3 k y)) ≤ 2 * Real.sqrt M_hi := by
          linarith
        have h3 : (2 * Real.sqrt M_hi) ^ 2 = 4 * M_hi := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hMhi)]; ring
        nlinarith
      have hfac : deltaYP3 v_min p k y ^ 2 =
          (Real.sqrt (hP3 v_min p (k + 1) y) + Real.sqrt (hP3 v_min p k (projMod3 k y))) ^ 2 *
            (Real.sqrt (hP3 v_min p (k + 1) y) - Real.sqrt (hP3 v_min p k (projMod3 k y))) ^ 2 := by
        unfold deltaYP3
        have hdiff : hP3 v_min p (k + 1) y - hP3 v_min p k (projMod3 k y) =
            (Real.sqrt (hP3 v_min p (k + 1) y) + Real.sqrt (hP3 v_min p k (projMod3 k y))) *
            (Real.sqrt (hP3 v_min p (k + 1) y) - Real.sqrt (hP3 v_min p k (projMod3 k y))) := by
          have ha2 := Real.sq_sqrt ha_nn; have hb2 := Real.sq_sqrt hb_nn; nlinarith
        rw [hdiff, mul_pow]
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
    · rw [hshell_unit]; unfold fisherDiv3
      rw [mul_div_assoc, Finset.sum_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum (fun y hy => ?_)
      have hyne : y.val % 3 ≠ 0 := (Finset.mem_filter.mp hy).2
      have hpmem : projMod3 k y ∈ unitSet3 k := by
        unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [projMod3_mod3 k hk y]; exact hyne
      exact div_le_div_of_nonneg_left (sq_nonneg _) hmlo (hbd_k (projMod3 k y) hpmem).1



/-!
## Section 4: Unified Phase 25 Pillar 1 Milestone Wave 33 Master Capstone
-/

/-- **Master Theorem (Phase 25 Pillar 1 Milestone Wave 33 — Mellin Conductor-Shell Parseval &
Formal Barrier `#57` `[ML3A]`, Doob `h`-Transform Data Processing & Pure-Wavelet Self-Destructing
Fisher Paradox Formal Barrier `#58` `[MM3B / MN3B]`, `5x + 1` Hull–Dobell `O(25^{-L})` Analogue,
Superharmonic `L^∞` Barrier `#52(q = ∞)` `[MN3A]`, & Exact `f`-Divergence Hierarchy `[ML3B]`)**:
Unifies ALL three flagship theorems of Wave 33 in a single self-contained pure-`ℝ` module (`0` `ℂ`,
`0` measure theory, `0` `Collatz/` deps, `0` finite tables, `0` linter overrides). -/
theorem wall_one_wave33_mellin_barrier_57_fisher_paradox_barrier_58_and_linf_master :
    (∀ (L : ℕ), 1 ≤ L → ∀ (f : ZMod (3 ^ L) → ℝ),
      (∀ y : ZMod (3 ^ L), y.val % 3 = 0 → f y = 0) →
      ∑ m ∈ Finset.range (2 * 3 ^ (L - 1)), mMagSq L f m = (2 / 3 : ℝ) * meanSq3 L f) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      ∑ m ∈ (Finset.range (2 * 3 ^ k)).filter (fun m => m % 3 ≠ 0),
        mMagSq (k + 1) (hP3 v_min p (k + 1)) m = (2 / 3 : ℝ) * shellL2P3 v_min p k) ∧
    (∀ (L : ℕ), 2 ≤ L → ∀ (p : ℝ), 0 < p → p < 1 →
      meanSqUnit (L + 1) (mellinPrecond (1 - p) (L + 1) (stepOp3V 1 p L (chi1Mellin L))) /
        meanSqUnit L (mellinPrecond (1 - p) L (chi1Mellin L)) =
      3 * p ^ 2 / (p ^ 2 + 4 * (1 - p) * Real.sin (Real.pi / (2 * 3 ^ (L - 1) : ℝ)) ^ 2)) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ) (g v : ZMod (3 ^ N) → ℝ),
      hMean3 (N + 1) (hP3 v_min p (N + 1)) (fun y => doobK v_min p N g y ^ 2) ≤
        hMean3 N (hP3 v_min p N) (fun x => g x ^ 2) ∧
      meanSq3 (N + 1) (fisherOp v_min p N v) ≤ meanSq3 N v) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      ∃ φ : ZMod (3 ^ (k + 1)) → ℝ,
        (φ = gStar3 (k + 1) ∨ φ = sStar3 (k + 1)) ∧
        (∀ x : ZMod (3 ^ k), avgFiber3 k φ x = 0) ∧
        1 / 2 ≤ hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) ∧
        1 - hMean3 (k + 2) (hP3 v_min p (k + 2)) (fun y => doobK v_min p (k + 1) φ y ^ 2) /
            hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => φ y ^ 2) ≤
          2 * gapConst3 p / (9 : ℝ) ^ (k + 1) ∧
        (fisherDiv3 v_min p k < 1 / 2 →
          1 - hMean3 (k + 2) (hP3 v_min p (k + 2))
              (fun y => doobK v_min p (k + 1) (fun z => φ z - hCondMean3 v_min p k φ z) y ^ 2) /
              hMean3 (k + 1) (hP3 v_min p (k + 1)) (fun y => (φ y - hCondMean3 v_min p k φ y) ^ 2) ≤
            (2 * gapConst3 p / (9 : ℝ) ^ (k + 1) + 2 * fisherDiv3 v_min p k) /
              (1 / 2 - fisherDiv3 v_min p k))) ∧
    (∀ (k : ℕ),
      Function.Bijective (fun n : Fin (5 ^ (k + 1)) => t16Iter5 (k + 1) n.val 0) ∧
      (∀ x : ZMod (5 ^ k), avgFiber5 k (gStar5 (k + 1)) x = 0 ∧ avgFiber5 k (sStar5 (k + 1)) x = 0) ∧
      (∀ (r : ℕ) (x : ZMod (5 ^ (k + 1))),
        (gStar5 (k + 1) (t16Iter5 (k + 1) r x) - gStar5 (k + 1) x) ^ 2 ≤
          4 * Real.pi ^ 2 * (r : ℝ) ^ 2 / (25 : ℝ) ^ (k + 1))) ∧
    (∀ (p : ℝ), 0 < p → ∀ (k : ℕ), 2 ≤ k → ∀ (v : ZMod (3 ^ k) → ℝ),
      0 < ∑ u ∈ unitSet3 k, v u → ∀ (lam : ℝ), lam < 1 →
        ¬ ∀ u ∈ unitSet3 k, phiInf3 p k v u ≤ lam * v u) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      0 ≤ hellingerDiv3 v_min p k ∧
      hellingerDiv3 v_min p k ≤ fwdKLDiv3 v_min p k ∧
      fwdKLDiv3 v_min p k ≤ fisherDiv3 v_min p k) := by
  have h1 := exact_mellin_conductor_shell_parseval_and_formal_barrier_57
  have h2 := formal_barrier_58_doob_h_data_processing_cycle_witness_and_self_destructing_fisher_paradox
  have h3 := five_x_plus_one_hull_dobell_cycle_superharmonic_linf_barrier_52_and_f_divergence_hierarchy
  refine ⟨h1.2.1, h1.2.2.1, h1.2.2.2.2.2.1, h2.2.1, ?_, ?_, ?_, h3.2.2.2.2.1⟩
  · intro v_min p hp0 hp1 k hk
    rcases h2.2.2.2 v_min p hp0 hp1 k hk with ⟨φ, hφ_or, hge, hgap, _, _, hpar⟩
    refine ⟨φ, hφ_or, fun x => ?_, hge, hgap, fun hlt => (hpar hlt).2⟩
    rcases hφ_or with rfl | rfl
    · exact (h2.2.2.1 k hk).1 x |>.1
    · exact (h2.2.2.1 k hk).1 x |>.2
  · intro k
    exact ⟨h3.1 (k + 1), (h3.2.1 k).1, fun r x => ((h3.2.1 k).2.2 r x).1⟩
  · intro p hp0 k hk v hpos lam hlam
    exact (h3.2.2.1 p hp0 k hk v).2.2.1 hpos lam hlam

end WallOneMellinBarrier57DoobHFisherParadoxBarrier58AndSuperharmonicLInfObstruction

end
