module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
# Phase 25 Pillar 1 Milestone Wave 32: Exact `1`-Line Bloch Duality & Dual-Walk First-Split
# Renewal Identity (`[MH3A]` + `[MJ3B]`), Formal Barrier `#53` (`[MH3B]` `r = 0` Fiber Eigenvectors
# & All-`r` `2^k`-Resonance Eigenmode `λ_low ≡ 1`), Formal Barrier `#54` (`[MI3A]` Exhaustive
# All-Weight Fourier No-Go Dichotomy on `V_L`), & Exact Fourier Shell Identity / Universal
# Nyquist-Drift Phase Law / Discrete Haar `2√2` Benchmark & `3`-Way Blowup Anatomy (`[MH3C]` + `[MI3B]`)

100% pure deep Wall-1 spectral, Fourier, and `3`-adic operator theory (ZERO `ℂ`, ZERO measure-theoretic
imports, ZERO `Collatz/` deps, ZERO finite tables, targeted non-deprecated pure Mathlib):

1. **Section 1 (`[MH3A]` Exact `1`-Line Bloch Duality & Self-Closing Evolution Law + `[MJ3B / MJ1]`
   Exact `3`-Line Dual-Walk First-Split Renewal Identity)**:
   - Exact `S_1` / `S_2` / full `L^2` stratum norms of `Δ = liftEP3 1 p M G`, exact `1`-line identities
     `cov4Three M Δ = 3 * (1 - p) * s21Corr (M + 1) Δ = 9 * p ^ 2 * (1 - p) * s21Corr M G`,
     exact Bloch duality `blochCorr M Δ = s21Corr M G / meanSq M G` (`9 p^2 q` cancels identically!),
     exact `1 / (1 + q^2)` contraction `s21Corr (M + 1) Δ / meanSq (M + 1) Δ = (1 / (1 + q^2)) * blochCorr M Δ`,
     and exact `1`-step self-closing Bloch evolution law (specialized to the actual Syracuse wavelet tower
     `deltaYP3 1 p (L - 1)` / `deltaUP3 1 p (L - 2)` for ALL `L ≥ 3, p ∈ (0, 1)`);
   - **`[MJ3B / MJ1]` Exact `3`-Line Dual-Walk First-Split Renewal Identity (`∀ v_min, ∀ p ∈ (0, 1), ∀ N`)**:
     `meanSq (N + 1) (liftEP3 v_min p N F) = (3 * p / (2 - p)) * (meanSq N h + 2 * (3 ^ N : ℝ)⁻¹ * ∑ x, h x * (F x - h x))`,
     collapsing at `p = 1 / 2` (`α_1 = 1`) to the exact Wall-1 equivalence
     `shellL2P3 v_min (1 / 2) N = 2 * ((3 ^ N : ℝ)⁻¹) * ∑ x, hP3 v_min (1/2) N x * (F_N x - hP3 v_min (1/2) N x)
       = (1 / 2) * ((3 ^ N : ℝ)⁻¹) * ∑ x, hP3 v_min (1/2) N x * F_N (t4Map3 N x)`!

2. **Section 2 (`[MH3B]` FORMAL BARRIER `#53` — Exact `r = 0` Fiber Eigenvectors `c = ±1` &
   All-`r`, All-`p` `2^k`-Fourier Resonance Eigenmode `λ_low(p) ≡ 1`)**:
   - **`r = 0` Exact Fiber Eigenvectors (`∀ k ≥ 1, ∀ p ∈ (0, 1)`)**: on the `S_{2y+1}`-invariant fiber
     `{3^k - 1, 2 · 3^k - 1, 3^{k+1} - 1}`, `G_+ = (+1, +1, -2)` & `G_- = (+1, -1, 0)` with
     `d_± = (I - q^2 T_4) G_± ∈ V_{k+1}` (`S_0`-vanishing AND `avgFiber3 k d_± = 0`!) achieve
     `blochCorr (k + 1) (stepOp3 p (k + 1) d_+) = 1` AND `blochCorr (k + 1) (stepOp3 p (k + 1) d_-) = -1`
     identically, beating `blochCCrit p < 1` for EVERY `p ∈ (0, 1)`;
   - **Exact Zero-`ℂ` `liftEP3` Fourier Transfer Law & All-`r` `2^k`-Resonance Eigenmode `λ_low(p) ≡ 1`**:
     exact `(fCos, fSin)` transfer identity for `liftEP3 v_min p N U` at ANY frequency `η`,
     exact conservation `λ_low(p) = p * (1 + (1 - p)) / (1 - (1 - p) ^ 2) = 1` (`∀ p ∈ (0, 1)`),
     and exact all-`r` `ℓ^2` lower bound on the `0`-alias geometric walk `walkOpIter p r` showing
     `∀ r ≥ 1, ∀ p ∈ (0, 1), ∀ ε > 0, ∃ M ≥ 1, 1 - ε < ‖walkOpIter p r (boxVec M)‖_2 / ‖boxVec M‖_2 ≤ 1`.

3. **Section 3 (`[MI3A]` FORMAL BARRIER `#54` — Exhaustive All-Weight Fourier No-Go Dichotomy on `V_L`)**:
   - Exact pure-`ℝ` discrete Parseval's identity `∑_{ξ < 3^N} fMagSq N f ξ = meanSq N f`;
   - Explicit Nyquist-folding spike `nyqSpike N ∈ V_N` (`S_0`-vanishing AND `avgFiber3 (N - 1) = 0`),
     exact `6`-frequency support at distance `|ξ|_N ≥ 3^N / 9`, and exact quantitative lower bound
     `∀ p ∈ (0, 1), ∃ N_0 ≥ 3, ∀ N ≥ N_0, p / 4 ≤ √(fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) 1)`;
   - **Case 1 (Unbounded Weights, `∀ p ∈ (0, 1), ∀ α > 0`)**: exponential blow-up `≥ c · 3^{+α N / 2}` in
     `L^2(θ^{-α})` AND `L^2((1 + |ξ|)^{-α})`, and `≥ c' · 3^{+α N}` in `ℓ^1(θ^{-α})`;
   - **Case 2 (Capped & Arbitrary Bounded Weights, `∀ C ≥ 1`)**: `≥ c · √C` blow-up on `min(θ^{-α}, C)` AND
     universal `C`-equivalence obstruction for ANY bounded multiplicative weight `0 < c_min ≤ w ≤ c_max`!

4. **Section 4 (`[MH1]` + `[MH3C]` + `[MI3B]` + `[MJ3B]` Exact Fourier Shell Identity, Universal
   `1`-Line Nyquist-Drift Phase Law, Exact Discrete Haar `2√2` Benchmark, & `3`-Way Blowup Anatomy)**:
   - Exact Fourier shell identity `fCos (L + 1) (hP3 (L + 1)) ξ = fCos (L + 1) (deltaYP3 L) ξ`
     (and `fSin`, `fMagSq`) for ALL `v_min, p, L ≥ 1` and ALL `ξ` with `ξ % 3 ≠ 0` (incl. `ξ = 2 ^ k`);
   - Universal `1`-line Nyquist-drift phase law (`driftMean v_min p = 1/p + v_min - 1` vs `log_2 q`) and
     exact `0`-alias `θ^{-α}` Lyapunov multiplier `M_q(v_min, p, α)`:
     `TRUE` & `V ≥ 2` super-Nyquist + pointwise `L^2`-subcritical + `M_3(1, 1/2, 1/2) < 1`;
     `SHIFT` pointwise `L^2`-subcritical (`3/4 < 1`) YET sub-Nyquist (`1 < log_2 3`) with `1 < M_3(0, 1/2, α)` (`∀ α > 0`);
     `5x + 1` exact Nyquist crossing `γ_* = 1 - log(log_2 5 - 1)/log 5` AND exact `L^2`-criticality crossing
     `γ_crit(5) = 1 - log 2 / log 5` (`α_γ(5) = 5p/(2 - p)`) separating `γ = 1/2` (subcritical super-Nyquist)
     vs `γ = 1` (pointwise `L^2`-supercritical `5/3 > 1` & `5/4 > 1`);
   - Exact discrete Haar `θ^{-1/2}` benchmark `2 * √2 * (1 - 2 / √(3 ^ N)) ≤ haarMeanHalf N < 2 * √2` (`∀ N ≥ 1`).

5. **Section 5 (Unified Milestone Wave 32 Master Capstone)**.
-/

@[expose] public section

namespace WallOneExactBlochDualityBarriers53And54NyquistDriftPhaseLawAndThreeWayBlowup

open scoped BigOperators

/-!
## Section 0: Self-Contained `3`-Adic Transfer Core & Pure-`ℝ` Discrete Fourier / Parseval Engine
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

/-- The affine doubling-shift bijection `S_{2y+1} : y ↦ 2 y + 1` on `ZMod (3 ^ N)`. -/
def s21Map3 (N : ℕ) (y : ZMod (3 ^ N)) : ZMod (3 ^ N) := 2 * y + 1

/-- Exact `mod 3` stratum `{x ∈ ZMod (3 ^ N) | x.val % 3 = r}`. -/
def stratumSet3 (N r : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 = r)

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

/-- Exact `1`-step signed `TRUE` (`v_min = 1`) transfer operator `T_N = liftEP3 1 p N ∘ resolventP3 (1-p) N`. -/
noncomputable def stepOp3 (p : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ (N + 1)) → ℝ :=
  liftEP3 1 p N (resolventP3 (1 - p) N f)

/-- Exact `p`-deformed `3`-adic Syracuse density tower `hP3 v_min p N` on `ZMod (3 ^ N)`. -/
noncomputable def hP3 (v_min : ℕ) (p : ℝ) : (N : ℕ) → ZMod (3 ^ N) → ℝ
  | 0, _ => 1
  | N + 1, y => liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N)) y

/-- Exact `3`-fiber arithmetic average `avgFiber3 N f x`. -/
noncomputable def avgFiber3 (N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3, f (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))

/-- Exact level-`k` wavelet increment `deltaYP3 v_min p k = hP3 (k + 1) - hP3 k ∘ projMod3 k`. -/
noncomputable def deltaYP3 (v_min : ℕ) (p : ℝ) (k : ℕ) (y : ZMod (3 ^ (k + 1))) : ℝ :=
  hP3 v_min p (k + 1) y - hP3 v_min p k (projMod3 k y)

/-- Exact level-`k` wavelet `T_4`-resolvent `deltaUP3 v_min p k`. -/
noncomputable def deltaUP3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ZMod (3 ^ (k + 1)) → ℝ :=
  resolventP3 (1 - p) (k + 1) (deltaYP3 v_min p k)

/-- Exact level-`k` `p`-deformed shell `L^2` energy `shellL2P3 v_min p k`. -/
noncomputable def shellL2P3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k x ^ 2

/-- Uniform `L^2` mean square `E_{ZMod (3 ^ N)}[f^2]`. -/
noncomputable def meanSq3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x ^ 2

/-- Uniform `S_{2y+1}` autocorrelation `A(f) = E_{ZMod (3 ^ N)}[f(x) * f(2 x + 1)]`. -/
noncomputable def s21Corr3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x * f (s21Map3 N x)

/-- Exact `S_1`-averaged `T_4`-covariance `Cov_4(Δ) = (3^M)⁻¹ ∑_{u ∈ S_1} Δ(u) Δ(4 u + 1)`. -/
noncomputable def cov4Stratum1 (M : ℕ) (Δ : ZMod (3 ^ (M + 1)) → ℝ) : ℝ :=
  ((3 ^ M : ℝ)⁻¹) * ∑ u ∈ stratumSet3 (M + 1) 1, Δ u * Δ (t4Map3 (M + 1) u)

/-- Exact `S_r`-averaged mean square `(3^M)⁻¹ ∑_{u ∈ S_r} Δ(u)^2` for `r ∈ {0, 1, 2}`. -/
noncomputable def stratumMeanSq (M r : ℕ) (Δ : ZMod (3 ^ (M + 1)) → ℝ) : ℝ :=
  ((3 ^ M : ℝ)⁻¹) * ∑ u ∈ stratumSet3 (M + 1) r, Δ u ^ 2

/-- Exact Bloch correlation `c(Δ) = Cov_4(Δ) / √(E_{S_1}[Δ^2] * E_{S_2}[Δ^2])`. -/
noncomputable def blochCorr3 (M : ℕ) (Δ : ZMod (3 ^ (M + 1)) → ℝ) : ℝ :=
  cov4Stratum1 M Δ / Real.sqrt (stratumMeanSq M 1 Δ * stratumMeanSq M 2 Δ)

/-- Pure-`ℝ` discrete cosine Fourier coefficient `(3^N)⁻¹ ∑_x f(x) cos(2 π ξ x / 3^N)`. -/
noncomputable def fCos (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (ξ : ℕ) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x * Real.cos (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))

/-- Pure-`ℝ` discrete sine Fourier coefficient `(3^N)⁻¹ ∑_x f(x) sin(2 π ξ x / 3^N)`. -/
noncomputable def fSin (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (ξ : ℕ) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x * Real.sin (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))

/-- Pure-`ℝ` Fourier squared magnitude `|f̂(ξ)|^2 = fCos^2 + fSin^2`. -/
noncomputable def fMagSq (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (ξ : ℕ) : ℝ :=
  fCos N f ξ ^ 2 + fSin N f ξ ^ 2

/-- Symmetric circular distance `|ξ|_N = min(ξ % 3^N, 3^N - ξ % 3^N)` on `ZMod (3 ^ N)`. -/
def circDist3 (N ξ : ℕ) : ℕ := min (ξ % 3 ^ N) (3 ^ N - ξ % 3 ^ N)

/-! ### Self-Contained Core Arithmetic, `T_4` Periodicity, Martingale, & Real Fourier/Parseval Lemmas -/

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

private lemma val_mod3_two_pow_mul (N e : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    ((2 : ZMod (3 ^ N)) ^ e * x).val % 3 = (2 ^ e * x.val) % 3 := by
  have heq : (2 : ZMod (3 ^ N)) ^ e * x = ((2 ^ e * x.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma projMod3_mod3_eq (N : ℕ) (hN : 1 ≤ N) (y : ZMod (3 ^ (N + 1))) :
    (projMod3 N y).val % 3 = y.val % 3 := by
  have heq : projMod3 N y = (y.val : ZMod (3 ^ N)) := by
    unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma t4Map3_mod3 (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    (t4Map3 N x).val % 3 = (x.val + 1) % 3 := by
  have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega

private lemma s21Map3_mod3 (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    (s21Map3 N x).val % 3 = (2 * x.val + 1) % 3 := by
  have heq : s21Map3 N x = ((2 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold s21Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma t4Map3_bijective (N : ℕ) : Function.Bijective (t4Map3 N) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro a b hab
  unfold t4Map3 at hab
  have h4 : (4 : ZMod (3 ^ N)) * a = 4 * b := add_right_cancel hab
  have hu : IsUnit (4 : ZMod (3 ^ N)) := by
    rw [show (4 : ZMod (3 ^ N)) = 2 * 2 by norm_num]
    exact (isUnit_two_zmod3 N).mul (isUnit_two_zmod3 N)
  exact hu.mul_left_cancel h4

private lemma t4Iter3_bijective (N n : ℕ) : Function.Bijective (t4Iter3 N n) := by
  unfold t4Iter3; exact (t4Map3_bijective N).iterate n

private lemma s21Map3_bijective (N : ℕ) : Function.Bijective (s21Map3 N) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro a b hab; unfold s21Map3 at hab
  exact (isUnit_two_zmod3 N).mul_left_cancel (add_right_cancel hab)

private lemma four_pow_three_pow_lte (k : ℕ) :
    ∃ m : ℕ, 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) + 3 ^ (k + 2) * m := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    set d := 3 ^ (k + 1)
    set t := 1 + 3 * m
    have ha : 4 ^ (3 ^ k) = 1 + d * t := by
      rw [hm]; dsimp only [d, t]; rw [pow_succ 3 (k + 1)]; ring
    refine ⟨m + 3 ^ k * t ^ 2 + 3 ^ (2 * k) * t ^ 3, ?_⟩
    dsimp only [d]; rw [pow_succ 3 k, pow_mul, ha]
    have h1 : 3 * d = 3 ^ (k + 2) := by dsimp only [d]; rw [pow_succ' 3 (k + 1)]
    have h2 : 3 * d ^ 2 = 3 ^ (k + 3) * 3 ^ k := by
      dsimp only [d]
      calc 3 * (3 ^ (k + 1)) ^ 2 = 3 ^ (2 * k + 3) := by rw [← pow_mul, ← pow_succ']; ring_nf
        _ = 3 ^ ((k + 3) + k) := by congr 1; omega
        _ = 3 ^ (k + 3) * 3 ^ k := pow_add 3 (k + 3) k
    have h3 : d ^ 3 = 3 ^ (k + 3) * 3 ^ (2 * k) := by
      dsimp only [d]
      calc (3 ^ (k + 1)) ^ 3 = 3 ^ (3 * k + 3) := by rw [← pow_mul]; ring_nf
        _ = 3 ^ ((k + 3) + 2 * k) := by congr 1; omega
        _ = 3 ^ (k + 3) * 3 ^ (2 * k) := pow_add 3 (k + 3) (2 * k)
    have hexp : (1 + d * t) ^ 3 = 1 + (3 * d) * t + (3 * d ^ 2) * t ^ 2 + d ^ 3 * t ^ 3 := by ring
    rw [hexp, h1, h2, h3]
    have h3s : 3 ^ (k + 2) * 3 = 3 ^ (k + 3) := by rw [pow_succ 3 (k + 2)]
    dsimp only [t]
    calc 1 + 3 ^ (k + 2) * (1 + 3 * m) + 3 ^ (k + 3) * 3 ^ k * (1 + 3 * m) ^ 2 +
            3 ^ (k + 3) * 3 ^ (2 * k) * (1 + 3 * m) ^ 3
        = 1 + 3 ^ (k + 2) + (3 ^ (k + 2) * 3) * m + 3 ^ (k + 3) * 3 ^ k * (1 + 3 * m) ^ 2 +
            3 ^ (k + 3) * 3 ^ (2 * k) * (1 + 3 * m) ^ 3 := by ring
      _ = 1 + 3 ^ (k + 2) + 3 ^ (k + 3) * (m + 3 ^ k * (1 + 3 * m) ^ 2 +
            3 ^ (2 * k) * (1 + 3 * m) ^ 3) := by rw [h3s]; ring

private lemma t4Iter3_closed_form (N n : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N n x = (4 : ZMod (3 ^ N)) ^ n * x + (((4 ^ n - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
  induction n with
  | zero => simp [t4Iter3]
  | succ n ih =>
    unfold t4Iter3 at ih ⊢
    rw [Function.iterate_succ_apply', ih]; unfold t4Map3
    have h4mod := four_pow_mod3 n
    have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    have hdiv : 4 * ((4 ^ n - 1) / 3) + 1 = (4 ^ (n + 1) - 1) / 3 := by
      have h3 : 3 * ((4 ^ n - 1) / 3) = 4 ^ n - 1 := by omega
      have h3' : 3 * (4 * ((4 ^ n - 1) / 3) + 1) = 4 ^ (n + 1) - 1 := by rw [pow_succ' 4 n]; omega
      omega
    calc 4 * ((4 : ZMod (3 ^ N)) ^ n * x + (((4 ^ n - 1) / 3 : ℕ) : ZMod (3 ^ N))) + 1
        = (4 : ZMod (3 ^ N)) ^ (n + 1) * x + ((4 * ((4 ^ n - 1) / 3) + 1 : ℕ) : ZMod (3 ^ N)) := by
            rw [pow_succ' (4 : ZMod (3 ^ N)) n]; push_cast; ring
      _ = (4 : ZMod (3 ^ N)) ^ (n + 1) * x + (((4 ^ (n + 1) - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by rw [hdiv]

private lemma t4Iter3_three_pow_eq_fiber_shift (k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    t4Iter3 (k + 1) (3 ^ k) x = x + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
  rw [t4Iter3_closed_form]
  rcases four_pow_three_pow_lte k with ⟨m, hm⟩
  have h4z : (4 : ZMod (3 ^ (k + 1))) ^ (3 ^ k) = 1 := by
    have hz : ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) = 0 := ZMod.natCast_self (3 ^ (k + 1))
    have hnat : ((4 ^ (3 ^ k) : ℕ) : ZMod (3 ^ (k + 1))) = 1 := by
      rw [hm, pow_succ 3 (k + 1), Nat.cast_add, Nat.cast_add, Nat.cast_one,
        Nat.cast_mul, Nat.cast_mul, hz]; ring
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat
  have hdiv : (4 ^ (3 ^ k) - 1) / 3 = 3 ^ k + 3 ^ (k + 1) * m := by
    have h3mul : 3 * (3 ^ k + 3 ^ (k + 1) * m) = 4 ^ (3 ^ k) - 1 := by
      rw [hm, pow_succ' 3 k, pow_succ' 3 (k + 1)]; ring_nf; omega
    exact Nat.div_eq_of_eq_mul_right (by decide) h3mul.symm
  rw [h4z, one_mul, hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; ring

private lemma t4Iter3_add (N a b : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N (a + b) x = t4Iter3 N a (t4Iter3 N b x) := by
  unfold t4Iter3; rw [Function.iterate_add_apply]

private lemma t4Iter3_mul_three_pow (k q : ℕ) (x : ZMod (3 ^ (k + 1))) :
    t4Iter3 (k + 1) (q * 3 ^ k) x = x + ((q * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
  induction q with
  | zero => simp [t4Iter3]
  | succ q ih =>
    rw [Nat.succ_mul, add_comm (q * 3 ^ k) (3 ^ k), t4Iter3_add, ih, t4Iter3_three_pow_eq_fiber_shift]
    push_cast; ring

private lemma t4Iter3_period (N : ℕ) (x : ZMod (3 ^ N)) : t4Iter3 N (3 ^ N) x = x := by
  cases N with
  | zero =>
    apply ZMod.val_injective 1
    have h1 : (t4Iter3 0 (3 ^ 0) x).val < 1 := (t4Iter3 0 (3 ^ 0) x).val_lt
    have h2 : x.val < 1 := x.val_lt
    omega
  | succ k =>
    have h := t4Iter3_mul_three_pow k 3 x
    have h3 : 3 * 3 ^ k = 3 ^ (k + 1) := (pow_succ' 3 k).symm
    rw [h3, ZMod.natCast_self, add_zero] at h; exact h

private lemma one_sub_q_sq_pow_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    0 < 1 - (q ^ 2) ^ (3 ^ N) := by
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hpow_lt : (q ^ 2) ^ (3 ^ N) < 1 := pow_lt_one₀ (sq_nonneg q) hq2_lt (by positivity)
  linarith

private lemma resolventP3_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventP3 q N f x - q ^ 2 * resolventP3 q N f (t4Map3 N x) = f x := by
  have hden_ne : 1 - (q ^ 2) ^ (3 ^ N) ≠ 0 := ne_of_gt (one_sub_q_sq_pow_pos q hq0 hq1 N)
  unfold resolventP3
  have hshift : q ^ 2 * ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f (t4Iter3 N r (t4Map3 N x)) =
      ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ (r + 1) * f (t4Iter3 N (r + 1) x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
    have hiter : t4Iter3 N r (t4Map3 N x) = t4Iter3 N (r + 1) x := by
      unfold t4Iter3; rw [Function.iterate_succ_apply]
    rw [hiter, pow_succ' (q ^ 2) r]; ring
  have htele : ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f (t4Iter3 N r x) -
      ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ (r + 1) * f (t4Iter3 N (r + 1) x) =
      (1 - (q ^ 2) ^ (3 ^ N)) * f x := by
    have h1 := Finset.sum_range_succ' (fun r => (q ^ 2) ^ r * f (t4Iter3 N r x)) (3 ^ N)
    have h2 := Finset.sum_range_succ (fun r => (q ^ 2) ^ r * f (t4Iter3 N r x)) (3 ^ N)
    have ht0 : t4Iter3 N 0 x = x := rfl
    rw [ht0, pow_zero, one_mul] at h1
    rw [t4Iter3_period N x] at h2
    linarith
  have hcalc : (1 - (q ^ 2) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f (t4Iter3 N r x) -
      q ^ 2 * ((1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
        ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f (t4Iter3 N r (t4Map3 N x))) =
      (1 - (q ^ 2) ^ (3 ^ N))⁻¹ * ((1 - (q ^ 2) ^ (3 ^ N)) * f x) := by
    rw [← htele, ← hshift]; ring
  rw [hcalc, inv_mul_cancel_left₀ hden_ne]

private lemma resolventP3_unique (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (f U : ZMod (3 ^ N) → ℝ)
    (hU : ∀ x : ZMod (3 ^ N), U x - q ^ 2 * U (t4Map3 N x) = f x) :
    ∀ x : ZMod (3 ^ N), U x = resolventP3 q N f x := by
  intro x
  have htele : ∀ n : ℕ, U x - (q ^ 2) ^ n * U (t4Iter3 N n x) =
      ∑ r ∈ Finset.range n, (q ^ 2) ^ r * f (t4Iter3 N r x) := by
    intro n; induction n with
    | zero => simp [t4Iter3]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hstep := hU (t4Iter3 N n x)
      have hnext : t4Map3 N (t4Iter3 N n x) = t4Iter3 N (n + 1) x := by
        unfold t4Iter3; rw [Function.iterate_succ_apply']
      rw [hnext] at hstep; rw [pow_succ (q ^ 2) n]; linear_combination (q ^ 2) ^ n * hstep
  have hP := htele (3 ^ N)
  rw [t4Iter3_period N x] at hP
  have hden_ne : 1 - (q ^ 2) ^ (3 ^ N) ≠ 0 := ne_of_gt (one_sub_q_sq_pow_pos q hq0 hq1 N)
  unfold resolventP3
  have hmul : (1 - (q ^ 2) ^ (3 ^ N)) * U x =
      ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f (t4Iter3 N r x) := by linarith
  rw [← hmul, inv_mul_cancel_left₀ hden_ne]

private lemma resolventP3_sub (q : ℝ) (N : ℕ) (f g : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventP3 q N (fun z => f z - g z) x = resolventP3 q N f x - resolventP3 q N g x := by
  unfold resolventP3
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl (fun r _ => by ring)

private lemma projMod3_t4Map3 (N : ℕ) (x : ZMod (3 ^ (N + 1))) :
    projMod3 N (t4Map3 (N + 1) x) = t4Map3 N (projMod3 N x) := by
  unfold t4Map3; simp only [map_add, map_mul, map_ofNat, map_one]

private lemma projMod3_resolventP3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ (N + 1))) :
    resolventP3 q (N + 1) (fun y => f (projMod3 N y)) x = resolventP3 q N f (projMod3 N x) := by
  symm
  exact resolventP3_unique q hq0 hq1 (N + 1) (fun y => f (projMod3 N y))
    (fun y => resolventP3 q N f (projMod3 N y))
    (fun y => by rw [projMod3_t4Map3]; exact resolventP3_eq q hq0 hq1 N f (projMod3 N y)) x

private lemma branchEmbThree_inj (v_min N : ℕ) :
    Function.Injective (branchEmbThree v_min N) := by
  intro a b hab; unfold branchEmbThree at hab
  have hu1 : IsUnit (inv2Three (N + 1)) :=
    ⟨⟨inv2Three (N + 1), 2, by rw [mul_comm]; exact two_mul_inv2Three (N + 1),
      two_mul_inv2Three (N + 1)⟩, rfl⟩
  have h1 := (hu1.pow v_min).mul_left_cancel hab
  have ha : 3 * a.val + 1 < 3 ^ (N + 1) := by have := a.val_lt; rw [pow_succ']; omega
  have hb : 3 * b.val + 1 < 3 ^ (N + 1) := by have := b.val_lt; rw [pow_succ']; omega
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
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

private lemma liftEP3_branchEmbThree_a0 (v_min : ℕ) (p : ℝ) (N : ℕ)
    (U : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftEP3 v_min p N U (branchEmbThree v_min N x) = (3 * p) * U x := by
  set y := branchEmbThree v_min N x
  have hpow : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    dsimp only [y]; unfold branchEmbThree
    rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
  have hlt : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hact : (2 ^ v_min * y.val) % 3 = 1 := by
    rw [← val_mod3_two_pow_mul (N + 1) v_min (by omega) y, hpow, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt]; omega
  have hy_ne0 : y.val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0, mul_zero] at hact; omega
  have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
    have heq : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [hpow, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide),
      ZMod.natCast_zmod_val]
  unfold liftEP3; simp only [hy_ne0, hact, ↓reduceIte, hpre]

private lemma liftEP3_branchEmbThree_a1 (v_min : ℕ) (p : ℝ) (N : ℕ)
    (U : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftEP3 v_min p N U (branchEmbThree (v_min + 1) N x) = (3 * p * (1 - p)) * U x := by
  set y := branchEmbThree (v_min + 1) N x
  have hpow : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    dsimp only [y]; unfold branchEmbThree
    rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
  have hlt : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hact1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
    rw [← val_mod3_two_pow_mul (N + 1) (v_min + 1) (by omega) y, hpow, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt]; omega
  have hy_ne0 : y.val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0, mul_zero] at hact1; omega
  have hnot0 : (2 ^ v_min * y.val) % 3 ≠ 1 := by
    intro h1
    rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
      Nat.mul_mod, h1] at hact1
    omega
  have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
    have heq : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [hpow, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide),
      ZMod.natCast_zmod_val]
  unfold liftEP3; simp only [hy_ne0, hnot0, ↓reduceIte, hpre]

private lemma sum_liftEP3_sq (v_min : ℕ) (p : ℝ) (N : ℕ) (U : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), liftEP3 v_min p N U y ^ 2 =
      9 * p ^ 2 * (1 + (1 - p) ^ 2) * ∑ x : ZMod (3 ^ N), U x ^ 2 := by
  set A0 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => (2 ^ v_min * y.val) % 3 = 1)
  set A1 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => (2 ^ (v_min + 1) * y.val) % 3 = 1)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro y h0 h1
    have ha0 : (2 ^ v_min * y.val) % 3 = 1 := (Finset.mem_filter.mp h0).2
    have ha1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := (Finset.mem_filter.mp h1).2
    rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
      Nat.mul_mod, ha0] at ha1; omega
  have hunion : ∑ y : ZMod (3 ^ (N + 1)), liftEP3 v_min p N U y ^ 2 =
      ∑ y ∈ A0 ∪ A1, liftEP3 v_min p N U y ^ 2 := by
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
    unfold liftEP3; simp only [hy0, ↓reduceIte]; ring
  rw [hunion, Finset.sum_union hdisj]
  have hA0 : ∑ y ∈ A0, liftEP3 v_min p N U y ^ 2 = (3 * p) ^ 2 * ∑ x : ZMod (3 ^ N), U x ^ 2 := by
    dsimp only [A0]
    rw [← branchEmbThree_image_eq_act v_min N,
      Finset.sum_image (fun a _ b _ h => branchEmbThree_inj v_min N h), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [liftEP3_branchEmbThree_a0]; ring
  have hA1 : ∑ y ∈ A1, liftEP3 v_min p N U y ^ 2 =
      (3 * p * (1 - p)) ^ 2 * ∑ x : ZMod (3 ^ N), U x ^ 2 := by
    dsimp only [A1]
    rw [← branchEmbThree_image_eq_act (v_min + 1) N,
      Finset.sum_image (fun a _ b _ h => branchEmbThree_inj (v_min + 1) N h), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [liftEP3_branchEmbThree_a1]; ring
  rw [hA0, hA1]; ring

private lemma projMod3_liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (U : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 2))) :
    liftEP3 v_min p (N + 1) (fun x => U (projMod3 N x)) y =
      liftEP3 v_min p N U (projMod3 (N + 1) y) := by
  have hm3 : (projMod3 (N + 1) y).val % 3 = y.val % 3 := projMod3_mod3_eq (N + 1) (by omega) y
  have hpre_proj : ∀ e : ℕ, (2 ^ e * y.val) % 3 = 1 →
      projMod3 N ((((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
      ((((2 : ZMod (3 ^ (N + 1))) ^ e * projMod3 (N + 1) y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
    intro e hact
    have hpos : 1 ≤ 2 ^ e * y.val := by omega
    have h3m : 3 * ((2 ^ e * y.val - 1) / 3) = 2 ^ e * y.val - 1 := by omega
    set m := (2 ^ e * y.val - 1) / 3
    have hbig : (2 : ZMod (3 ^ (N + 2))) ^ e * y - 1 = ((3 * m : ℕ) : ZMod (3 ^ (N + 2))) := by
      rw [h3m, Nat.cast_sub hpos]; conv_lhs => rw [← ZMod.natCast_zmod_val y]
      push_cast; rfl
    have hsm : (2 : ZMod (3 ^ (N + 1))) ^ e * projMod3 (N + 1) y - 1 =
        ((3 * m : ℕ) : ZMod (3 ^ (N + 1))) := by
      have hpm : projMod3 (N + 1) y = (y.val : ZMod (3 ^ (N + 1))) := by
        unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val y]; rw [map_natCast]
      rw [hpm, h3m, Nat.cast_sub hpos]; push_cast; rfl
    have hL : ((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val / 3 = m % 3 ^ (N + 1) := by
      rw [hbig, ZMod.val_natCast, show N + 2 = (N + 1) + 1 by omega, pow_succ',
        Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
    have hR : ((2 : ZMod (3 ^ (N + 1))) ^ e * projMod3 (N + 1) y - 1).val / 3 = m % 3 ^ N := by
      rw [hsm, ZMod.val_natCast, pow_succ' 3 N, Nat.mul_mod_mul_left,
        Nat.mul_div_right _ (by decide)]
    rw [hL, hR]
    apply ZMod.val_injective (3 ^ N)
    unfold projMod3; rw [map_natCast, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ N)), Nat.mod_mod]
  unfold liftEP3
  by_cases hy0 : y.val % 3 = 0
  · simp only [hy0, hm3, ↓reduceIte]
  · by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · have ha' : (2 ^ v_min * (projMod3 (N + 1) y).val) % 3 = 1 := by
        rw [Nat.mul_mod, hm3, ← Nat.mul_mod, hact]
      simp only [hy0, hm3, hact, ha', ↓reduceIte]; rw [hpre_proj v_min hact]
    · have hn' : (2 ^ v_min * (projMod3 (N + 1) y).val) % 3 ≠ 1 := by
        rw [Nat.mul_mod, hm3, ← Nat.mul_mod]; exact hact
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
      simp only [hy0, hm3, hact, hn', ↓reduceIte]; rw [hpre_proj (v_min + 1) hact1]

private lemma deltaYP3_eq_liftEP3_deltaUP3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ (k + 2))) :
    deltaYP3 v_min p (k + 1) y = liftEP3 v_min p (k + 1) (deltaUP3 v_min p k) y := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  unfold deltaYP3 deltaUP3
  change liftEP3 v_min p (k + 1) (resolventP3 q (k + 1) (hP3 v_min p (k + 1))) y -
      liftEP3 v_min p k (resolventP3 q k (hP3 v_min p k)) (projMod3 (k + 1) y) =
    liftEP3 v_min p (k + 1) (resolventP3 q (k + 1) (fun x => hP3 v_min p (k + 1) x - hP3 v_min p k (projMod3 k x))) y
  rw [← projMod3_liftEP3 v_min p k hk]
  have hres_sub : ∀ x : ZMod (3 ^ (k + 1)),
      resolventP3 q (k + 1) (fun z => hP3 v_min p (k + 1) z - hP3 v_min p k (projMod3 k z)) x =
      resolventP3 q (k + 1) (hP3 v_min p (k + 1)) x - resolventP3 q k (hP3 v_min p k) (projMod3 k x) := fun x => by
    rw [resolventP3_sub, projMod3_resolventP3 q hq0 hq1 k]
  unfold liftEP3
  split_ifs <;> [ring; (rw [hres_sub]; ring); (rw [hres_sub]; ring)]

private lemma sum_range_three_perm (g : ℕ → ℝ) (q a : ℕ) (ha : a % 3 ≠ 0) :
    ∑ j ∈ Finset.range 3, g ((q + a * j) % 3) = ∑ j ∈ Finset.range 3, g j := by
  have hmod : ∀ j : ℕ, (q + a * j) % 3 = (q % 3 + (a % 3) * j) % 3 := by
    intro j; simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [Finset.sum_congr rfl (fun j _ => by rw [hmod j])]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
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
      have hdm : q + 4 * j = 3 * ((q + 4 * j) / 3) + (q + 4 * j) % 3 :=
        (Nat.div_add_mod (q + 4 * j) 3).symm
      calc q * 3 ^ N + r + 4 * j * 3 ^ N = (q + 4 * j) * 3 ^ N + r := by ring
        _ = (3 * ((q + 4 * j) / 3) + (q + 4 * j) % 3) * 3 ^ N + r := by conv_lhs => rw [hdm]
        _ = ((q + 4 * j) / 3) * (3 * 3 ^ N) + (r + ((q + 4 * j) % 3) * 3 ^ N) := by ring
        _ = ((q + 4 * j) / 3) * 3 ^ (N + 1) + (r + ((q + 4 * j) % 3) * 3 ^ N) := by rw [← pow_succ' 3 N]
    rw [hsum, mul_comm ((q + 4 * j) / 3) (3 ^ (N + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hRHS_lt]
  have hsum_pt : ∑ j ∈ Finset.range 3,
        f (t4Map3 (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) =
      ∑ j ∈ Finset.range 3, f (((r + ((q + 4 * j) % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) :=
    Finset.sum_congr rfl (fun j _ => congrArg f (hpt j))
  rw [hsum_pt, hr]
  exact sum_range_three_perm (fun t => f ((r + t * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) q 4 (by decide)

private lemma avgFiber3_resolventP3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) :
    avgFiber3 N (resolventP3 q (N + 1) f) x = resolventP3 q N (avgFiber3 N f) x := by
  exact resolventP3_unique q hq0 hq1 N (avgFiber3 N f)
    (avgFiber3 N (resolventP3 q (N + 1) f)) (fun z => by
      rw [← avgFiber3_t4Map3 N (resolventP3 q (N + 1) f) z]
      unfold avgFiber3
      have hfac : q ^ 2 * ((3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
            resolventP3 q (N + 1) f (t4Map3 (N + 1) (((z.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))))) =
          (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
            q ^ 2 * resolventP3 q (N + 1) f (t4Map3 (N + 1) (((z.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by
        rw [← Finset.mul_sum]; ring
      rw [hfac, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl (fun j _ => resolventP3_eq q hq0 hq1 (N + 1) f _)) x

private lemma avgFiber3_liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ)
    (U : ZMod (3 ^ (N + 1)) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    avgFiber3 (N + 1) (liftEP3 v_min p (N + 1) U) y = liftEP3 v_min p N (avgFiber3 N U) y := by
  have hy_mod : ∀ j : ℕ, (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 = y.val % 3 := by
    intro j
    have h3 : 3 ∣ 3 ^ (N + 2) := dvd_pow_self 3 (by omega)
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3]
    have haux : ∀ a : ℕ, (a + j * 3 ^ (N + 1)) % 3 = a % 3 := fun a => by
      rw [pow_succ' 3 N, show a + j * (3 * 3 ^ N) = a + 3 * (j * 3 ^ N) by ring,
        Nat.add_mul_mod_self_left]
    exact haux y.val
  unfold avgFiber3 liftEP3
  by_cases hy0 : y.val % 3 = 0
  · simp only [hy0, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun j _ => by rw [hy_mod j]; simp only [hy0, ↓reduceIte]), mul_zero]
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
        have hn : (2 ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 ≠ 1 := by
          rw [Nat.mul_mod, hm, ← Nat.mul_mod]; exact hact
        simp only [hm, hy0, hn, ↓reduceIte]
      · exact hbranch (v_min + 1) (3 * p * (1 - p)) hact1

private lemma hP3_zero_on_mul3 (v_min : ℕ) (p : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (y : ZMod (3 ^ N)) (hy : y.val % 3 = 0) : hP3 v_min p N y = 0 := by
  cases N with
  | zero => omega
  | succ m => unfold hP3 liftEP3; simp only [hy, ↓reduceIte]

private lemma avgFiber3_hP3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (N : ℕ) (x : ZMod (3 ^ N)), avgFiber3 N (hP3 v_min p (N + 1)) x = hP3 v_min p N x := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  intro N; induction N with
  | zero =>
    intro x
    have hx : x = 0 := ZMod.val_injective 1 (by have := x.val_lt; have h0 : (0 : ZMod 1).val = 0 := rfl; omega)
    subst hx; have h0 : hP3 v_min p 0 0 = 1 := rfl; rw [h0]; unfold avgFiber3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hres0 : resolventP3 q 0 (hP3 v_min p 0) 0 = (1 - q ^ 2)⁻¹ := by unfold resolventP3; simp [hP3]
    have hv0 : hP3 v_min p 1 (((0 : ZMod 1).val + 0 * 3 ^ 0 : ℕ) : ZMod 3) = 0 :=
      hP3_zero_on_mul3 v_min p 1 (by decide) _ (by decide)
    have h12 : hP3 v_min p 1 (((0 : ZMod 1).val + 1 * 3 ^ 0 : ℕ) : ZMod 3) +
        hP3 v_min p 1 (((0 : ZMod 1).val + 2 * 3 ^ 0 : ℕ) : ZMod 3) = 3 := by
      have h1 : (((0 : ZMod 1).val + 1 * 3 ^ 0 : ℕ) : ZMod 3) = 1 := by decide
      have h2 : (((0 : ZMod 1).val + 2 * 3 ^ 0 : ℕ) : ZMod 3) = 2 := by decide
      rw [h1, h2]
      change liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 1 +
        liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 2 = 3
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

private lemma sum_zmod_eq_sum_fiber (N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), g y =
      ∑ x : ZMod (3 ^ N), ∑ j ∈ Finset.range 3, g (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
  have hbij : Function.Bijective (fun p : ZMod (3 ^ N) × Fin 3 =>
      ((p.1.val + p.2.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · intro a b hab
      have ha : a.1.val + a.2.val * 3 ^ N < 3 ^ (N + 1) := by
        have h1 := a.1.val_lt; have h2 := a.2.isLt; rw [pow_succ' 3 N]
        have : a.2.val * 3 ^ N ≤ 2 * 3 ^ N := Nat.mul_le_mul_right _ (by omega); omega
      have hb : b.1.val + b.2.val * 3 ^ N < 3 ^ (N + 1) := by
        have h1 := b.1.val_lt; have h2 := b.2.isLt; rw [pow_succ' 3 N]
        have : b.2.val * 3 ^ N ≤ 2 * 3 ^ N := Nat.mul_le_mul_right _ (by omega); omega
      have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
      have hrem : a.1.val = b.1.val := by
        have h1 := congrArg (· % 3 ^ N) hv
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt a.1.val_lt, Nat.mod_eq_of_lt b.1.val_lt] at h1; exact h1
      have hq : a.2.val = b.2.val :=
        Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 3) N) (by omega)
      exact Prod.ext (ZMod.val_injective (3 ^ N) hrem) (Fin.ext hq)
    · rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin, pow_succ 3 N]
  rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Fin.sum_univ_three, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]; rfl

private lemma projMod3_fiber_lift (N : ℕ) (x : ZMod (3 ^ N)) (j : ℕ) :
    projMod3 N (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := by
  unfold projMod3
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
    ZMod.natCast_zmod_val]

private lemma sum_hP3_sq_pythagoras (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    meanSq3 (k + 1) (hP3 v_min p (k + 1)) = meanSq3 k (hP3 v_min p k) + shellL2P3 v_min p k := by
  have hcross : ∑ y : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k y * hP3 v_min p k (projMod3 k y) = 0 := by
    rw [sum_zmod_eq_sum_fiber]; apply Finset.sum_eq_zero; intro x _
    have hpt : ∀ j ∈ Finset.range 3,
        deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
          hP3 v_min p k (projMod3 k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) =
        (hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) - hP3 v_min p k x) *
          hP3 v_min p k x := fun j _ => by unfold deltaYP3; rw [projMod3_fiber_lift]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, Finset.sum_sub_distrib]
    have havg := avgFiber3_hP3 v_min p hp0 hp1 k x; unfold avgFiber3 at havg
    have hsum3 : ∑ _j ∈ Finset.range 3, hP3 v_min p k x = 3 * hP3 v_min p k x := by
      simp [Finset.sum_const, Finset.card_range]
    rw [hsum3]
    have h1 : ∑ j ∈ Finset.range 3, hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
        3 * hP3 v_min p k x := by linarith
    rw [h1, sub_self, zero_mul]
  have hlift_sq : ∑ y : ZMod (3 ^ (k + 1)), hP3 v_min p k (projMod3 k y) ^ 2 =
      3 * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2 := by
    rw [sum_zmod_eq_sum_fiber]
    have hpt : ∀ x : ZMod (3 ^ k),
        ∑ j ∈ Finset.range 3, hP3 v_min p k (projMod3 k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) ^ 2 =
        3 * hP3 v_min p k x ^ 2 := fun x => by
      rw [Finset.sum_congr rfl (fun j _ => by rw [projMod3_fiber_lift])]
      simp [Finset.sum_const, Finset.card_range]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
  have hexp : ∑ y : ZMod (3 ^ (k + 1)), hP3 v_min p (k + 1) y ^ 2 =
      ∑ y : ZMod (3 ^ (k + 1)), hP3 v_min p k (projMod3 k y) ^ 2 +
      2 * ∑ y : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k y * hP3 v_min p k (projMod3 k y) +
      ∑ y : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k y ^ 2 := by
    have hpt : ∀ y : ZMod (3 ^ (k + 1)), hP3 v_min p (k + 1) y ^ 2 =
        hP3 v_min p k (projMod3 k y) ^ 2 + 2 * (deltaYP3 v_min p k y * hP3 v_min p k (projMod3 k y)) +
          deltaYP3 v_min p k y ^ 2 := fun y => by unfold deltaYP3; ring
    rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  unfold meanSq3 shellL2P3
  rw [hexp, hcross, mul_zero, add_zero, hlift_sq, mul_add, pow_succ' (3 : ℝ) k]
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h3k]

/-! ### Pure-`ℝ` Discrete Trigonometric Orthogonality & Exact Parseval Engine -/

private lemma cos_two_pi_int_mul_add (m : ℤ) (x : ℝ) :
    Real.cos (x + (m : ℝ) * (2 * Real.pi)) = Real.cos x := by
  simpa only [mul_comm (m : ℝ) (2 * Real.pi)] using Real.cos_add_int_mul_two_pi x m

private lemma sin_two_pi_int_mul_add (m : ℤ) (x : ℝ) :
    Real.sin (x + (m : ℝ) * (2 * Real.pi)) = Real.sin x := by
  simpa only [mul_comm (m : ℝ) (2 * Real.pi)] using Real.sin_add_int_mul_two_pi x m

private lemma cos_angle_mod_eq (M a b : ℕ) (hM : 0 < M) (hmod : a % M = b % M) :
    Real.cos (2 * Real.pi * (a : ℝ) / (M : ℝ)) = Real.cos (2 * Real.pi * (b : ℝ) / (M : ℝ)) := by
  have hMne : (M : ℝ) ≠ 0 := by positivity
  set k : ℤ := ((a / M : ℕ) : ℤ) - ((b / M : ℕ) : ℤ)
  have hdiv : (a : ℤ) - (b : ℤ) = k * (M : ℤ) := by
    have ha : (M : ℤ) * ((a / M : ℕ) : ℤ) + ((a % M : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast Nat.div_add_mod a M
    have hb : (M : ℤ) * ((b / M : ℕ) : ℤ) + ((b % M : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast Nat.div_add_mod b M
    have hm : ((a % M : ℕ) : ℤ) = ((b % M : ℕ) : ℤ) := by exact_mod_cast hmod
    dsimp only [k]; nlinarith
  have hreal : 2 * Real.pi * (a : ℝ) / (M : ℝ) =
      2 * Real.pi * (b : ℝ) / (M : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    have hdivR : (a : ℝ) = (b : ℝ) + (k : ℝ) * (M : ℝ) := by
      have h1 : (a : ℝ) - (b : ℝ) = (k : ℝ) * (M : ℝ) := by exact_mod_cast hdiv
      linarith
    rw [hdivR]; field_simp [hMne]
  rw [hreal, cos_two_pi_int_mul_add]

private lemma sin_angle_mod_eq (M a b : ℕ) (hM : 0 < M) (hmod : a % M = b % M) :
    Real.sin (2 * Real.pi * (a : ℝ) / (M : ℝ)) = Real.sin (2 * Real.pi * (b : ℝ) / (M : ℝ)) := by
  have hMne : (M : ℝ) ≠ 0 := by positivity
  set k : ℤ := ((a / M : ℕ) : ℤ) - ((b / M : ℕ) : ℤ)
  have hdiv : (a : ℤ) - (b : ℤ) = k * (M : ℤ) := by
    have ha : (M : ℤ) * ((a / M : ℕ) : ℤ) + ((a % M : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast Nat.div_add_mod a M
    have hb : (M : ℤ) * ((b / M : ℕ) : ℤ) + ((b % M : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast Nat.div_add_mod b M
    have hm : ((a % M : ℕ) : ℤ) = ((b % M : ℕ) : ℤ) := by exact_mod_cast hmod
    dsimp only [k]; nlinarith
  have hreal : 2 * Real.pi * (a : ℝ) / (M : ℝ) =
      2 * Real.pi * (b : ℝ) / (M : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    have hdivR : (a : ℝ) = (b : ℝ) + (k : ℝ) * (M : ℝ) := by
      have h1 : (a : ℝ) - (b : ℝ) = (k : ℝ) * (M : ℝ) := by exact_mod_cast hdiv
      linarith
    rw [hdivR]; field_simp [hMne]
  rw [hreal, sin_two_pi_int_mul_add]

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
    intro K
    rw [Finset.mul_sum]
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
  exact (mul_eq_zero.mp hmul0).resolve_left (by exact mul_ne_zero (by norm_num) hsin_ne)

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

private lemma discrete_parseval_three (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    ∑ ξ ∈ Finset.range (3 ^ N), fMagSq N f ξ = meanSq3 N f := by
  let M := 3 ^ N
  have hM_pos : 0 < M := pow_pos (by decide) N
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hterm : ∀ ξ : ℕ, fMagSq N f ξ =
      ((M : ℝ)⁻¹) ^ 2 * ∑ x : ZMod M, ∑ y : ZMod M,
        f x * f y * Real.cos (2 * Real.pi * ((ξ : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (M : ℝ)) := by
    intro ξ
    unfold fMagSq fCos fSin
    have hcos_sq : (∑ x : ZMod M, f x * Real.cos (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ))) ^ 2 =
        ∑ x : ZMod M, ∑ y : ZMod M, (f x * f y) *
          (Real.cos (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ)) *
            Real.cos (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (M : ℝ))) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
    have hsin_sq : (∑ x : ZMod M, f x * Real.sin (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ))) ^ 2 =
        ∑ x : ZMod M, ∑ y : ZMod M, (f x * f y) *
          (Real.sin (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ)) *
            Real.sin (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (M : ℝ))) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
    have hM_cast : (3 ^ N : ℝ) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    rw [hM_cast, mul_pow, mul_pow, ← mul_add, hcos_sq, hsin_sq, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hdiff : 2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ) -
        2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (M : ℝ) =
        2 * Real.pi * ((ξ : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (M : ℝ) := by
      push_cast; ring
    have hcs := Real.cos_sub (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ))
      (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (M : ℝ))
    rw [hdiff] at hcs; linear_combination -(f x * f y) * hcs
  have hsum_eq : ∑ ξ ∈ Finset.range M, fMagSq N f ξ =
      ∑ ξ ∈ Finset.range M, ((M : ℝ)⁻¹) ^ 2 * ∑ x : ZMod M, ∑ y : ZMod M,
        f x * f y * Real.cos (2 * Real.pi * ((ξ : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (M : ℝ)) :=
    Finset.sum_congr rfl (fun ξ _ => hterm ξ)
  change ∑ ξ ∈ Finset.range M, fMagSq N f ξ = meanSq3 N f
  rw [hsum_eq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod M, ∑ ξ ∈ Finset.range M, ∑ y : ZMod M,
        f x * f y * Real.cos (2 * Real.pi * ((ξ : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (M : ℝ)) =
      (M : ℝ) * f x ^ 2 := by
    intro x; rw [Finset.sum_comm]
    have hxy : ∀ y : ZMod M, ∑ ξ ∈ Finset.range M,
          f x * f y * Real.cos (2 * Real.pi * ((ξ : ℝ) * (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ℝ)) / (M : ℝ)) =
        if y = x then (M : ℝ) * f x ^ 2 else 0 := by
      intro y; rw [← Finset.mul_sum]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
      · simp only [hyx, ↓reduceIte]
        have hnd : ¬ (M : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) := by
          rintro ⟨k, hk⟩
          have hx := x.val_lt; have hy := y.val_lt
          have hval : x.val = y.val := by
            have hk0 : k = 0 := by nlinarith
            rw [hk0, mul_zero] at hk; omega
          exact hyx (ZMod.val_injective M hval).symm
        have hdir := sum_cos_shift_dirichlet M hM_pos ((x.val : ℤ) - (y.val : ℤ)) hnd 0
        simp only [zero_add] at hdir
        rw [hdir, mul_zero]
    rw [Finset.sum_congr rfl (fun y _ => hxy y)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum]
  unfold meanSq3; dsimp only [M]; push_cast
  have hne : (3 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [hne]

/-!
## Section 1: Exact `1`-Line Bloch Duality & Self-Closing Evolution Law (`[MH3A]`) +
## Exact `3`-Line Dual-Walk First-Split Renewal Identity (`[MJ3B / MJ1]`)
-/

private lemma branchEmbThree_s21_and_t4 (M : ℕ) (y : ZMod (3 ^ M)) :
    t4Map3 (M + 1) (branchEmbThree 2 M y) = branchEmbThree 1 M (s21Map3 M y) ∧
    s21Map3 (M + 1) (branchEmbThree 1 M y) = branchEmbThree 1 M (s21Map3 M y) := by
  have h4 : (2 : ZMod (3 ^ (M + 1))) ^ 2 = 4 := by norm_num
  have h2y_lt : (2 * y.val + 1) / 3 ^ M ≤ 2 := by
    have := y.val_lt; have hpos : 0 < 3 ^ M := pow_pos (by decide) M
    exact Nat.div_le_of_le_mul (by omega)
  have hs21_cast : ((3 * (s21Map3 M y).val + 1 : ℕ) : ZMod (3 ^ (M + 1))) =
      ((6 * y.val + 4 : ℕ) : ZMod (3 ^ (M + 1))) := by
    have hval : (s21Map3 M y).val = (2 * y.val + 1) % 3 ^ M := by
      have heq : s21Map3 M y = ((2 * y.val + 1 : ℕ) : ZMod (3 ^ M)) := by
        unfold s21Map3
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        push_cast; rfl
      rw [heq, ZMod.val_natCast]
    have hdm : 2 * y.val + 1 = 3 ^ M * ((2 * y.val + 1) / 3 ^ M) + (2 * y.val + 1) % 3 ^ M :=
      (Nat.div_add_mod (2 * y.val + 1) (3 ^ M)).symm
    have hnat : 6 * y.val + 4 = 3 ^ (M + 1) * ((2 * y.val + 1) / 3 ^ M) + (3 * ((2 * y.val + 1) % 3 ^ M) + 1) := by
      rw [pow_succ' 3 M]; linarith
    rw [hval]
    conv_rhs => rw [hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  constructor
  · apply (isUnit_two_zmod3 (M + 1)).mul_left_cancel
    unfold t4Map3 branchEmbThree
    have h24 : (2 : ZMod (3 ^ (M + 1))) * (4 * ((inv2Three (M + 1)) ^ 2 *
        ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (M + 1)))) + 1) =
        2 * (((2 : ZMod (3 ^ (M + 1))) * inv2Three (M + 1)) ^ 2 *
          ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (M + 1))) + 1) := by ring
    rw [h24, two_mul_inv2Three, one_pow, one_mul, pow_one, ← mul_assoc, two_mul_inv2Three,
      one_mul, hs21_cast]
    push_cast; ring
  · apply (isUnit_two_zmod3 (M + 1)).mul_left_cancel
    conv_lhs => unfold s21Map3 branchEmbThree
    conv_rhs => unfold branchEmbThree
    have hL : (2 : ZMod (3 ^ (M + 1))) * (2 * ((inv2Three (M + 1)) ^ 1 *
        ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (M + 1)))) + 1) =
        2 * (((2 : ZMod (3 ^ (M + 1))) * inv2Three (M + 1)) *
          ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (M + 1))) + 1) := by ring
    have hR : (2 : ZMod (3 ^ (M + 1))) * ((inv2Three (M + 1)) ^ 1 *
        ((3 * (s21Map3 M y).val + 1 : ℕ) : ZMod (3 ^ (M + 1)))) =
        ((2 : ZMod (3 ^ (M + 1))) * inv2Three (M + 1)) *
          ((3 * (s21Map3 M y).val + 1 : ℕ) : ZMod (3 ^ (M + 1))) := by ring
    rw [hL, hR, two_mul_inv2Three, one_mul, hs21_cast]; push_cast; ring

private lemma stratum1_eq_image_branchEmb2 (M : ℕ) :
    stratumSet3 (M + 1) 1 = Finset.univ.image (branchEmbThree 2 M) := by
  rw [branchEmbThree_image_eq_act 2 M]
  ext y; simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private lemma stratum2_eq_image_branchEmb1 (M : ℕ) :
    stratumSet3 (M + 1) 2 = Finset.univ.image (branchEmbThree 1 M) := by
  rw [branchEmbThree_image_eq_act 1 M]
  ext y; simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- **Theorem 1.1 (`[MH3A]` Exact `1`-Line Bloch Duality & Self-Closing Evolution Law + `[MJ3B / MJ1]`
Exact `3`-Line Dual-Walk First-Split Renewal Identity)**:
1. **Exact `1`-Line Bloch Duality (`∀ M : ℕ, ∀ p ∈ (0, 1), ∀ G : ZMod (3 ^ M) → ℝ`)**:
   With `Δ = liftEP3 1 p M G` and `q = 1 - p`:
   - `stratumMeanSq M 1 Δ = 9 * p ^ 2 * q ^ 2 * meanSq3 M G`,
     `stratumMeanSq M 2 Δ = 9 * p ^ 2 * meanSq3 M G`,
     `meanSq3 (M + 1) Δ = 3 * p ^ 2 * (1 + q ^ 2) * meanSq3 M G`;
   - **`cov4Stratum1 M Δ = 3 * q * s21Corr3 (M + 1) Δ`**,
     **`cov4Stratum1 M Δ = 9 * p ^ 2 * q * s21Corr3 M G`**,
     **`s21Corr3 (M + 1) Δ = 3 * p ^ 2 * s21Corr3 M G`**;
   - Whenever `0 < meanSq3 M G`:
     **`blochCorr3 M Δ = s21Corr3 M G / meanSq3 M G`** (`9 p^2 q` cancels identically!) AND
     **`s21Corr3 (M + 1) Δ / meanSq3 (M + 1) Δ = (1 / (1 + q ^ 2)) * blochCorr3 M Δ`**!
2. **Exact `1`-Step Self-Closing Bloch Evolution (`∀ M : ℕ, ∀ p ∈ (0, 1), ∀ G : ZMod (3 ^ M) → ℝ`)**:
   With `Δ = liftEP3 1 p M G`, `G_next = resolventP3 (1 - p) (M + 1) Δ`, and `Δ_next = liftEP3 1 p (M + 1) G_next`:
   Whenever `0 < meanSq3 M G` and `0 < meanSq3 (M + 1) G_next`:
   `blochCorr3 (M + 1) Δ_next = ((meanSq3 (M + 1) Δ / meanSq3 (M + 1) G_next) / (1 + q ^ 2)) * blochCorr3 M Δ + (s21Corr3 (M + 1) G_next - s21Corr3 (M + 1) Δ) / meanSq3 (M + 1) G_next`,
   where `s21Corr3 (M + 1) G_next - s21Corr3 (M + 1) Δ = ((3 ^ (M + 1) : ℝ)⁻¹) * ∑ x, (q^2 * Δ x * G_next (t4Map3 (M+1) (s21Map3 (M+1) x)) + q^2 * G_next (t4Map3 (M+1) x) * Δ (s21Map3 (M+1) x) + q^4 * G_next (t4Map3 (M+1) x) * G_next (t4Map3 (M+1) (s21Map3 (M+1) x)))`!
   (Specializes verbatim to `G = deltaUP3 1 p k`, `Δ = deltaYP3 1 p (k + 1)` for ALL `k ≥ 1`!)
3. **`[MJ3B / MJ1]` Exact `3`-Line Dual-Walk First-Split Renewal Identity (`∀ v_min, ∀ p ∈ (0, 1), ∀ N, ∀ h`)**:
   With `F = resolventP3 (1 - p) N h` and `α = 3 * p / (2 - p)`:
   - `meanSq3 (N + 1) (liftEP3 v_min p N F) = α * meanSq3 N h + 2 * α * (((3 ^ N : ℝ)⁻¹) * ∑ x, h x * (F x - h x))`;
   - Specialized to `h = hP3 v_min p N` at `p = 1 / 2` (`α = 1`):
     **`shellL2P3 v_min (1 / 2) N = 2 * (((3 ^ N : ℝ)⁻¹) * ∑ x, hP3 v_min (1/2) N x * (F_N x - hP3 v_min (1/2) N x))`**
     **`= (1 / 2) * (((3 ^ N : ℝ)⁻¹) * ∑ x, hP3 v_min (1/2) N x * F_N (t4Map3 N x))`**! -/
theorem exact_one_line_bloch_duality_contraction_factor_and_dual_walk_renewal_identity :
    (∀ (M : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (G : ZMod (3 ^ M) → ℝ),
      let Δ := liftEP3 1 p M G
      let q := 1 - p
      stratumMeanSq M 1 Δ = 9 * p ^ 2 * q ^ 2 * meanSq3 M G ∧
      stratumMeanSq M 2 Δ = 9 * p ^ 2 * meanSq3 M G ∧
      meanSq3 (M + 1) Δ = 3 * p ^ 2 * (1 + q ^ 2) * meanSq3 M G ∧
      cov4Stratum1 M Δ = 9 * p ^ 2 * q * s21Corr3 M G ∧
      s21Corr3 (M + 1) Δ = 3 * p ^ 2 * s21Corr3 M G ∧
      cov4Stratum1 M Δ = 3 * q * s21Corr3 (M + 1) Δ ∧
      (0 < meanSq3 M G →
        blochCorr3 M Δ = s21Corr3 M G / meanSq3 M G ∧
        s21Corr3 (M + 1) Δ / meanSq3 (M + 1) Δ = (1 / (1 + q ^ 2)) * blochCorr3 M Δ)) ∧
    (∀ (M : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (G : ZMod (3 ^ M) → ℝ),
      let Δ := liftEP3 1 p M G
      let q := 1 - p
      let Gn := resolventP3 q (M + 1) Δ
      let Δn := liftEP3 1 p (M + 1) Gn
      s21Corr3 (M + 1) Gn - s21Corr3 (M + 1) Δ =
        ((3 ^ (M + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (M + 1)),
          (q ^ 2 * Δ x * Gn (t4Map3 (M + 1) (s21Map3 (M + 1) x)) +
            q ^ 2 * Gn (t4Map3 (M + 1) x) * Δ (s21Map3 (M + 1) x) +
            q ^ 4 * Gn (t4Map3 (M + 1) x) * Gn (t4Map3 (M + 1) (s21Map3 (M + 1) x))) ∧
      (0 < meanSq3 M G → 0 < meanSq3 (M + 1) Gn →
        blochCorr3 (M + 1) Δn =
          ((meanSq3 (M + 1) Δ / meanSq3 (M + 1) Gn) / (1 + q ^ 2)) * blochCorr3 M Δ +
            (s21Corr3 (M + 1) Gn - s21Corr3 (M + 1) Δ) / meanSq3 (M + 1) Gn)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 →
      0 < meanSq3 (k + 1) (deltaUP3 1 p k) →
        blochCorr3 (k + 1) (deltaYP3 1 p (k + 1)) =
          s21Corr3 (k + 1) (deltaUP3 1 p k) / meanSq3 (k + 1) (deltaUP3 1 p k) ∧
        s21Corr3 (k + 2) (deltaYP3 1 p (k + 1)) / meanSq3 (k + 2) (deltaYP3 1 p (k + 1)) =
          (1 / (1 + (1 - p) ^ 2)) * blochCorr3 (k + 1) (deltaYP3 1 p (k + 1))) ∧
    (∀ (v_min N : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (h : ZMod (3 ^ N) → ℝ),
      let F := resolventP3 (1 - p) N h
      let α := 3 * p / (2 - p)
      meanSq3 (N + 1) (liftEP3 v_min p N F) =
        α * meanSq3 N h + 2 * α * (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), h x * (F x - h x))) ∧
    (∀ (v_min N : ℕ),
      let h := hP3 v_min (1 / 2) N
      let F := resolventP3 (1 / 2) N h
      shellL2P3 v_min (1 / 2) N = 2 * (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), h x * (F x - h x)) ∧
      shellL2P3 v_min (1 / 2) N = (1 / 2 : ℝ) * (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), h x * F (t4Map3 N x))) := by
  have hbloch : ∀ (M : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (G : ZMod (3 ^ M) → ℝ),
      let Δ := liftEP3 1 p M G
      let q := 1 - p
      stratumMeanSq M 1 Δ = 9 * p ^ 2 * q ^ 2 * meanSq3 M G ∧
      stratumMeanSq M 2 Δ = 9 * p ^ 2 * meanSq3 M G ∧
      meanSq3 (M + 1) Δ = 3 * p ^ 2 * (1 + q ^ 2) * meanSq3 M G ∧
      cov4Stratum1 M Δ = 9 * p ^ 2 * q * s21Corr3 M G ∧
      s21Corr3 (M + 1) Δ = 3 * p ^ 2 * s21Corr3 M G ∧
      cov4Stratum1 M Δ = 3 * q * s21Corr3 (M + 1) Δ ∧
      (0 < meanSq3 M G →
        blochCorr3 M Δ = s21Corr3 M G / meanSq3 M G ∧
        s21Corr3 (M + 1) Δ / meanSq3 (M + 1) Δ = (1 / (1 + q ^ 2)) * blochCorr3 M Δ) := by
    intro M p hp0 hp1 G
    set Δ := liftEP3 1 p M G
    set q := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hs1 : stratumMeanSq M 1 Δ = 9 * p ^ 2 * q ^ 2 * meanSq3 M G := by
      unfold stratumMeanSq meanSq3
      rw [stratum1_eq_image_branchEmb2 M,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj 2 M h)]
      have hpt : ∀ x : ZMod (3 ^ M), Δ (branchEmbThree 2 M x) ^ 2 = (9 * p ^ 2 * q ^ 2) * G x ^ 2 := fun x => by
        dsimp only [Δ, q]; rw [liftEP3_branchEmbThree_a1 1 p M G x]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]; ring
    have hs2 : stratumMeanSq M 2 Δ = 9 * p ^ 2 * meanSq3 M G := by
      unfold stratumMeanSq meanSq3
      rw [stratum2_eq_image_branchEmb1 M,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj 1 M h)]
      have hpt : ∀ x : ZMod (3 ^ M), Δ (branchEmbThree 1 M x) ^ 2 = (9 * p ^ 2) * G x ^ 2 := fun x => by
        dsimp only [Δ]; rw [liftEP3_branchEmbThree_a0 1 p M G x]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]; ring
    have hfull : meanSq3 (M + 1) Δ = 3 * p ^ 2 * (1 + q ^ 2) * meanSq3 M G := by
      unfold meanSq3; dsimp only [Δ, q]
      rw [sum_liftEP3_sq 1 p M G, pow_succ' (3 : ℝ) M]
      have hne : (3 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [hne]; ring
    have hcov4 : cov4Stratum1 M Δ = 9 * p ^ 2 * q * s21Corr3 M G := by
      unfold cov4Stratum1 s21Corr3
      rw [stratum1_eq_image_branchEmb2 M,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj 2 M h)]
      have hpt : ∀ y : ZMod (3 ^ M),
          Δ (branchEmbThree 2 M y) * Δ (t4Map3 (M + 1) (branchEmbThree 2 M y)) =
            (9 * p ^ 2 * q) * (G y * G (s21Map3 M y)) := fun y => by
        rw [(branchEmbThree_s21_and_t4 M y).1]
        dsimp only [Δ, q]
        rw [liftEP3_branchEmbThree_a1 1 p M G y, liftEP3_branchEmbThree_a0 1 p M G (s21Map3 M y)]; ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), ← Finset.mul_sum]; ring
    have hs21 : s21Corr3 (M + 1) Δ = 3 * p ^ 2 * s21Corr3 M G := by
      unfold s21Corr3
      have hsub : ∑ x : ZMod (3 ^ (M + 1)), Δ x * Δ (s21Map3 (M + 1) x) =
          ∑ x ∈ stratumSet3 (M + 1) 2, Δ x * Δ (s21Map3 (M + 1) x) := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        have hne2 : x.val % 3 ≠ 2 := fun h2 => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        by_cases hx0 : x.val % 3 = 0
        · dsimp only [Δ]; unfold liftEP3; simp only [hx0, ↓reduceIte, zero_mul]
        · have hx1 : x.val % 3 = 1 := by omega
          have hs0 : (s21Map3 (M + 1) x).val % 3 = 0 := by
            rw [s21Map3_mod3 (M + 1) (by omega) x]; omega
          dsimp only [Δ]; unfold liftEP3; simp only [hs0, ↓reduceIte, mul_zero]
      rw [hsub, stratum2_eq_image_branchEmb1 M,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj 1 M h)]
      have hpt : ∀ y : ZMod (3 ^ M),
          Δ (branchEmbThree 1 M y) * Δ (s21Map3 (M + 1) (branchEmbThree 1 M y)) =
            (9 * p ^ 2) * (G y * G (s21Map3 M y)) := fun y => by
        rw [(branchEmbThree_s21_and_t4 M y).2]
        dsimp only [Δ]
        rw [liftEP3_branchEmbThree_a0 1 p M G y, liftEP3_branchEmbThree_a0 1 p M G (s21Map3 M y)]; ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), ← Finset.mul_sum, pow_succ' (3 : ℝ) M]
      have hne : (3 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [hne]; ring
    have hcov_s21 : cov4Stratum1 M Δ = 3 * q * s21Corr3 (M + 1) Δ := by rw [hcov4, hs21]; ring
    refine ⟨hs1, hs2, hfull, hcov4, hs21, hcov_s21, ?_⟩
    intro hGpos
    have hden : Real.sqrt (stratumMeanSq M 1 Δ * stratumMeanSq M 2 Δ) =
        9 * p ^ 2 * q * meanSq3 M G := by
      rw [hs1, hs2]
      have hsq : (9 * p ^ 2 * q ^ 2 * meanSq3 M G) * (9 * p ^ 2 * meanSq3 M G) =
          (9 * p ^ 2 * q * meanSq3 M G) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hc : blochCorr3 M Δ = s21Corr3 M G / meanSq3 M G := by
      unfold blochCorr3; rw [hcov4, hden]
      have hne : 9 * p ^ 2 * q ≠ 0 := by positivity
      exact mul_div_mul_left _ _ hne
    have hA : s21Corr3 (M + 1) Δ / meanSq3 (M + 1) Δ = (1 / (1 + q ^ 2)) * blochCorr3 M Δ := by
      rw [hs21, hfull, hc]
      have hne1 : 3 * p ^ 2 ≠ 0 := by positivity
      have hne2 : 1 + q ^ 2 ≠ 0 := by positivity
      have hne3 : meanSq3 M G ≠ 0 := ne_of_gt hGpos
      field_simp [hne1, hne2, hne3]
    exact ⟨hc, hA⟩
  have hren : ∀ (v_min N : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (h : ZMod (3 ^ N) → ℝ),
      let F := resolventP3 (1 - p) N h
      let α := 3 * p / (2 - p)
      meanSq3 (N + 1) (liftEP3 v_min p N F) =
        α * meanSq3 N h + 2 * α * (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), h x * (F x - h x)) := by
    intro v_min N p hp0 hp1 h
    set q := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    set F := resolventP3 q N h
    have hshift : ∑ x : ZMod (3 ^ N), F (t4Map3 N x) ^ 2 = ∑ x : ZMod (3 ^ N), F x ^ 2 :=
      Fintype.sum_bijective (t4Map3 N) (t4Map3_bijective N) _ _ (fun _ => rfl)
    have hsq_id : (1 - q ^ 4) * ∑ x : ZMod (3 ^ N), F x ^ 2 =
        ∑ x : ZMod (3 ^ N), h x ^ 2 + 2 * ∑ x : ZMod (3 ^ N), h x * (F x - h x) := by
      have hpt : ∀ x : ZMod (3 ^ N), (q ^ 2 * F (t4Map3 N x)) ^ 2 = (F x - h x) ^ 2 := fun x => by
        have hr := resolventP3_eq q hq0 hq1 N h x
        change F x - q ^ 2 * F (t4Map3 N x) = h x at hr
        have heq : q ^ 2 * F (t4Map3 N x) = F x - h x := by linarith
        rw [heq]
      have hL : ∑ x : ZMod (3 ^ N), (q ^ 2 * F (t4Map3 N x)) ^ 2 =
          q ^ 4 * ∑ x : ZMod (3 ^ N), F x ^ 2 := by
        have hptL : ∀ x : ZMod (3 ^ N), (q ^ 2 * F (t4Map3 N x)) ^ 2 = q ^ 4 * F (t4Map3 N x) ^ 2 :=
          fun _ => by ring
        rw [Finset.sum_congr rfl (fun x _ => hptL x), ← Finset.mul_sum, hshift]
      have hR : ∑ x : ZMod (3 ^ N), (F x - h x) ^ 2 =
          ∑ x : ZMod (3 ^ N), F x ^ 2 - ∑ x : ZMod (3 ^ N), h x ^ 2 -
            2 * ∑ x : ZMod (3 ^ N), h x * (F x - h x) := by
        have h1 : ∀ x : ZMod (3 ^ N), (F x - h x) ^ 2 = F x ^ 2 - h x ^ 2 - 2 * (h x * (F x - h x)) :=
          fun x => by ring
        rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      have heq : ∑ x : ZMod (3 ^ N), (q ^ 2 * F (t4Map3 N x)) ^ 2 =
          ∑ x : ZMod (3 ^ N), (F x - h x) ^ 2 := Finset.sum_congr rfl (fun x _ => hpt x)
      rw [hL, hR] at heq; linarith
    unfold meanSq3
    change ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)), liftEP3 v_min p N F y ^ 2 = _
    rw [sum_liftEP3_sq v_min p N F, pow_succ' (3 : ℝ) N]
    have h1q4 : 1 - q ^ 4 = p * (2 - p) * (1 + q ^ 2) := by dsimp only [q]; ring
    have hne1 : (3 : ℝ) ^ N ≠ 0 := by positivity
    have hne2 : 2 - p ≠ 0 := by linarith
    have hne3 : 1 - q ^ 4 ≠ 0 := by rw [h1q4]; positivity
    have hFsum : ∑ x : ZMod (3 ^ N), F x ^ 2 =
        (1 - q ^ 4)⁻¹ * (∑ x : ZMod (3 ^ N), h x ^ 2 + 2 * ∑ x : ZMod (3 ^ N), h x * (F x - h x)) := by
      rw [← hsq_id, inv_mul_cancel_left₀ hne3]
    rw [hFsum, h1q4]
    have hne_p : p ≠ 0 := ne_of_gt hp0
    have hne_q2 : 1 + q ^ 2 ≠ 0 := by positivity
    dsimp only [q] at hne_q2 ⊢
    field_simp [hne1, hne2, hne_p, hne_q2]; ring
  refine ⟨hbloch, ?_, ?_, hren, ?_⟩
  · intro M p hp0 hp1 G
    set Δ := liftEP3 1 p M G
    set q := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    set Gn := resolventP3 q (M + 1) Δ
    set Δn := liftEP3 1 p (M + 1) Gn
    have htail : s21Corr3 (M + 1) Gn - s21Corr3 (M + 1) Δ =
        ((3 ^ (M + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (M + 1)),
          (q ^ 2 * Δ x * Gn (t4Map3 (M + 1) (s21Map3 (M + 1) x)) +
            q ^ 2 * Gn (t4Map3 (M + 1) x) * Δ (s21Map3 (M + 1) x) +
            q ^ 4 * Gn (t4Map3 (M + 1) x) * Gn (t4Map3 (M + 1) (s21Map3 (M + 1) x))) := by
      unfold s21Corr3; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have h1 := resolventP3_eq q hq0 hq1 (M + 1) Δ x
      have h2 := resolventP3_eq q hq0 hq1 (M + 1) Δ (s21Map3 (M + 1) x)
      change Gn x - q ^ 2 * Gn (t4Map3 (M + 1) x) = Δ x at h1
      change Gn (s21Map3 (M + 1) x) - q ^ 2 * Gn (t4Map3 (M + 1) (s21Map3 (M + 1) x)) =
        Δ (s21Map3 (M + 1) x) at h2
      have e1 : Gn x = Δ x + q ^ 2 * Gn (t4Map3 (M + 1) x) := by linarith
      have e2 : Gn (s21Map3 (M + 1) x) = Δ (s21Map3 (M + 1) x) +
          q ^ 2 * Gn (t4Map3 (M + 1) (s21Map3 (M + 1) x)) := by linarith
      rw [e1, e2]; ring
    refine ⟨htail, fun hGpos hGnpos => ?_⟩
    have hcur := (hbloch M p hp0 hp1 G).2.2.2.2.2.2 hGpos
    have hnxt := (hbloch (M + 1) p hp0 hp1 Gn).2.2.2.2.2.2 hGnpos
    have hΔpos : 0 < meanSq3 (M + 1) Δ := by
      rw [(hbloch M p hp0 hp1 G).2.2.1]; positivity
    have hA : s21Corr3 (M + 1) Δ = (1 / (1 + q ^ 2)) * blochCorr3 M Δ * meanSq3 (M + 1) Δ := by
      have := hcur.2; rw [div_eq_iff (ne_of_gt hΔpos)] at this; exact this
    rw [hnxt.1]
    have hsplit : s21Corr3 (M + 1) Gn / meanSq3 (M + 1) Gn =
        s21Corr3 (M + 1) Δ / meanSq3 (M + 1) Gn +
          (s21Corr3 (M + 1) Gn - s21Corr3 (M + 1) Δ) / meanSq3 (M + 1) Gn := by
      rw [← add_div]; congr 1; ring
    rw [hsplit, hA]; ring
  · intro k hk p hp0 hp1 hUpos
    have hfun : deltaYP3 1 p (k + 1) = liftEP3 1 p (k + 1) (deltaUP3 1 p k) :=
      funext (deltaYP3_eq_liftEP3_deltaUP3 1 p hp0 hp1 k hk)
    rw [hfun]
    exact (hbloch (k + 1) p hp0 hp1 (deltaUP3 1 p k)).2.2.2.2.2.2 hUpos
  · intro v_min N
    have hr := hren v_min N (1 / 2) (by norm_num) (by norm_num) (hP3 v_min (1 / 2) N)
    have hpy := sum_hP3_sq_pythagoras v_min (1 / 2) (by norm_num) (by norm_num) N
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have hα : (3 * (1 / 2 : ℝ) / (2 - 1 / 2)) = 1 := by norm_num
    change meanSq3 (N + 1) (hP3 v_min (1 / 2) (N + 1)) = _ at hr
    rw [h12, hα, one_mul, mul_one] at hr
    have hsh1 : shellL2P3 v_min (1 / 2) N =
        2 * (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N),
          hP3 v_min (1 / 2) N x * (resolventP3 (1 / 2) N (hP3 v_min (1 / 2) N) x - hP3 v_min (1 / 2) N x)) := by
      linarith
    have hsh2 : shellL2P3 v_min (1 / 2) N =
        (1 / 2 : ℝ) * (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N),
          hP3 v_min (1 / 2) N x * resolventP3 (1 / 2) N (hP3 v_min (1 / 2) N) (t4Map3 N x)) := by
      rw [hsh1]
      have hpt : ∀ x : ZMod (3 ^ N),
          hP3 v_min (1 / 2) N x * (resolventP3 (1 / 2) N (hP3 v_min (1 / 2) N) x - hP3 v_min (1 / 2) N x) =
          (1 / 4 : ℝ) * (hP3 v_min (1 / 2) N x * resolventP3 (1 / 2) N (hP3 v_min (1 / 2) N) (t4Map3 N x)) := fun x => by
        have he := resolventP3_eq (1 / 2) (by norm_num) (by norm_num) N (hP3 v_min (1 / 2) N) x
        linear_combination hP3 v_min (1 / 2) N x * he
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]; ring
    exact ⟨hsh1, hsh2⟩


/-!
## Section 2: Formal Barrier `#53` (`[MH3B]`) — Exact `r = 0` Fiber Eigenvectors (`c = ±1`),
## Exact Zero-`ℂ` `liftEP3` Fourier Transfer Law, & All-`r` `2^k`-Resonance Eigenmode (`λ_low ≡ 1`)
-/

/-- Exact `r = 0` Bloch `+1` fiber eigenvector `G_+ = (+1, +1, -2)` on `{3^k - 1, 2·3^k - 1, 3^{k+1} - 1}`. -/
def fiberEigPlus (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  if x.val = 3 ^ k - 1 then 1
  else if x.val = 2 * 3 ^ k - 1 then 1
  else if x.val = 3 ^ (k + 1) - 1 then -2
  else 0

/-- Exact `r = 0` Bloch `-1` fiber eigenvector `G_- = (+1, -1, 0)` on `{3^k - 1, 2·3^k - 1, 3^{k+1} - 1}`. -/
def fiberEigMinus (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  if x.val = 3 ^ k - 1 then 1
  else if x.val = 2 * 3 ^ k - 1 then -1
  else 0

/-- Exact inverse `T_4`-resolvent operator `(I - (1 - p)^2 T_4) G` on `ZMod (3 ^ N)`. -/
noncomputable def resolventInv3 (p : ℝ) (N : ℕ) (G : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  G x - (1 - p) ^ 2 * G (t4Map3 N x)

/-- Exact `3`-step Bloch critical correlation threshold `c_crit(p) = (1 - A_0(p)) / B_0(p)`. -/
noncomputable def blochCCrit (p : ℝ) : ℝ :=
  let q := 1 - p
  let den := (1 - q ^ 6) ^ 2
  let A0 := 3 * p ^ 2 * ((1 + q ^ 4) * (q ^ 2 + q ^ 4) + q ^ 10 + 1) / den
  let B0 := 3 * p ^ 2 * (2 * q ^ 3 * (1 + q ^ 4) + 2 * q ^ 5) / den
  (1 - A0) / B0

/-- Exact `0`-alias `2^k`-frequency geometric walk `(W_p a)(k) = ∑_{m=0}^{k-1} p (1 - p)^m a(k - 1 - m)`. -/
noncomputable def walkOp (p : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k, p * (1 - p) ^ m * a (k - 1 - m)

/-- Exact `r`-fold iterate of the `0`-alias `2^k`-frequency geometric walk. -/
noncomputable def walkOpIter (p : ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, a => a
  | r + 1, a => walkOp p (walkOpIter p r a)

/-- Box wavepacket `1_{[0, M)}` in log-frequency `k` on `ℕ`. -/
def boxVec (M k : ℕ) : ℝ := if k < M then 1 else 0

private lemma blochCCrit_lt_one (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : blochCCrit p < 1 := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have h1q6 : 0 < 1 - q ^ 6 := by have := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide : 6 ≠ 0); linarith
  set den := (1 - q ^ 6) ^ 2
  set A0 := 3 * p ^ 2 * ((1 + q ^ 4) * (q ^ 2 + q ^ 4) + q ^ 10 + 1) / den
  set B0 := 3 * p ^ 2 * (2 * q ^ 3 * (1 + q ^ 4) + 2 * q ^ 5) / den
  have hden_pos : 0 < den := sq_pos_of_pos h1q6
  have hB0_pos : 0 < B0 := by dsimp only [B0]; positivity
  have hAB : A0 + B0 - 1 = 2 * p ^ 2 / (1 + q + q ^ 2) := by
    dsimp only [A0, B0, den]
    have hne1 : 1 - q ^ 6 ≠ 0 := ne_of_gt h1q6
    have hne2 : 1 + q + q ^ 2 ≠ 0 := by positivity
    have hp_eq : p = 1 - q := by dsimp only [q]; ring
    rw [hp_eq]; field_simp [hne1, hne2]; ring
  have hgap : 0 < A0 + B0 - 1 := by rw [hAB]; positivity
  change (1 - A0) / B0 < 1
  rw [div_lt_one hB0_pos]; linarith

private lemma liftEP3_fCos_fSin_transfer (v_min N : ℕ) (p : ℝ) (U : ZMod (3 ^ N) → ℝ) (η : ℕ) :
    let z0 := ((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val
    let z1 := ((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val
    let φ0 := 2 * Real.pi * (z0 : ℝ) / (3 ^ (N + 1) : ℝ)
    let φ1 := 2 * Real.pi * (z1 : ℝ) / (3 ^ (N + 1) : ℝ)
    fCos (N + 1) (liftEP3 v_min p N U) η =
      p * (Real.cos φ0 * fCos N U z0 - Real.sin φ0 * fSin N U z0) +
      p * (1 - p) * (Real.cos φ1 * fCos N U z1 - Real.sin φ1 * fSin N U z1) ∧
    fSin (N + 1) (liftEP3 v_min p N U) η =
      p * (Real.sin φ0 * fCos N U z0 + Real.cos φ0 * fSin N U z0) +
      p * (1 - p) * (Real.sin φ1 * fCos N U z1 + Real.cos φ1 * fSin N U z1) := by
  set A0 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => (2 ^ v_min * y.val) % 3 = 1)
  set A1 := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => (2 ^ (v_min + 1) * y.val) % 3 = 1)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro y h0 h1
    have ha0 : (2 ^ v_min * y.val) % 3 = 1 := (Finset.mem_filter.mp h0).2
    have ha1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := (Finset.mem_filter.mp h1).2
    rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
      Nat.mul_mod, ha0] at ha1; omega
  have hzero_out : ∀ y : ZMod (3 ^ (N + 1)), y ∉ A0 ∪ A1 → liftEP3 v_min p N U y = 0 := by
    intro y hy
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
  have hbranch_angle : ∀ (e : ℕ) (x : ZMod (3 ^ N)),
      let z := ((inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1)))).val
      (η * (branchEmbThree e N x).val) % 3 ^ (N + 1) = (3 * z * x.val + z) % 3 ^ (N + 1) := by
    intro e x
    set z := ((inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1)))).val
    have hcast : ((η * (branchEmbThree e N x).val : ℕ) : ZMod (3 ^ (N + 1))) =
        ((3 * z * x.val + z : ℕ) : ZMod (3 ^ (N + 1))) := by
      have hz_eq : (z : ZMod (3 ^ (N + 1))) = (inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1))) :=
        ZMod.natCast_zmod_val _
      push_cast; rw [ZMod.natCast_zmod_val, hz_eq]
      unfold branchEmbThree
      have hpow : (2 : ZMod (3 ^ (N + 1))) ^ e * ((inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1)))) =
          (η : ZMod (3 ^ (N + 1))) := by
        rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
      have h3x : (2 : ZMod (3 ^ (N + 1))) ^ e * ((inv2Three (N + 1)) ^ e *
          ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
      calc (η : ZMod (3 ^ (N + 1))) *
            ((inv2Three (N + 1)) ^ e * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))
          = ((inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1)))) *
              ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by ring
        _ = 3 * ((inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1)))) * (x.val : ZMod (3 ^ (N + 1))) +
              (inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1))) := by push_cast; ring
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv
  have hcos_br : ∀ (e : ℕ) (x : ZMod (3 ^ N)),
      let z := ((inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1)))).val
      let φ := 2 * Real.pi * (z : ℝ) / (3 ^ (N + 1) : ℝ)
      Real.cos (2 * Real.pi * ((η * (branchEmbThree e N x).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
        Real.cos φ * Real.cos (2 * Real.pi * ((z * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) -
        Real.sin φ * Real.sin (2 * Real.pi * ((z * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) := by
    intro e x
    set z := ((inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1)))).val
    have hm := hbranch_angle e x
    have hpos : 0 < 3 ^ (N + 1) := pow_pos (by decide) (N + 1)
    have hmod_c := cos_angle_mod_eq (3 ^ (N + 1)) (η * (branchEmbThree e N x).val) (3 * z * x.val + z) hpos hm
    have hcastM : ((3 ^ (N + 1) : ℕ) : ℝ) = (3 ^ (N + 1) : ℝ) := by push_cast; rfl
    rw [hcastM] at hmod_c; rw [hmod_c]
    have hadd : 2 * Real.pi * ((3 * z * x.val + z : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ) =
        2 * Real.pi * (z : ℝ) / (3 ^ (N + 1) : ℝ) +
          2 * Real.pi * ((z * x.val : ℕ) : ℝ) / (3 ^ N : ℝ) := by
      push_cast; rw [pow_succ' (3 : ℝ) N]
      have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h3ne]; ring
    rw [hadd, Real.cos_add]
  have hsin_br : ∀ (e : ℕ) (x : ZMod (3 ^ N)),
      let z := ((inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1)))).val
      let φ := 2 * Real.pi * (z : ℝ) / (3 ^ (N + 1) : ℝ)
      Real.sin (2 * Real.pi * ((η * (branchEmbThree e N x).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
        Real.sin φ * Real.cos (2 * Real.pi * ((z * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) +
        Real.cos φ * Real.sin (2 * Real.pi * ((z * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) := by
    intro e x
    set z := ((inv2Three (N + 1)) ^ e * (η : ZMod (3 ^ (N + 1)))).val
    have hm := hbranch_angle e x
    have hpos : 0 < 3 ^ (N + 1) := pow_pos (by decide) (N + 1)
    have hmod_s := sin_angle_mod_eq (3 ^ (N + 1)) (η * (branchEmbThree e N x).val) (3 * z * x.val + z) hpos hm
    have hcastM : ((3 ^ (N + 1) : ℕ) : ℝ) = (3 ^ (N + 1) : ℝ) := by push_cast; rfl
    rw [hcastM] at hmod_s; rw [hmod_s]
    have hadd : 2 * Real.pi * ((3 * z * x.val + z : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ) =
        2 * Real.pi * (z : ℝ) / (3 ^ (N + 1) : ℝ) +
          2 * Real.pi * ((z * x.val : ℕ) : ℝ) / (3 ^ N : ℝ) := by
      push_cast; rw [pow_succ' (3 : ℝ) N]
      have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h3ne]; ring
    rw [hadd, Real.sin_add]
  have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
  constructor
  · unfold fCos fSin
    have hunion : ∑ y : ZMod (3 ^ (N + 1)),
          liftEP3 v_min p N U y * Real.cos (2 * Real.pi * ((η * y.val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
        ∑ y ∈ A0 ∪ A1,
          liftEP3 v_min p N U y * Real.cos (2 * Real.pi * ((η * y.val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy; rw [hzero_out y hy, zero_mul]
    rw [hunion, Finset.sum_union hdisj]
    have hA0 : ∑ y ∈ A0, liftEP3 v_min p N U y *
          Real.cos (2 * Real.pi * ((η * y.val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
        (3 * p) * (Real.cos (2 * Real.pi * ((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
          ∑ x : ZMod (3 ^ N), U x * Real.cos (2 * Real.pi * (((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ)) -
          Real.sin (2 * Real.pi * ((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
          ∑ x : ZMod (3 ^ N), U x * Real.sin (2 * Real.pi * (((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ))) := by
      dsimp only [A0]
      rw [← branchEmbThree_image_eq_act v_min N,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj v_min N h)]
      have hpt : ∀ x : ZMod (3 ^ N),
          liftEP3 v_min p N U (branchEmbThree v_min N x) *
            Real.cos (2 * Real.pi * ((η * (branchEmbThree v_min N x).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
          (3 * p) * (Real.cos (2 * Real.pi * ((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
            (U x * Real.cos (2 * Real.pi * (((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ))) -
            Real.sin (2 * Real.pi * ((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
            (U x * Real.sin (2 * Real.pi * (((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ)))) := fun x => by
        rw [liftEP3_branchEmbThree_a0, hcos_br v_min x]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hA1 : ∑ y ∈ A1, liftEP3 v_min p N U y *
          Real.cos (2 * Real.pi * ((η * y.val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
        (3 * p * (1 - p)) * (Real.cos (2 * Real.pi * ((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
          ∑ x : ZMod (3 ^ N), U x * Real.cos (2 * Real.pi * (((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ)) -
          Real.sin (2 * Real.pi * ((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
          ∑ x : ZMod (3 ^ N), U x * Real.sin (2 * Real.pi * (((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ))) := by
      dsimp only [A1]
      rw [← branchEmbThree_image_eq_act (v_min + 1) N,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj (v_min + 1) N h)]
      have hpt : ∀ x : ZMod (3 ^ N),
          liftEP3 v_min p N U (branchEmbThree (v_min + 1) N x) *
            Real.cos (2 * Real.pi * ((η * (branchEmbThree (v_min + 1) N x).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
          (3 * p * (1 - p)) * (Real.cos (2 * Real.pi * ((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
            (U x * Real.cos (2 * Real.pi * (((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ))) -
            Real.sin (2 * Real.pi * ((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
            (U x * Real.sin (2 * Real.pi * (((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ)))) := fun x => by
        rw [liftEP3_branchEmbThree_a1, hcos_br (v_min + 1) x]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hA0, hA1, pow_succ' (3 : ℝ) N]; field_simp [h3ne]
  · unfold fCos fSin
    have hunion : ∑ y : ZMod (3 ^ (N + 1)),
          liftEP3 v_min p N U y * Real.sin (2 * Real.pi * ((η * y.val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
        ∑ y ∈ A0 ∪ A1,
          liftEP3 v_min p N U y * Real.sin (2 * Real.pi * ((η * y.val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy; rw [hzero_out y hy, zero_mul]
    rw [hunion, Finset.sum_union hdisj]
    have hA0 : ∑ y ∈ A0, liftEP3 v_min p N U y *
          Real.sin (2 * Real.pi * ((η * y.val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
        (3 * p) * (Real.sin (2 * Real.pi * ((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
          ∑ x : ZMod (3 ^ N), U x * Real.cos (2 * Real.pi * (((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ)) +
          Real.cos (2 * Real.pi * ((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
          ∑ x : ZMod (3 ^ N), U x * Real.sin (2 * Real.pi * (((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ))) := by
      dsimp only [A0]
      rw [← branchEmbThree_image_eq_act v_min N,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj v_min N h)]
      have hpt : ∀ x : ZMod (3 ^ N),
          liftEP3 v_min p N U (branchEmbThree v_min N x) *
            Real.sin (2 * Real.pi * ((η * (branchEmbThree v_min N x).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
          (3 * p) * (Real.sin (2 * Real.pi * ((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
            (U x * Real.cos (2 * Real.pi * (((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ))) +
            Real.cos (2 * Real.pi * ((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
            (U x * Real.sin (2 * Real.pi * (((((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ)))) := fun x => by
        rw [liftEP3_branchEmbThree_a0, hsin_br v_min x]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hA1 : ∑ y ∈ A1, liftEP3 v_min p N U y *
          Real.sin (2 * Real.pi * ((η * y.val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
        (3 * p * (1 - p)) * (Real.sin (2 * Real.pi * ((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
          ∑ x : ZMod (3 ^ N), U x * Real.cos (2 * Real.pi * (((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ)) +
          Real.cos (2 * Real.pi * ((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
          ∑ x : ZMod (3 ^ N), U x * Real.sin (2 * Real.pi * (((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ))) := by
      dsimp only [A1]
      rw [← branchEmbThree_image_eq_act (v_min + 1) N,
        Finset.sum_image (fun a _ b _ h => branchEmbThree_inj (v_min + 1) N h)]
      have hpt : ∀ x : ZMod (3 ^ N),
          liftEP3 v_min p N U (branchEmbThree (v_min + 1) N x) *
            Real.sin (2 * Real.pi * ((η * (branchEmbThree (v_min + 1) N x).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) =
          (3 * p * (1 - p)) * (Real.sin (2 * Real.pi * ((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
            (U x * Real.cos (2 * Real.pi * (((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ))) +
            Real.cos (2 * Real.pi * ((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val : ℕ) : ℝ) / (3 ^ (N + 1) : ℝ)) *
            (U x * Real.sin (2 * Real.pi * (((((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val * x.val : ℕ) : ℝ)) / (3 ^ N : ℝ)))) := fun x => by
        rw [liftEP3_branchEmbThree_a1, hsin_br (v_min + 1) x]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hA0, hA1, pow_succ' (3 : ℝ) N]; field_simp [h3ne]

private lemma geom_sum_p_mul_q_pow (p : ℝ) (K : ℕ) :
    ∑ m ∈ Finset.range K, p * (1 - p) ^ m = 1 - (1 - p) ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ (1 - p) K]; ring

private lemma walkOpIter_boxVec_bounds (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (M : ℕ) :
    ∀ r : ℕ,
      (∀ k : ℕ, 0 ≤ walkOpIter p r (boxVec M) k ∧ walkOpIter p r (boxVec M) k ≤ 1) ∧
      (∀ K k : ℕ, r * K ≤ k → k < M → (1 - (1 - p) ^ K) ^ r ≤ walkOpIter p r (boxVec M) k) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  intro r; induction r with
  | zero =>
    constructor
    · intro k; unfold walkOpIter boxVec; split_ifs <;> norm_num
    · intro K k _ hk; unfold walkOpIter boxVec; simp only [hk, ↓reduceIte, pow_zero, le_refl]
  | succ r ih =>
    constructor
    · intro k; unfold walkOpIter walkOp
      constructor
      · exact Finset.sum_nonneg (fun m _ => mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (le_of_lt hq0) m))
          (ih.1 (k - 1 - m)).1)
      · calc ∑ m ∈ Finset.range k, p * q ^ m * walkOpIter p r (boxVec M) (k - 1 - m)
            ≤ ∑ m ∈ Finset.range k, p * q ^ m * 1 :=
              Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (ih.1 (k - 1 - m)).2
                (mul_nonneg (le_of_lt hp0) (pow_nonneg (le_of_lt hq0) m)))
          _ = 1 - q ^ k := by simp only [mul_one]; exact geom_sum_p_mul_q_pow p k
          _ ≤ 1 := by linarith [pow_nonneg (le_of_lt hq0) k]
    · intro K k hk_ge hk_lt
      unfold walkOpIter walkOp
      have hK_le : K ≤ k := by
        have : (r + 1) * K = r * K + K := Nat.succ_mul r K; omega
      have hsub : Finset.range K ⊆ Finset.range k := Finset.range_mono hK_le
      have hdrop : ∑ m ∈ Finset.range K, p * q ^ m * walkOpIter p r (boxVec M) (k - 1 - m) ≤
          ∑ m ∈ Finset.range k, p * q ^ m * walkOpIter p r (boxVec M) (k - 1 - m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ =>
          mul_nonneg (mul_nonneg (le_of_lt hp0) (pow_nonneg (le_of_lt hq0) m)) (ih.1 (k - 1 - m)).1)
      have hlb : (1 - q ^ K) ^ (r + 1) ≤
          ∑ m ∈ Finset.range K, p * q ^ m * walkOpIter p r (boxVec M) (k - 1 - m) := by
        calc (1 - q ^ K) ^ (r + 1)
            = (1 - q ^ K) * (1 - q ^ K) ^ r := by rw [pow_succ']
          _ = (∑ m ∈ Finset.range K, p * q ^ m) * (1 - q ^ K) ^ r := by rw [geom_sum_p_mul_q_pow]
          _ = ∑ m ∈ Finset.range K, p * q ^ m * (1 - q ^ K) ^ r := by rw [Finset.sum_mul]
          _ ≤ ∑ m ∈ Finset.range K, p * q ^ m * walkOpIter p r (boxVec M) (k - 1 - m) := by
              refine Finset.sum_le_sum (fun m hm => ?_)
              have hm_lt : m < K := Finset.mem_range.mp hm
              have hge : r * K ≤ k - 1 - m := by
                have : (r + 1) * K = r * K + K := Nat.succ_mul r K; omega
              have hlt : k - 1 - m < M := by omega
              exact mul_le_mul_of_nonneg_left (ih.2 K (k - 1 - m) hge hlt)
                (mul_nonneg (le_of_lt hp0) (pow_nonneg (le_of_lt hq0) m))
      exact le_trans hlb hdrop

private lemma exists_pow_lt_of_lt_one {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ q ^ K < ε := by
  have h1q : 0 < 1 - q := by linarith
  have hinv_gt : 1 < q⁻¹ := one_lt_inv₀ hq0 |>.mpr hq1
  have hgap : 0 < q⁻¹ - 1 := by linarith
  rcases exists_nat_gt (1 / (ε * (q⁻¹ - 1))) with ⟨N, hN⟩
  refine ⟨max 1 N, le_max_left 1 N, ?_⟩
  set K := max 1 N
  have hbern : 1 + (K : ℝ) * (q⁻¹ - 1) ≤ (q⁻¹) ^ K := by
    have hK_ge : (0 : ℝ) ≤ q⁻¹ - 1 := le_of_lt hgap
    clear hN
    induction K with
    | zero => simp
    | succ n ih =>
      push_cast; rw [pow_succ']
      have h1 : (1 + (n : ℝ) * (q⁻¹ - 1)) * q⁻¹ ≤ q⁻¹ * (q⁻¹) ^ n := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left ih (by positivity)
      have h2 : 1 + ((n : ℝ) + 1) * (q⁻¹ - 1) ≤ (1 + (n : ℝ) * (q⁻¹ - 1)) * q⁻¹ := by
        have hdiff : (1 + (n : ℝ) * (q⁻¹ - 1)) * q⁻¹ - (1 + ((n : ℝ) + 1) * (q⁻¹ - 1)) =
            (n : ℝ) * (q⁻¹ - 1) ^ 2 := by ring
        nlinarith [sq_nonneg (q⁻¹ - 1)]
      linarith
  have hK_geN : (N : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_right 1 N)
  have hprod : 1 < ε * ((K : ℝ) * (q⁻¹ - 1)) := by
    have h1 : 1 / (ε * (q⁻¹ - 1)) < (K : ℝ) := lt_of_lt_of_le hN hK_geN
    have hden : 0 < ε * (q⁻¹ - 1) := mul_pos hε hgap
    have h2 := (div_lt_iff₀ hden).mp h1
    linarith
  have hqK_pos : 0 < q ^ K := pow_pos hq0 K
  have hbig : 1 < ε * (q⁻¹) ^ K := by nlinarith
  rw [inv_pow] at hbig
  have hmul := mul_lt_mul_of_pos_right hbig hqK_pos
  rw [one_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hqK_pos), mul_one] at hmul
  exact hmul

/-- **Theorem 2.1 (`[MH3B]` FORMAL BARRIER `#53` — Exact `r = 0` Fiber Eigenvectors Achieving
`c = ±1` Across ALL `k ≥ 1, p ∈ (0, 1)`, Exact Zero-`ℂ` `liftEP3` Fourier Transfer Law, &
All-`r`, All-`p` `2^k`-Fourier Resonance Eigenmode `λ_low(p) ≡ 1`)**:
1. **Exact `r = 0` Fiber Eigenvectors (`∀ k ≥ 1, ∀ p ∈ (0, 1)`)**:
   With `d_+ = resolventInv3 p (k + 1) (fiberEigPlus k)` and `d_- = resolventInv3 p (k + 1) (fiberEigMinus k)`:
   - BOTH `d_+` and `d_-` lie strictly inside `V_{k+1}` (`S_0`-vanishing AND `avgFiber3 k d_± = 0`);
   - **`blochCorr3 (k + 1) (stepOp3 p (k + 1) d_+) = 1`** AND **`blochCorr3 (k + 1) (stepOp3 p (k + 1) d_-) = -1`**;
   - **`blochCCrit p < 1`** for EVERY `p ∈ (0, 1)`, so `d_+ ∈ V_{k+1}` strictly violates the Bloch
     contraction threshold at EVERY `k ≥ 1` and EVERY `p ∈ (0, 1)`!
2. **Exact Zero-`ℂ` `liftEP3` Fourier Transfer Law (`∀ v_min, N, p, U, η`)**:
   `(fCos, fSin)` at level `N + 1` decomposes exactly onto the two rotated preimage frequencies
   `z_0 = 2^{-v_min} η`, `z_1 = 2^{-(v_min + 1)} η` with weights `p` and `p (1 - p)`;
3. **Exact All-`r`, All-`p` `2^k`-Fourier Resonance Eigenmode `λ_low(p) ≡ 1`**:
   - Exact conservation **`p * (1 + (1 - p)) / (1 - (1 - p) ^ 2) = 1`** (`∀ p ∈ (0, 1)`);
   - For EVERY `r ≥ 1`, EVERY `p ∈ (0, 1)`, and EVERY `ε > 0`, there exists `M ≥ 1` such that
     `1 - ε < (∑ k ∈ Finset.range M, walkOpIter p r (boxVec M) k ^ 2) / (∑ k ∈ Finset.range M, boxVec M k ^ 2) ≤ 1`! -/
theorem formal_barrier_53_exact_fiber_eigenvectors_and_all_r_two_pow_k_resonance_eigenmode :
    (∀ (k : ℕ), 1 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 →
      let dp := resolventInv3 p (k + 1) (fiberEigPlus k)
      let dm := resolventInv3 p (k + 1) (fiberEigMinus k)
      (∀ y : ZMod (3 ^ (k + 1)), y.val % 3 = 0 → dp y = 0 ∧ dm y = 0) ∧
      (∀ x : ZMod (3 ^ k), avgFiber3 k dp x = 0 ∧ avgFiber3 k dm x = 0) ∧
      blochCorr3 (k + 1) (stepOp3 p (k + 1) dp) = 1 ∧
      blochCorr3 (k + 1) (stepOp3 p (k + 1) dm) = -1 ∧
      blochCCrit p < blochCorr3 (k + 1) (stepOp3 p (k + 1) dp)) ∧
    (∀ (v_min N : ℕ) (p : ℝ) (U : ZMod (3 ^ N) → ℝ) (η : ℕ),
      let z0 := ((inv2Three (N + 1)) ^ v_min * (η : ZMod (3 ^ (N + 1)))).val
      let z1 := ((inv2Three (N + 1)) ^ (v_min + 1) * (η : ZMod (3 ^ (N + 1)))).val
      let φ0 := 2 * Real.pi * (z0 : ℝ) / (3 ^ (N + 1) : ℝ)
      let φ1 := 2 * Real.pi * (z1 : ℝ) / (3 ^ (N + 1) : ℝ)
      fCos (N + 1) (liftEP3 v_min p N U) η =
        p * (Real.cos φ0 * fCos N U z0 - Real.sin φ0 * fSin N U z0) +
        p * (1 - p) * (Real.cos φ1 * fCos N U z1 - Real.sin φ1 * fSin N U z1) ∧
      fSin (N + 1) (liftEP3 v_min p N U) η =
        p * (Real.sin φ0 * fCos N U z0 + Real.cos φ0 * fSin N U z0) +
        p * (1 - p) * (Real.sin φ1 * fCos N U z1 + Real.cos φ1 * fSin N U z1)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      p * (1 + (1 - p)) / (1 - (1 - p) ^ 2) = 1 ∧
      ∀ (r : ℕ), 1 ≤ r → ∀ (ε : ℝ), 0 < ε → ∃ M : ℕ, 1 ≤ M ∧
        1 - ε <
          (∑ k ∈ Finset.range M, walkOpIter p r (boxVec M) k ^ 2) /
            (∑ k ∈ Finset.range M, boxVec M k ^ 2) ∧
        (∑ k ∈ Finset.range M, walkOpIter p r (boxVec M) k ^ 2) /
          (∑ k ∈ Finset.range M, boxVec M k ^ 2) ≤ 1) := by
  refine ⟨?_, fun v_min N p U η => liftEP3_fCos_fSin_transfer v_min N p U η, ?_⟩
  · intro k hk p hp0 hp1
    set q := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    have h3k_pos : 0 < 3 ^ k := pow_pos (by decide) k
    have h3s : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    have h3k_mod : 3 ^ k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    set a : ZMod (3 ^ (k + 1)) := ((3 ^ k - 1 : ℕ) : ZMod (3 ^ (k + 1)))
    set b : ZMod (3 ^ (k + 1)) := ((2 * 3 ^ k - 1 : ℕ) : ZMod (3 ^ (k + 1)))
    set c : ZMod (3 ^ (k + 1)) := ((3 ^ (k + 1) - 1 : ℕ) : ZMod (3 ^ (k + 1)))
    have ha_val : a.val = 3 ^ k - 1 := by dsimp only [a]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hb_val : b.val = 2 * 3 ^ k - 1 := by dsimp only [b]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hc_val : c.val = 3 ^ (k + 1) - 1 := by dsimp only [c]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hab : a ≠ b := fun h => by have := congrArg ZMod.val h; omega
    have hac : a ≠ c := fun h => by have := congrArg ZMod.val h; omega
    have hbc : b ≠ c := fun h => by have := congrArg ZMod.val h; omega
    have hs21_a : s21Map3 (k + 1) a = b := by
      unfold s21Map3; apply ZMod.val_injective (3 ^ (k + 1))
      have hL : (2 : ZMod (3 ^ (k + 1))) * a + 1 = ((2 * (3 ^ k - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
        dsimp only [a]; push_cast; rfl
      rw [hL, ZMod.val_natCast, hb_val, show 2 * (3 ^ k - 1) + 1 = 2 * 3 ^ k - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    have hs21_b : s21Map3 (k + 1) b = a := by
      unfold s21Map3; apply ZMod.val_injective (3 ^ (k + 1))
      have hL : (2 : ZMod (3 ^ (k + 1))) * b + 1 = ((2 * (2 * 3 ^ k - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
        dsimp only [b]; push_cast; rfl
      have hnat : 2 * (2 * 3 ^ k - 1) + 1 = (3 ^ k - 1) + 3 ^ (k + 1) := by omega
      rw [hL, hnat, ZMod.val_natCast, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), ha_val]
    have hs21_c : s21Map3 (k + 1) c = c := by
      unfold s21Map3; apply ZMod.val_injective (3 ^ (k + 1))
      have hL : (2 : ZMod (3 ^ (k + 1))) * c + 1 = ((2 * (3 ^ (k + 1) - 1) + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
        dsimp only [c]; push_cast; rfl
      have hnat : 2 * (3 ^ (k + 1) - 1) + 1 = (3 ^ (k + 1) - 1) + 3 ^ (k + 1) := by omega
      rw [hL, hnat, ZMod.val_natCast, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hc_val]
    have hzero_mod : ∀ y : ZMod (3 ^ (k + 1)), y.val % 3 ≠ 2 →
        fiberEigPlus k y = 0 ∧ fiberEigMinus k y = 0 := fun y hy2 => by
      have hn1 : y.val ≠ 3 ^ k - 1 := by omega
      have hn2 : y.val ≠ 2 * 3 ^ k - 1 := by omega
      have hn3 : y.val ≠ 3 ^ (k + 1) - 1 := by omega
      unfold fiberEigPlus fiberEigMinus; simp only [hn1, hn2, hn3, ↓reduceIte, and_self]
    have hs0 : ∀ y : ZMod (3 ^ (k + 1)), y.val % 3 = 0 →
        resolventInv3 p (k + 1) (fiberEigPlus k) y = 0 ∧
        resolventInv3 p (k + 1) (fiberEigMinus k) y = 0 := fun y hy0 => by
      have ht1 : (t4Map3 (k + 1) y).val % 3 ≠ 2 := by rw [t4Map3_mod3 (k + 1) (by omega) y]; omega
      have h1 := hzero_mod y (by omega)
      have h2 := hzero_mod (t4Map3 (k + 1) y) ht1
      unfold resolventInv3; rw [h1.1, h1.2, h2.1, h2.2]; constructor <;> ring
    have havg_G : ∀ x : ZMod (3 ^ k),
        avgFiber3 k (fiberEigPlus k) x = 0 ∧ avgFiber3 k (fiberEigMinus k) x = 0 := by
      intro x
      have hval_j : ∀ j : ℕ, j < 3 →
          (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val = x.val + j * 3 ^ k := fun j hj => by
        have hlt : x.val + j * 3 ^ k < 3 ^ (k + 1) := by
          have hxlt := x.val_lt
          calc x.val + j * 3 ^ k < 3 ^ k + 2 * 3 ^ k := by nlinarith
            _ = 3 ^ (k + 1) := by omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      unfold avgFiber3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      by_cases hx : x.val = 3 ^ k - 1
      · have v0 := hval_j 0 (by decide); have v1 := hval_j 1 (by decide); have v2 := hval_j 2 (by decide)
        unfold fiberEigPlus fiberEigMinus
        rw [v0, v1, v2, hx]
        have e0 : 3 ^ k - 1 + 0 * 3 ^ k = 3 ^ k - 1 := by omega
        have e1 : 3 ^ k - 1 + 1 * 3 ^ k = 2 * 3 ^ k - 1 := by omega
        have e2 : 3 ^ k - 1 + 2 * 3 ^ k = 3 ^ (k + 1) - 1 := by omega
        have n1 : 2 * 3 ^ k - 1 ≠ 3 ^ k - 1 := by omega
        have n2a : 3 ^ (k + 1) - 1 ≠ 3 ^ k - 1 := by omega
        have n2b : 3 ^ (k + 1) - 1 ≠ 2 * 3 ^ k - 1 := by omega
        rw [e0, e1, e2]; simp only [n1, n2a, n2b, ↓reduceIte]; constructor <;> ring
      · have h0_j : ∀ j : ℕ, j < 3 →
            fiberEigPlus k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 0 ∧
            fiberEigMinus k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 0 := fun j hj => by
          have vj := hval_j j hj
          have hlt := x.val_lt
          unfold fiberEigPlus fiberEigMinus; rw [vj]
          have c1 : x.val + j * 3 ^ k ≠ 3 ^ k - 1 := by
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
          have c2 : x.val + j * 3 ^ k ≠ 2 * 3 ^ k - 1 := by
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
          have c3 : x.val + j * 3 ^ k ≠ 3 ^ (k + 1) - 1 := by
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega
          simp only [c1, c2, c3, ↓reduceIte, and_self]
        rw [(h0_j 0 (by decide)).1, (h0_j 1 (by decide)).1, (h0_j 2 (by decide)).1,
          (h0_j 0 (by decide)).2, (h0_j 1 (by decide)).2, (h0_j 2 (by decide)).2]
        constructor <;> ring
    have havg_d : ∀ x : ZMod (3 ^ k),
        avgFiber3 k (resolventInv3 p (k + 1) (fiberEigPlus k)) x = 0 ∧
        avgFiber3 k (resolventInv3 p (k + 1) (fiberEigMinus k)) x = 0 := by
      have hlin : ∀ (G : ZMod (3 ^ (k + 1)) → ℝ) (x : ZMod (3 ^ k)),
          avgFiber3 k (resolventInv3 p (k + 1) G) x =
            avgFiber3 k G x - q ^ 2 * avgFiber3 k G (t4Map3 k x) := fun G x => by
        rw [← avgFiber3_t4Map3 k G x]
        unfold avgFiber3 resolventInv3; dsimp only [q]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      intro x
      rw [hlin (fiberEigPlus k) x, hlin (fiberEigMinus k) x,
        (havg_G x).1, (havg_G (t4Map3 k x)).1, (havg_G x).2, (havg_G (t4Map3 k x)).2]
      constructor <;> ring
    have hstep_eq : ∀ G : ZMod (3 ^ (k + 1)) → ℝ,
        stepOp3 p (k + 1) (resolventInv3 p (k + 1) G) = liftEP3 1 p (k + 1) G := fun G => by
      unfold stepOp3; congr 1; funext x
      exact (resolventP3_unique q hq0 hq1 (k + 1) (resolventInv3 p (k + 1) G) G (fun _ => rfl) x).symm
    -- Exact sums on {a, b, c}
    have hsum_abc : ∀ g : ZMod (3 ^ (k + 1)) → ℝ,
        (∀ x : ZMod (3 ^ (k + 1)), x ≠ a → x ≠ b → x ≠ c → g x = 0) →
        ∑ x : ZMod (3 ^ (k + 1)), g x = g a + g b + g c := by
      intro g hg
      have hsub : ∑ x : ZMod (3 ^ (k + 1)), g x = ∑ x ∈ ({a, b, c} : Finset (ZMod (3 ^ (k + 1)))), g x := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact hg x hx.1 hx.2.1 hx.2.2
      rw [hsub, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]; ring
    have hGp_vals : fiberEigPlus k a = 1 ∧ fiberEigPlus k b = 1 ∧ fiberEigPlus k c = -2 := by
      unfold fiberEigPlus; rw [ha_val, hb_val, hc_val]
      have n1 : 2 * 3 ^ k - 1 ≠ 3 ^ k - 1 := by omega
      have n2a : 3 ^ (k + 1) - 1 ≠ 3 ^ k - 1 := by omega
      have n2b : 3 ^ (k + 1) - 1 ≠ 2 * 3 ^ k - 1 := by omega
      simp only [n1, n2a, n2b, ↓reduceIte, and_self]
    have hGm_vals : fiberEigMinus k a = 1 ∧ fiberEigMinus k b = -1 ∧ fiberEigMinus k c = 0 := by
      unfold fiberEigMinus; rw [ha_val, hb_val, hc_val]
      have n1 : 2 * 3 ^ k - 1 ≠ 3 ^ k - 1 := by omega
      have n2a : 3 ^ (k + 1) - 1 ≠ 3 ^ k - 1 := by omega
      have n2b : 3 ^ (k + 1) - 1 ≠ 2 * 3 ^ k - 1 := by omega
      simp only [n1, n2a, n2b, ↓reduceIte, and_self]
    have hout : ∀ x : ZMod (3 ^ (k + 1)), x ≠ a → x ≠ b → x ≠ c →
        fiberEigPlus k x = 0 ∧ fiberEigMinus k x = 0 := fun x hxa hxb hxc => by
      have va : x.val ≠ 3 ^ k - 1 := fun h => hxa (ZMod.val_injective _ (by rw [h, ha_val]))
      have vb : x.val ≠ 2 * 3 ^ k - 1 := fun h => hxb (ZMod.val_injective _ (by rw [h, hb_val]))
      have vc : x.val ≠ 3 ^ (k + 1) - 1 := fun h => hxc (ZMod.val_injective _ (by rw [h, hc_val]))
      unfold fiberEigPlus fiberEigMinus; simp only [va, vb, vc, ↓reduceIte, and_self]
    have hGp_sq : meanSq3 (k + 1) (fiberEigPlus k) = ((3 ^ (k + 1) : ℝ)⁻¹) * 6 := by
      unfold meanSq3
      rw [hsum_abc _ (fun x h1 h2 h3 => by rw [(hout x h1 h2 h3).1]; ring),
        hGp_vals.1, hGp_vals.2.1, hGp_vals.2.2]; norm_num
    have hGp_corr : s21Corr3 (k + 1) (fiberEigPlus k) = ((3 ^ (k + 1) : ℝ)⁻¹) * 6 := by
      unfold s21Corr3
      rw [hsum_abc _ (fun x h1 h2 h3 => by rw [(hout x h1 h2 h3).1, zero_mul]),
        hs21_a, hs21_b, hs21_c, hGp_vals.1, hGp_vals.2.1, hGp_vals.2.2]; norm_num
    have hGm_sq : meanSq3 (k + 1) (fiberEigMinus k) = ((3 ^ (k + 1) : ℝ)⁻¹) * 2 := by
      unfold meanSq3
      rw [hsum_abc _ (fun x h1 h2 h3 => by rw [(hout x h1 h2 h3).2]; ring),
        hGm_vals.1, hGm_vals.2.1, hGm_vals.2.2]; norm_num
    have hGm_corr : s21Corr3 (k + 1) (fiberEigMinus k) = ((3 ^ (k + 1) : ℝ)⁻¹) * (-2) := by
      unfold s21Corr3
      rw [hsum_abc _ (fun x h1 h2 h3 => by rw [(hout x h1 h2 h3).2, zero_mul]),
        hs21_a, hs21_b, hs21_c, hGm_vals.1, hGm_vals.2.1, hGm_vals.2.2]; norm_num
    have hbloch1 := exact_one_line_bloch_duality_contraction_factor_and_dual_walk_renewal_identity.1
    have hcp : blochCorr3 (k + 1) (stepOp3 p (k + 1) (resolventInv3 p (k + 1) (fiberEigPlus k))) = 1 := by
      rw [hstep_eq (fiberEigPlus k),
        ((hbloch1 (k + 1) p hp0 hp1 (fiberEigPlus k)).2.2.2.2.2.2 (by rw [hGp_sq]; positivity)).1,
        hGp_corr, hGp_sq]
      exact div_self (by positivity)
    have hcm : blochCorr3 (k + 1) (stepOp3 p (k + 1) (resolventInv3 p (k + 1) (fiberEigMinus k))) = -1 := by
      rw [hstep_eq (fiberEigMinus k),
        ((hbloch1 (k + 1) p hp0 hp1 (fiberEigMinus k)).2.2.2.2.2.2 (by rw [hGm_sq]; positivity)).1,
        hGm_corr, hGm_sq]
      have hne : ((3 ^ (k + 1) : ℝ)⁻¹) * 2 ≠ 0 := by positivity
      field_simp [hne]
    exact ⟨hs0, havg_d, hcp, hcm, by rw [hcp]; exact blochCCrit_lt_one p hp0 hp1⟩
  · intro p hp0 hp1
    have hlam : p * (1 + (1 - p)) / (1 - (1 - p) ^ 2) = 1 := by
      have hne : 1 - (1 - p) ^ 2 ≠ 0 := by nlinarith
      field_simp [hne]; ring
    refine ⟨hlam, fun r hr ε hε => ?_⟩
    set q := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    have hδ : 0 < min (1 / 2) (ε / (4 * (r : ℝ))) := lt_min (by norm_num) (by positivity)
    rcases exists_pow_lt_of_lt_one hq0 hq1 hδ with ⟨K, hK1, hqK_lt⟩
    have hqK_le1 : q ^ K < 1 / 2 := lt_of_lt_of_le hqK_lt (min_le_left _ _)
    have hqK_le2 : q ^ K < ε / (4 * (r : ℝ)) := lt_of_lt_of_le hqK_lt (min_le_right _ _)
    have hpow_lb : 1 - ε / 2 < (1 - q ^ K) ^ (2 * r) := by
      have hbern : ∀ n : ℕ, 1 - (n : ℝ) * q ^ K ≤ (1 - q ^ K) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          push_cast; rw [pow_succ']
          have hnn : 0 ≤ 1 - q ^ K := by linarith
          have h1 : (1 - q ^ K) * (1 - (n : ℝ) * q ^ K) ≤ (1 - q ^ K) * (1 - q ^ K) ^ n :=
            mul_le_mul_of_nonneg_left ih hnn
          have h2 : 1 - ((n : ℝ) + 1) * q ^ K ≤ (1 - q ^ K) * (1 - (n : ℝ) * q ^ K) := by
            have hd : (1 - q ^ K) * (1 - (n : ℝ) * q ^ K) - (1 - ((n : ℝ) + 1) * q ^ K) =
                (n : ℝ) * (q ^ K) ^ 2 := by ring
            nlinarith [sq_nonneg (q ^ K)]
          linarith
      have h2r := hbern (2 * r)
      have hmul : (2 * r : ℕ) * q ^ K < ε / 2 := by
        push_cast
        have h1 : q ^ K * (4 * (r : ℝ)) < ε := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ))).mp hqK_le2
        linarith
      linarith
    rcases exists_nat_gt (2 * ((r * K : ℕ) : ℝ) / ε) with ⟨M0, hM0⟩
    set M := max (r * K + 1) M0
    have hM1 : 1 ≤ M := by have := le_max_left (r * K + 1) M0; omega
    have hM_ge : r * K ≤ M := by have := le_max_left (r * K + 1) M0; omega
    have hM_gt : 2 * ((r * K : ℕ) : ℝ) / ε < (M : ℝ) :=
      lt_of_lt_of_le hM0 (Nat.cast_le.mpr (le_max_right _ _))
    have hbox_sum : ∑ k ∈ Finset.range M, boxVec M k ^ 2 = (M : ℝ) := by
      have hpt : ∀ k ∈ Finset.range M, boxVec M k ^ 2 = 1 := fun k hk => by
        unfold boxVec; simp only [Finset.mem_range.mp hk, ↓reduceIte]; norm_num
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hbound := walkOpIter_boxVec_bounds p hp0 hp1 M r
    have hub : (∑ k ∈ Finset.range M, walkOpIter p r (boxVec M) k ^ 2) /
        (∑ k ∈ Finset.range M, boxVec M k ^ 2) ≤ 1 := by
      rw [hbox_sum, div_le_one hM_pos]
      calc ∑ k ∈ Finset.range M, walkOpIter p r (boxVec M) k ^ 2
          ≤ ∑ _k ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum (fun k _ => by
            have h0 := (hbound.1 k).1; have h1 := (hbound.1 k).2; nlinarith)
        _ = (M : ℝ) := by simp [Finset.sum_const, Finset.card_range]
    have hlb : 1 - ε < (∑ k ∈ Finset.range M, walkOpIter p r (boxVec M) k ^ 2) /
        (∑ k ∈ Finset.range M, boxVec M k ^ 2) := by
      rw [hbox_sum, lt_div_iff₀ hM_pos]
      have hsub : Finset.Ico (r * K) M ⊆ Finset.range M := fun k hk =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hsum_ge : ((M - r * K : ℕ) : ℝ) * (1 - q ^ K) ^ (2 * r) ≤
          ∑ k ∈ Finset.range M, walkOpIter p r (boxVec M) k ^ 2 := by
        calc ((M - r * K : ℕ) : ℝ) * (1 - q ^ K) ^ (2 * r)
            = ∑ _k ∈ Finset.Ico (r * K) M, (1 - q ^ K) ^ (2 * r) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.Ico (r * K) M, walkOpIter p r (boxVec M) k ^ 2 := by
                refine Finset.sum_le_sum (fun k hk => ?_)
                have h1 := hbound.2 K k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
                have hnn : 0 ≤ (1 - q ^ K) ^ r := pow_nonneg (by linarith) r
                have hsq : ((1 - q ^ K) ^ r) ^ 2 ≤ walkOpIter p r (boxVec M) k ^ 2 := by nlinarith
                rwa [← pow_mul, mul_comm r 2] at hsq
          _ ≤ ∑ k ∈ Finset.range M, walkOpIter p r (boxVec M) k ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      have hsub_cast : ((M - r * K : ℕ) : ℝ) = (M : ℝ) - ((r * K : ℕ) : ℝ) := Nat.cast_sub hM_ge
      have hfrac : ((r * K : ℕ) : ℝ) < (ε / 2) * (M : ℝ) := by
        have h1 := (div_lt_iff₀ hε).mp hM_gt; linarith
      have hpow_le1 : (1 - q ^ K) ^ (2 * r) ≤ 1 := pow_le_one₀ (by linarith) (by linarith [pow_pos hq0 K])
      have hpow_nn : 0 ≤ (1 - q ^ K) ^ (2 * r) := pow_nonneg (by linarith) _
      rw [hsub_cast] at hsum_ge
      nlinarith
    exact ⟨M, hM1, hlb, hub⟩


/-!
## Section 3: Formal Barrier `#54` (`[MI3A]`) — Exhaustive All-Weight Fourier No-Go Dichotomy on `V_L`
## (Unbounded `θ^{-α}` / `(1 + |ξ|)^{-α}` Nyquist-Spike `3^{+α L / 2}` & `3^{+α L}` Blow-Up vs
## Capped `min(θ^{-α}, C)` `√C` Blow-Up & Arbitrary Bounded Weight `C`-Equivalence Obstruction)
-/

/-- Explicit `V_N` Nyquist-folding spike `1_{S_1 ∪ S_2}(x) · cos(2 π ξ_* x / 3^N)` at `ξ_* = (3^N + 1)/2`. -/
noncomputable def nyqSpike (N : ℕ) (x : ZMod (3 ^ N)) : ℝ :=
  (if x.val % 3 = 0 then 0 else 1) *
    Real.cos (2 * Real.pi * (((inv2Three N).val * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))

/-- Scale-normalized unbounded Fourier weight `w(θ) = (|ξ|_N / 3^N)^{-α}` (`0` at `ξ ≡ 0`). -/
noncomputable def wTheta (N : ℕ) (α : ℝ) (ξ : ℕ) : ℝ :=
  if ξ % 3 ^ N = 0 then 0 else ((circDist3 N ξ : ℝ) / (3 ^ N : ℝ)) ^ (-α)

/-- `L`-independent unbounded Fourier weight `w(ξ) = (1 + |ξ|_N)^{-α}` (`0` at `ξ ≡ 0`). -/
noncomputable def wInt (N : ℕ) (α : ℝ) (ξ : ℕ) : ℝ :=
  if ξ % 3 ^ N = 0 then 0 else (1 + (circDist3 N ξ : ℝ)) ^ (-α)

/-- Capped scale-normalized Fourier weight `w_C(θ) = min((|ξ|_N / 3^N)^{-α}, C)` (`0` at `ξ ≡ 0`). -/
noncomputable def wCap (N : ℕ) (α C : ℝ) (ξ : ℕ) : ℝ :=
  if ξ % 3 ^ N = 0 then 0 else min (((circDist3 N ξ : ℝ) / (3 ^ N : ℝ)) ^ (-α)) C

/-- Weighted Fourier `L^2` squared norm `∑_{ξ < 3^N} w(ξ) |f̂(ξ)|^2`. -/
noncomputable def fourierL2SqW (N : ℕ) (w : ℕ → ℝ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ∑ ξ ∈ Finset.range (3 ^ N), w ξ * fMagSq N f ξ

/-- Weighted Fourier `ℓ^1` norm `∑_{ξ < 3^N} w(ξ) |f̂(ξ)|`. -/
noncomputable def fourierL1W (N : ℕ) (w : ℕ → ℝ) (f : ZMod (3 ^ N) → ℝ) : ℝ :=
  ∑ ξ ∈ Finset.range (3 ^ N), w ξ * Real.sqrt (fMagSq N f ξ)

private lemma two_pow_add_one_lt_three_pow_succ (m : ℕ) : 2 ^ m + 1 < 3 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ' 2 m, pow_succ' 3 (m + 1)]; omega

private lemma four_pow_lt_three_pow_two_mul (t : ℕ) (ht : 1 ≤ t) : 4 ^ t < 3 ^ (2 * t) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ' 4 (m + 1), show 2 * (m + 1 + 1) = (2 * (m + 1)) + 2 by omega, pow_add 3]
    have : 3 ^ 2 = 9 := by decide
    rw [this]; omega

private lemma inv2Three_val_eq (N : ℕ) (hN : 1 ≤ N) :
    (inv2Three N).val = (3 ^ N + 1) / 2 := by
  unfold inv2Three
  have hge : 3 ≤ 3 ^ N := by
    have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN; simpa only [pow_one] using this
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  have h1 : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h1, Real.cos_add_pi, Real.cos_pi_div_three]

private lemma indicator_unit_eq_cos (x : ℕ) :
    (if x % 3 = 0 then (0 : ℝ) else 1) = (2 / 3 : ℝ) * (1 - Real.cos (2 * Real.pi * (x : ℝ) / 3)) := by
  have hm := cos_angle_mod_eq 3 x (x % 3) (by decide) (by rw [Nat.mod_mod])
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3] at hm; rw [hm]
  have hcas : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hcas with h0 | h1 | h2
  · rw [h0]; norm_num
  · rw [h1]; norm_num; rw [cos_two_pi_div_three]; norm_num
  · rw [h2]; norm_num
    have h4 : 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 := by ring
    rw [h4, cos_four_pi_div_three]; norm_num

private lemma avgFiber3_nyqSpike_succ (m : ℕ) (hm : 1 ≤ m) (x : ZMod (3 ^ m)) :
    avgFiber3 m (nyqSpike (m + 1)) x = 0 := by
  set ξs := (inv2Three (m + 1)).val
  have hodd := three_pow_odd (m + 1)
  have hξs : ξs = (3 ^ (m + 1) + 1) / 2 := inv2Three_val_eq (m + 1) (by omega)
  have h2ξs : 2 * ξs = 3 ^ (m + 1) + 1 := by omega
  have h3s_mod : 3 ^ (m + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  have hξs_mod : ξs % 3 = 2 := by omega
  have h3m_mod : 3 ^ m % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  have hmod_y : ∀ j : ℕ, (((x.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 = x.val % 3 := fun j => by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)),
      Nat.add_mod, Nat.mul_mod, h3m_mod]; simp
  unfold avgFiber3
  have hpt : ∀ j ∈ Finset.range 3,
      nyqSpike (m + 1) (((x.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
        (if x.val % 3 = 0 then (0 : ℝ) else 1) *
          Real.cos (2 * Real.pi * ((ξs * x.val : ℕ) : ℝ) / (3 ^ (m + 1) : ℝ) +
            2 * Real.pi * ((j : ℝ) * (ξs : ℝ)) / 3) := by
    intro j _
    unfold nyqSpike; rw [hmod_y j]; congr 1
    have hmod_ang : (ξs * (((x.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))).val) % 3 ^ (m + 1) =
        (ξs * (x.val + j * 3 ^ m)) % 3 ^ (m + 1) := by
      rw [ZMod.val_natCast, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hcos := cos_angle_mod_eq (3 ^ (m + 1)) _ _ (pow_pos (by decide) (m + 1)) hmod_ang
    have hcast : ((3 ^ (m + 1) : ℕ) : ℝ) = (3 ^ (m + 1) : ℝ) := by push_cast; rfl
    rw [hcast] at hcos; dsimp only [ξs] at hcos ⊢; rw [hcos]
    congr 1; push_cast; rw [pow_succ' (3 : ℝ) m]
    have hne : (3 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hne]
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  have hnd : ¬ ((3 : ℕ) : ℤ) ∣ (ξs : ℤ) := by intro h; have : 3 ∣ ξs := Int.ofNat_dvd.mp h; omega
  have hdir := sum_cos_shift_dirichlet 3 (by decide) (ξs : ℤ) hnd
    (2 * Real.pi * ((ξs * x.val : ℕ) : ℝ) / (3 ^ (m + 1) : ℝ))
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3] at hdir; simp only [Int.cast_natCast] at hdir
  rw [hdir, mul_zero, mul_zero]

private lemma sum_cos_mul_cos_zmod (M a b : ℕ) [NeZero M] (hM : 0 < M) :
    ∑ x : ZMod M,
      Real.cos (2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ)) *
      Real.cos (2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ)) =
    ((M : ℝ) / 2) * ((if a % M = b % M then (1 : ℝ) else 0) +
      (if (a + b) % M = 0 then (1 : ℝ) else 0)) := by
  have hpt : ∀ x : ZMod M,
      Real.cos (2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ)) *
      Real.cos (2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ)) =
      (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * ((x.val : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ)) / (M : ℝ)) +
        Real.cos (2 * Real.pi * ((x.val : ℝ) * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ)) / (M : ℝ))) := fun x => by
    have h1 := Real.cos_sub (2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ))
      (2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ))
    have h2 := Real.cos_add (2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ))
      (2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ))
    have e1 : 2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ) -
        2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ) =
        2 * Real.pi * ((x.val : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ)) / (M : ℝ) := by push_cast; ring
    have e2 : 2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ) +
        2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ) =
        2 * Real.pi * ((x.val : ℝ) * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ)) / (M : ℝ) := by push_cast; ring
    rw [e1] at h1; rw [e2] at h2; linarith
  rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum_val : ∀ g : ℕ → ℝ, ∑ x : ZMod M, g x.val = ∑ k ∈ Finset.range M, g k := fun g => by
    have hbij : Function.Bijective (fun k : Fin M => (k.val : ZMod M)) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨fun u v huv => Fin.ext ?_, by simp [ZMod.card]⟩
      have hv := congrArg ZMod.val huv
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] at hv
      exact hv
    rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl), Fin.sum_univ_eq_sum_range (fun k => g (k : ZMod M).val)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
  have hsub_sum : ∑ x : ZMod M,
        Real.cos (2 * Real.pi * ((x.val : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ)) / (M : ℝ)) =
      (M : ℝ) * (if a % M = b % M then (1 : ℝ) else 0) := by
    rw [hsum_val (fun k => Real.cos (2 * Real.pi * ((k : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ)) / (M : ℝ)))]
    by_cases h : a % M = b % M
    · simp only [h, ↓reduceIte, mul_one]
      have hdvd : (M : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
        have ha : (M : ℤ) * ((a / M : ℕ) : ℤ) + ((a % M : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast Nat.div_add_mod a M
        have hb : (M : ℤ) * ((b / M : ℕ) : ℤ) + ((b % M : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast Nat.div_add_mod b M
        have hm : ((a % M : ℕ) : ℤ) = ((b % M : ℕ) : ℤ) := by exact_mod_cast h
        refine ⟨((a / M : ℕ) : ℤ) - ((b / M : ℕ) : ℤ), ?_⟩; nlinarith
      rcases hdvd with ⟨q, hq⟩
      have h1 : ∀ k ∈ Finset.range M,
          Real.cos (2 * Real.pi * ((k : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ)) / (M : ℝ)) = 1 := fun k _ => by
        have hqR : (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) = (M : ℝ) * (q : ℝ) := by exact_mod_cast hq
        have hMne : (M : ℝ) ≠ 0 := by positivity
        have hang : 2 * Real.pi * ((k : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ)) / (M : ℝ) =
            0 + (((k : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hqR]; push_cast; field_simp [hMne]; ring
        rw [hang, cos_two_pi_int_mul_add, Real.cos_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · simp only [h, ↓reduceIte, mul_zero]
      have hnd : ¬ (M : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
        rintro ⟨q, hq⟩; apply h
        have ha : (M : ℤ) * ((a / M : ℕ) : ℤ) + ((a % M : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast Nat.div_add_mod a M
        have hb : (M : ℤ) * ((b / M : ℕ) : ℤ) + ((b % M : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast Nat.div_add_mod b M
        have ham : ((a % M : ℕ) : ℤ) < (M : ℤ) := by exact_mod_cast Nat.mod_lt a hM
        have hbm : ((b % M : ℕ) : ℤ) < (M : ℤ) := by exact_mod_cast Nat.mod_lt b hM
        have hk0 : q - ((a / M : ℕ) : ℤ) + ((b / M : ℕ) : ℤ) = 0 := by nlinarith
        have hmeq : ((a % M : ℕ) : ℤ) = ((b % M : ℕ) : ℤ) := by nlinarith
        exact_mod_cast hmeq
      have hdir := sum_cos_shift_dirichlet M hM ((a : ℤ) - (b : ℤ)) hnd 0
      simpa only [zero_add] using hdir
  have hadd_sum : ∑ x : ZMod M,
        Real.cos (2 * Real.pi * ((x.val : ℝ) * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ)) / (M : ℝ)) =
      (M : ℝ) * (if (a + b) % M = 0 then (1 : ℝ) else 0) := by
    rw [hsum_val (fun k => Real.cos (2 * Real.pi * ((k : ℝ) * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ)) / (M : ℝ)))]
    by_cases h : (a + b) % M = 0
    · simp only [h, ↓reduceIte, mul_one]
      have hdvd : (M : ℤ) ∣ ((a : ℤ) + (b : ℤ)) := by
        have hab := Nat.dvd_of_mod_eq_zero h
        rcases hab with ⟨q, hq⟩; refine ⟨(q : ℤ), ?_⟩; omega
      rcases hdvd with ⟨q, hq⟩
      have h1 : ∀ k ∈ Finset.range M,
          Real.cos (2 * Real.pi * ((k : ℝ) * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ)) / (M : ℝ)) = 1 := fun k _ => by
        have hqR : (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) = (M : ℝ) * (q : ℝ) := by exact_mod_cast hq
        have hMne : (M : ℝ) ≠ 0 := by positivity
        have hang : 2 * Real.pi * ((k : ℝ) * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ)) / (M : ℝ) =
            0 + (((k : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hqR]; push_cast; field_simp [hMne]; ring
        rw [hang, cos_two_pi_int_mul_add, Real.cos_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · simp only [h, ↓reduceIte, mul_zero]
      have hnd : ¬ (M : ℤ) ∣ ((a : ℤ) + (b : ℤ)) := by
        rintro ⟨q, hq⟩; apply h
        have hq_nn : 0 ≤ q := by nlinarith
        rcases Int.eq_ofNat_of_zero_le hq_nn with ⟨qn, rfl⟩
        have hnat : a + b = M * qn := by exact_mod_cast hq
        rw [hnat, Nat.mul_mod_right]
      have hdir := sum_cos_shift_dirichlet M hM ((a : ℤ) + (b : ℤ)) hnd 0
      simpa only [zero_add] using hdir
  rw [hsub_sum, hadd_sum]; ring

private lemma sum_cos_mul_sin_zmod (M a b : ℕ) [NeZero M] (hM : 0 < M) :
    ∑ x : ZMod M,
      Real.cos (2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ)) *
      Real.sin (2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ)) = 0 := by
  have hpt : ∀ x : ZMod M,
      Real.cos (2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ)) *
      Real.sin (2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ)) =
      (1 / 2 : ℝ) * (Real.sin (2 * Real.pi * ((x.val : ℝ) * (((b : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (M : ℝ)) +
        Real.sin (2 * Real.pi * ((x.val : ℝ) * (((b : ℤ) - (a : ℤ) : ℤ) : ℝ)) / (M : ℝ))) := fun x => by
    have h1 := Real.sin_add (2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ))
      (2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ))
    have h2 := Real.sin_sub (2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ))
      (2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ))
    have e1 : 2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ) +
        2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ) =
        2 * Real.pi * ((x.val : ℝ) * (((b : ℤ) + (a : ℤ) : ℤ) : ℝ)) / (M : ℝ) := by push_cast; ring
    have e2 : 2 * Real.pi * ((b * x.val : ℕ) : ℝ) / (M : ℝ) -
        2 * Real.pi * ((a * x.val : ℕ) : ℝ) / (M : ℝ) =
        2 * Real.pi * ((x.val : ℝ) * (((b : ℤ) - (a : ℤ) : ℤ) : ℝ)) / (M : ℝ) := by push_cast; ring
    rw [e1] at h1; rw [e2] at h2; linarith
  have hsum_sin0 : ∀ d : ℤ, ∑ x : ZMod M,
      Real.sin (2 * Real.pi * ((x.val : ℝ) * (d : ℝ)) / (M : ℝ)) = 0 := fun d => by
    have hbij : Function.Bijective (fun k : Fin M => (k.val : ZMod M)) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨fun u v huv => Fin.ext ?_, by simp [ZMod.card]⟩
      have hv := congrArg ZMod.val huv
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] at hv
      exact hv
    rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl),
      Fin.sum_univ_eq_sum_range (fun k => Real.sin (2 * Real.pi * (((k : ZMod M).val : ℝ) * (d : ℝ)) / (M : ℝ)))]
    have hcongr : ∑ k ∈ Finset.range M,
          Real.sin (2 * Real.pi * (((k : ZMod M).val : ℝ) * (d : ℝ)) / (M : ℝ)) =
        ∑ k ∈ Finset.range M, Real.sin (2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ)) :=
      Finset.sum_congr rfl (fun k hk => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)])
    rw [hcongr]
    by_cases hd : (M : ℤ) ∣ d
    · rcases hd with ⟨q, hq⟩
      apply Finset.sum_eq_zero; intro k _
      have hqR : (d : ℝ) = (M : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hMne : (M : ℝ) ≠ 0 := by positivity
      have hang : 2 * Real.pi * ((k : ℝ) * (d : ℝ)) / (M : ℝ) =
          0 + (((k : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hqR]; push_cast; field_simp [hMne]; ring
      rw [hang, sin_two_pi_int_mul_add, Real.sin_zero]
    · have hdir := sum_sin_shift_dirichlet M hM d hd 0
      simpa only [zero_add] using hdir
  rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_add_distrib,
    hsum_sin0, hsum_sin0]; ring

private lemma nyqSpike_fourier_anatomy (N : ℕ) (hN : 2 ≤ N) :
    let ξs := (inv2Three N).val
    (∀ ξ : ℕ, fSin N (nyqSpike N) ξ = 0) ∧
    (fCos N (nyqSpike N) ξs = 1 / 3) ∧
    (∀ ξ : ℕ, ξ % 3 ^ (N - 1) ≠ ξs % 3 ^ (N - 1) → (ξ + ξs) % 3 ^ (N - 1) ≠ 0 →
      fCos N (nyqSpike N) ξ = 0 ∧ fMagSq N (nyqSpike N) ξ = 0) ∧
    (∀ ξ : ℕ, fMagSq N (nyqSpike N) ξ ≠ 0 → 3 ^ N ≤ 9 * circDist3 N ξ) := by
  set M := 3 ^ N
  set Mp := 3 ^ (N - 1)
  have hM_eq : M = 3 * Mp := by
    dsimp only [M, Mp]; conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ' 3 (N - 1)]
  have hMp_ge : 3 ≤ Mp := by
    dsimp only [Mp]; have : 3 ^ 1 ≤ 3 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa only [pow_one] using this
  have hM_pos : 0 < M := pow_pos (by decide) N
  set ξs := (inv2Three N).val
  have hξs_eq : ξs = (M + 1) / 2 := inv2Three_val_eq N (by omega)
  have hodd := three_pow_odd N
  have h2ξs : 2 * ξs = M + 1 := by dsimp only [M] at hξs_eq ⊢; omega
  have hξs_ge_Mp : Mp ≤ ξs := by omega
  -- Exact decomposition of nyqSpike N into 3 cosines: ξs, ξs + Mp, ξs - Mp
  have hdecomp : ∀ x : ZMod M, nyqSpike N x =
      (2 / 3 : ℝ) * Real.cos (2 * Real.pi * ((ξs * x.val : ℕ) : ℝ) / (M : ℝ)) -
      (1 / 3 : ℝ) * Real.cos (2 * Real.pi * (((ξs + Mp) * x.val : ℕ) : ℝ) / (M : ℝ)) -
      (1 / 3 : ℝ) * Real.cos (2 * Real.pi * (((ξs - Mp) * x.val : ℕ) : ℝ) / (M : ℝ)) := by
    intro x; unfold nyqSpike; rw [indicator_unit_eq_cos x.val]
    have hMcast : ((3 ^ N : ℝ)) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    rw [hMcast]
    have hMpR : (M : ℝ) = 3 * (Mp : ℝ) := by exact_mod_cast hM_eq
    have hne_M : (M : ℝ) ≠ 0 := by positivity
    have hne_Mp : (Mp : ℝ) ≠ 0 := by positivity
    have h1 := Real.cos_add (2 * Real.pi * ((ξs * x.val : ℕ) : ℝ) / (M : ℝ))
      (2 * Real.pi * (x.val : ℝ) / 3)
    have h2 := Real.cos_sub (2 * Real.pi * ((ξs * x.val : ℕ) : ℝ) / (M : ℝ))
      (2 * Real.pi * (x.val : ℝ) / 3)
    have e1 : 2 * Real.pi * ((ξs * x.val : ℕ) : ℝ) / (M : ℝ) + 2 * Real.pi * (x.val : ℝ) / 3 =
        2 * Real.pi * (((ξs + Mp) * x.val : ℕ) : ℝ) / (M : ℝ) := by
      push_cast; rw [hMpR]; field_simp [hne_Mp]
    have e2 : 2 * Real.pi * ((ξs * x.val : ℕ) : ℝ) / (M : ℝ) - 2 * Real.pi * (x.val : ℝ) / 3 =
        2 * Real.pi * (((ξs - Mp) * x.val : ℕ) : ℝ) / (M : ℝ) := by
      push_cast [Nat.cast_sub hξs_ge_Mp]; rw [hMpR]; field_simp [hne_Mp]
    rw [e1] at h1; rw [e2] at h2; dsimp only [ξs]; linarith
  have hfSin0 : ∀ ξ : ℕ, fSin N (nyqSpike N) ξ = 0 := fun ξ => by
    unfold fSin
    have hMcast : ((3 ^ N : ℝ)) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    have hpt : ∀ x : ZMod M, nyqSpike N x * Real.sin (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ)) =
        (2 / 3 : ℝ) * (Real.cos (2 * Real.pi * ((ξs * x.val : ℕ) : ℝ) / (M : ℝ)) *
          Real.sin (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ))) -
        (1 / 3 : ℝ) * (Real.cos (2 * Real.pi * (((ξs + Mp) * x.val : ℕ) : ℝ) / (M : ℝ)) *
          Real.sin (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ))) -
        (1 / 3 : ℝ) * (Real.cos (2 * Real.pi * (((ξs - Mp) * x.val : ℕ) : ℝ) / (M : ℝ)) *
          Real.sin (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ))) := fun x => by
      rw [hdecomp x]; ring
    rw [hMcast, Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_cos_mul_sin_zmod M ξs ξ hM_pos, sum_cos_mul_sin_zmod M (ξs + Mp) ξ hM_pos,
      sum_cos_mul_sin_zmod M (ξs - Mp) ξ hM_pos]
    ring
  have hfCos_form : ∀ ξ : ℕ, fCos N (nyqSpike N) ξ =
      (1 / 3 : ℝ) * ((if ξs % M = ξ % M then (1 : ℝ) else 0) + (if (ξs + ξ) % M = 0 then (1 : ℝ) else 0)) -
      (1 / 6 : ℝ) * ((if (ξs + Mp) % M = ξ % M then (1 : ℝ) else 0) + (if (ξs + Mp + ξ) % M = 0 then (1 : ℝ) else 0)) -
      (1 / 6 : ℝ) * ((if (ξs - Mp) % M = ξ % M then (1 : ℝ) else 0) + (if (ξs - Mp + ξ) % M = 0 then (1 : ℝ) else 0)) := by
    intro ξ; unfold fCos
    have hMcast : ((3 ^ N : ℝ)) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    have hpt : ∀ x : ZMod M, nyqSpike N x * Real.cos (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ)) =
        (2 / 3 : ℝ) * (Real.cos (2 * Real.pi * ((ξs * x.val : ℕ) : ℝ) / (M : ℝ)) *
          Real.cos (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ))) -
        (1 / 3 : ℝ) * (Real.cos (2 * Real.pi * (((ξs + Mp) * x.val : ℕ) : ℝ) / (M : ℝ)) *
          Real.cos (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ))) -
        (1 / 3 : ℝ) * (Real.cos (2 * Real.pi * (((ξs - Mp) * x.val : ℕ) : ℝ) / (M : ℝ)) *
          Real.cos (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (M : ℝ))) := fun x => by
      rw [hdecomp x]; ring
    rw [hMcast, Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_cos_mul_cos_zmod M ξs ξ hM_pos, sum_cos_mul_cos_zmod M (ξs + Mp) ξ hM_pos,
      sum_cos_mul_cos_zmod M (ξs - Mp) ξ hM_pos]
    have hMne : (M : ℝ) ≠ 0 := by positivity
    field_simp [hMne]; ring
  have hfCos_ξs : fCos N (nyqSpike N) ξs = 1 / 3 := by
    rw [hfCos_form ξs]
    have c1 : (ξs + ξs) % M ≠ 0 := by
      rw [show ξs + ξs = M + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    have c2 : (ξs + Mp) % M ≠ ξs % M := by
      have hlt : ξs + Mp < M := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : ξs < M)]; omega
    have c3 : (ξs + Mp + ξs) % M ≠ 0 := by
      rw [show ξs + Mp + ξs = M + (Mp + 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    have c4 : (ξs - Mp) % M ≠ ξs % M := by
      rw [Nat.mod_eq_of_lt (by omega : ξs - Mp < M), Nat.mod_eq_of_lt (by omega : ξs < M)]; omega
    have c5 : (ξs - Mp + ξs) % M ≠ 0 := by
      have hlt : ξs - Mp + ξs = 2 * Mp + 1 := by omega
      rw [hlt, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [c1, c2, c3, c4, c5, ↓reduceIte]; ring
  have hout : ∀ ξ : ℕ, ξ % Mp ≠ ξs % Mp → (ξ + ξs) % Mp ≠ 0 →
      fCos N (nyqSpike N) ξ = 0 ∧ fMagSq N (nyqSpike N) ξ = 0 := by
    intro ξ h1 h2
    have hdvd : Mp ∣ M := ⟨3, by omega⟩
    have hmod_step : ∀ a b : ℕ, a % M = b % M → a % Mp = b % Mp := fun a b hab => by
      have := congrArg (· % Mp) hab
      rwa [Nat.mod_mod_of_dvd a hdvd, Nat.mod_mod_of_dvd b hdvd] at this
    have c1 : ξs % M ≠ ξ % M := fun h => h1 (hmod_step ξs ξ h).symm
    have c2 : (ξs + ξ) % M ≠ 0 := fun h => h2 (by
      have := hmod_step (ξs + ξ) 0 h; rwa [Nat.zero_mod, add_comm] at this)
    have c3 : (ξs + Mp) % M ≠ ξ % M := fun h => h1 (by
      have := hmod_step (ξs + Mp) ξ h; rw [Nat.add_mod_right] at this; exact this.symm)
    have c4 : (ξs + Mp + ξ) % M ≠ 0 := fun h => h2 (by
      have := hmod_step (ξs + Mp + ξ) 0 h
      rw [show ξs + Mp + ξ = (ξ + ξs) + Mp by omega, Nat.add_mod_right, Nat.zero_mod] at this
      exact this)
    have c5 : (ξs - Mp) % M ≠ ξ % M := fun h => h1 (by
      have := hmod_step (ξs - Mp) ξ h
      have heq : ξs = (ξs - Mp) + Mp := by omega
      have hm : ξs % Mp = (ξs - Mp) % Mp := by conv_lhs => rw [heq]; rw [Nat.add_mod_right]
      omega)
    have c6 : (ξs - Mp + ξ) % M ≠ 0 := fun h => h2 (by
      have := hmod_step (ξs - Mp + ξ) 0 h
      have heq : ξ + ξs = (ξs - Mp + ξ) + Mp := by omega
      have hm : (ξ + ξs) % Mp = (ξs - Mp + ξ) % Mp := by conv_lhs => rw [heq]; rw [Nat.add_mod_right]
      rw [Nat.zero_mod] at this; omega)
    have hc0 : fCos N (nyqSpike N) ξ = 0 := by
      rw [hfCos_form ξ]; simp only [c1, c2, c3, c4, c5, c6, ↓reduceIte]; ring
    exact ⟨hc0, by unfold fMagSq; rw [hc0, hfSin0 ξ]; ring⟩
  have hdist : ∀ ξ : ℕ, fMagSq N (nyqSpike N) ξ ≠ 0 → 3 ^ N ≤ 9 * circDist3 N ξ := by
    intro ξ hne
    have hor : ξ % Mp = ξs % Mp ∨ (ξ + ξs) % Mp = 0 := by
      by_contra hall
      have h1 : ξ % Mp ≠ ξs % Mp := fun h => hall (Or.inl h)
      have h2 : (ξ + ξs) % Mp ≠ 0 := fun h => hall (Or.inr h)
      exact hne (hout ξ h1 h2).2
    have hMp_odd : Mp % 2 = 1 := three_pow_odd (N - 1)
    have hξs_modMp : ξs % Mp = (Mp + 1) / 2 := by
      have heq : ξs = (Mp + 1) / 2 + Mp := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hrem : (ξ % M) % Mp = (Mp + 1) / 2 ∨ (ξ % M) % Mp = (Mp - 1) / 2 := by
      have hdvd : Mp ∣ M := ⟨3, by omega⟩
      rw [Nat.mod_mod_of_dvd ξ hdvd]
      rcases hor with h1 | h2
      · left; rw [h1, hξs_modMp]
      · right
        have hsum : (ξ % Mp + (Mp + 1) / 2) % Mp = 0 := by
          rw [← hξs_modMp, ← Nat.add_mod, h2]
        have hlt := Nat.mod_lt ξ (by omega : 0 < Mp)
        have hsum_eq : ξ % Mp + (Mp + 1) / 2 = Mp := by
          have hh1 : 0 < (Mp + 1) / 2 := by omega
          have hh2 : (Mp + 1) / 2 < Mp := by omega
          rcases Nat.dvd_of_mod_eq_zero hsum with ⟨k, hk⟩
          have hk_pos : 0 < k := by
            by_contra hk0
            have h0 : k = 0 := by omega
            rw [h0, mul_zero] at hk; omega
          have hk_lt : k < 2 := by
            by_contra hk2
            have h2 : 2 ≤ k := by omega
            have hmul := Nat.mul_le_mul_left Mp h2
            omega
          have hk1 : k = 1 := by omega
          rw [hk1, mul_one] at hk; exact hk
        omega
    set r := ξ % M
    have hrem' : r % Mp = (Mp + 1) / 2 ∨ r % Mp = (Mp - 1) / 2 := hrem
    have hr_lt : r < M := Nat.mod_lt ξ hM_pos
    have hq_lt : r / Mp < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hlb1 : (Mp - 1) / 2 ≤ r := by
      have hdm := Nat.div_add_mod r Mp
      interval_cases hq : r / Mp <;> rcases hrem' with h | h <;> rw [h] at hdm <;> omega
    have hlb2 : (Mp - 1) / 2 ≤ M - r := by
      have hdm := Nat.div_add_mod r Mp
      interval_cases hq : r / Mp <;> rcases hrem' with h | h <;> rw [h] at hdm <;> omega
    unfold circDist3
    have hmin : (Mp - 1) / 2 ≤ min r (M - r) := le_min hlb1 hlb2
    have h9 : 3 * Mp ≤ 9 * ((Mp - 1) / 2) := by omega
    change M ≤ 9 * min r (M - r); omega
  exact ⟨hfSin0, hfCos_ξs, hout, hdist⟩

private lemma fMagSq_t4Iter3_eq (N t : ℕ) (f : ZMod (3 ^ N) → ℝ) (ζ : ℕ) :
    fMagSq N (fun x => f (t4Iter3 N t x)) ζ =
      fMagSq N f (((inv2Three N) ^ (2 * t) * (ζ : ZMod (3 ^ N))).val) := by
  let M := 3 ^ N
  have hM_pos : 0 < M := pow_pos (by decide) N
  set ζt := ((inv2Three N) ^ (2 * t) * (ζ : ZMod (3 ^ N))).val
  set ct := (4 ^ t - 1) / 3
  set ψ := 2 * Real.pi * ((ζt * ct : ℕ) : ℝ) / (M : ℝ)
  have h4inv : (4 : ZMod M) ^ t * ((inv2Three N) ^ (2 * t) * (ζ : ZMod M)) = (ζ : ZMod M) := by
    have h4 : (4 : ZMod M) ^ t = (2 : ZMod M) ^ (2 * t) := by rw [pow_mul]; norm_num
    rw [h4, ← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
  have hang : ∀ x : ZMod M,
      (ζ * x.val + ζt * ct) % M = (ζt * (t4Iter3 N t x).val) % M := fun x => by
    have hcast : ((ζ * x.val + ζt * ct : ℕ) : ZMod M) = ((ζt * (t4Iter3 N t x).val : ℕ) : ZMod M) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        t4Iter3_closed_form N t x]
      dsimp only [ct]
      calc (ζ : ZMod M) * x + (inv2Three N) ^ (2 * t) * (ζ : ZMod M) * (((4 ^ t - 1) / 3 : ℕ) : ZMod M)
          = ((4 : ZMod M) ^ t * ((inv2Three N) ^ (2 * t) * (ζ : ZMod M))) * x +
              (inv2Three N) ^ (2 * t) * (ζ : ZMod M) * (((4 ^ t - 1) / 3 : ℕ) : ZMod M) := by rw [h4inv]
        _ = (inv2Three N) ^ (2 * t) * (ζ : ZMod M) *
              ((4 : ZMod M) ^ t * x + (((4 ^ t - 1) / 3 : ℕ) : ZMod M)) := by ring
    have hv := congrArg ZMod.val hcast; rw [ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv
  have hcos_eq : fCos N (fun x => f (t4Iter3 N t x)) ζ =
      Real.cos ψ * fCos N f ζt + Real.sin ψ * fSin N f ζt := by
    unfold fCos fSin
    have hMcast : ((3 ^ N : ℝ)) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    rw [hMcast]
    have hpt : ∀ x : ZMod M,
        f (t4Iter3 N t x) * Real.cos (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (M : ℝ)) =
        Real.cos ψ * (f (t4Iter3 N t x) * Real.cos (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ))) +
        Real.sin ψ * (f (t4Iter3 N t x) * Real.sin (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ))) := by
      intro x
      have hsub := Real.cos_sub (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ)) ψ
      have hm := cos_angle_mod_eq M (ζ * x.val + ζt * ct) (ζt * (t4Iter3 N t x).val) hM_pos (hang x)
      have h1 : Real.cos (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (M : ℝ)) =
          Real.cos (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ) - ψ) := by
        have hdiff : 2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (M : ℝ) =
            2 * Real.pi * ((ζ * x.val + ζt * ct : ℕ) : ℝ) / (M : ℝ) - ψ := by
          dsimp only [ψ]; push_cast; ring
        have hm' : Real.cos (2 * Real.pi * ((ζ * x.val + ζt * ct : ℕ) : ℝ) / (M : ℝ) - ψ) =
            Real.cos (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ) - ψ) := by
          have ha := Real.cos_sub (2 * Real.pi * ((ζ * x.val + ζt * ct : ℕ) : ℝ) / (M : ℝ)) ψ
          have hb := Real.cos_sub (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ)) ψ
          have hms := sin_angle_mod_eq M (ζ * x.val + ζt * ct) (ζt * (t4Iter3 N t x).val) hM_pos (hang x)
          rw [ha, hb, hm, hms]
        rw [hdiff, hm']
      rw [h1, hsub]; ring
    have hbi1 := Fintype.sum_bijective (t4Iter3 N t) (t4Iter3_bijective N t)
      (fun x => f (t4Iter3 N t x) * Real.cos (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ)))
      (fun x => f x * Real.cos (2 * Real.pi * ((ζt * x.val : ℕ) : ℝ) / (M : ℝ))) (fun _ => rfl)
    have hbi2 := Fintype.sum_bijective (t4Iter3 N t) (t4Iter3_bijective N t)
      (fun x => f (t4Iter3 N t x) * Real.sin (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ)))
      (fun x => f x * Real.sin (2 * Real.pi * ((ζt * x.val : ℕ) : ℝ) / (M : ℝ))) (fun _ => rfl)
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hbi1, hbi2]; ring
  have hsin_eq : fSin N (fun x => f (t4Iter3 N t x)) ζ =
      Real.cos ψ * fSin N f ζt - Real.sin ψ * fCos N f ζt := by
    unfold fCos fSin
    have hMcast : ((3 ^ N : ℝ)) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    rw [hMcast]
    have hpt : ∀ x : ZMod M,
        f (t4Iter3 N t x) * Real.sin (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (M : ℝ)) =
        Real.cos ψ * (f (t4Iter3 N t x) * Real.sin (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ))) -
        Real.sin ψ * (f (t4Iter3 N t x) * Real.cos (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ))) := by
      intro x
      have hsub := Real.sin_sub (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ)) ψ
      have hm := cos_angle_mod_eq M (ζ * x.val + ζt * ct) (ζt * (t4Iter3 N t x).val) hM_pos (hang x)
      have hms := sin_angle_mod_eq M (ζ * x.val + ζt * ct) (ζt * (t4Iter3 N t x).val) hM_pos (hang x)
      have h1 : Real.sin (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (M : ℝ)) =
          Real.sin (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ) - ψ) := by
        have hdiff : 2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (M : ℝ) =
            2 * Real.pi * ((ζ * x.val + ζt * ct : ℕ) : ℝ) / (M : ℝ) - ψ := by
          dsimp only [ψ]; push_cast; ring
        have hm' : Real.sin (2 * Real.pi * ((ζ * x.val + ζt * ct : ℕ) : ℝ) / (M : ℝ) - ψ) =
            Real.sin (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ) - ψ) := by
          rw [Real.sin_sub, Real.sin_sub, hm, hms]
        rw [hdiff, hm']
      rw [h1, hsub]; ring
    have hbi1 := Fintype.sum_bijective (t4Iter3 N t) (t4Iter3_bijective N t)
      (fun x => f (t4Iter3 N t x) * Real.sin (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ)))
      (fun x => f x * Real.sin (2 * Real.pi * ((ζt * x.val : ℕ) : ℝ) / (M : ℝ))) (fun _ => rfl)
    have hbi2 := Fintype.sum_bijective (t4Iter3 N t) (t4Iter3_bijective N t)
      (fun x => f (t4Iter3 N t x) * Real.cos (2 * Real.pi * ((ζt * (t4Iter3 N t x).val : ℕ) : ℝ) / (M : ℝ)))
      (fun x => f x * Real.cos (2 * Real.pi * ((ζt * x.val : ℕ) : ℝ) / (M : ℝ))) (fun _ => rfl)
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hbi1, hbi2]; ring
  unfold fMagSq; rw [hcos_eq, hsin_eq]
  have hcs := Real.cos_sq_add_sin_sq ψ
  nlinarith

private lemma vec2_triangle (a₁ b₁ a₂ b₂ : ℝ) :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have h1 : 0 ≤ a₁ ^ 2 + b₁ ^ 2 := by positivity
  have h2 : 0 ≤ a₂ ^ 2 + b₂ ^ 2 := by positivity
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
      nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)]
    have hnn : 0 ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by positivity
    nlinarith [sq_nonneg (a₁ * a₂ + b₁ * b₂ - Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2))]
  have hnn_rhs : 0 ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by positivity
  rw [← Real.sqrt_sq hnn_rhs]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]

private lemma vec2_sum_triangle {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt ((∑ i ∈ s, a i) ^ 2 + (∑ i ∈ s, b i) ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (a i ^ 2 + b i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    linarith [vec2_triangle (a x) (b x) (∑ i ∈ s, a i) (∑ i ∈ s, b i), ih]

private lemma fMagSq_nyqSpike_le_one (N ξ : ℕ) : fMagSq N (nyqSpike N) ξ ≤ 1 := by
  have hle : fMagSq N (nyqSpike N) (ξ % 3 ^ N) ≤
      ∑ k ∈ Finset.range (3 ^ N), fMagSq N (nyqSpike N) k :=
    Finset.single_le_sum (fun _ _ => by unfold fMagSq; positivity)
      (Finset.mem_range.mpr (Nat.mod_lt ξ (pow_pos (by decide) N)))
  have hmod : fMagSq N (nyqSpike N) ξ = fMagSq N (nyqSpike N) (ξ % 3 ^ N) := by
    have hpos : 0 < 3 ^ N := pow_pos (by decide) N
    have hcast : ((3 ^ N : ℕ) : ℝ) = (3 ^ N : ℝ) := by push_cast; rfl
    have hc : fCos N (nyqSpike N) ξ = fCos N (nyqSpike N) (ξ % 3 ^ N) := by
      unfold fCos; congr 1; refine Finset.sum_congr rfl (fun x _ => ?_); congr 1
      have hm := cos_angle_mod_eq (3 ^ N) (ξ * x.val) (ξ % 3 ^ N * x.val) hpos
        (by rw [Nat.mul_mod (ξ % 3 ^ N), Nat.mod_mod, ← Nat.mul_mod])
      rwa [hcast] at hm
    have hs : fSin N (nyqSpike N) ξ = fSin N (nyqSpike N) (ξ % 3 ^ N) := by
      unfold fSin; congr 1; refine Finset.sum_congr rfl (fun x _ => ?_); congr 1
      have hm := sin_angle_mod_eq (3 ^ N) (ξ * x.val) (ξ % 3 ^ N * x.val) hpos
        (by rw [Nat.mul_mod (ξ % 3 ^ N), Nat.mod_mod, ← Nat.mul_mod])
      rwa [hcast] at hm
    unfold fMagSq; rw [hc, hs]
  rw [discrete_parseval_three] at hle
  rw [hmod]
  have hms : meanSq3 N (nyqSpike N) ≤ 1 := by
    unfold meanSq3
    have hsum : ∑ x : ZMod (3 ^ N), nyqSpike N x ^ 2 ≤ (3 ^ N : ℝ) := by
      calc ∑ x : ZMod (3 ^ N), nyqSpike N x ^ 2
          ≤ ∑ _x : ZMod (3 ^ N), (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
            unfold nyqSpike; split_ifs
            · norm_num
            · rw [one_mul]; exact Real.cos_sq_le_one _)
        _ = (3 ^ N : ℝ) := by simp [Finset.sum_const, ZMod.card]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (3 ^ N : ℝ)⁻¹)
    rwa [inv_mul_cancel₀ (by positivity : (3 : ℝ) ^ N ≠ 0)] at hmul
  linarith

private lemma geom_Ico_sum_le (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (K R : ℕ) (hK : K ≤ R) :
    ∑ t ∈ Finset.Ico K R, r ^ t ≤ r ^ K / (1 - r) := by
  have hgeo : ∀ m : ℕ, K ≤ m → (1 - r) * ∑ t ∈ Finset.Ico K m, r ^ t = r ^ K - r ^ m := by
    intro m; induction m with
    | zero =>
      intro h
      have hK0 : K = 0 := by omega
      subst hK0; simp
    | succ n ih =>
      intro h
      by_cases hKn : K = n + 1
      · subst hKn; simp
      · rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega), pow_succ r n]; ring
  have hle : (1 - r) * ∑ t ∈ Finset.Ico K R, r ^ t ≤ r ^ K := by
    rw [hgeo R hK]; linarith [pow_nonneg (le_of_lt hr0) R]
  exact (le_div_iff₀' (by linarith : 0 < 1 - r)).mpr hle

private lemma nat_lt_three_pow (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => decide
  | succ m ih => rw [pow_succ' 3 m]; omega

private lemma wTheta_nonneg (N : ℕ) (α : ℝ) (ξ : ℕ) : 0 ≤ wTheta N α ξ := by
  unfold wTheta; split_ifs
  · exact le_refl 0
  · exact Real.rpow_nonneg (by positivity) _

private lemma wInt_nonneg (N : ℕ) (α : ℝ) (ξ : ℕ) : 0 ≤ wInt N α ξ := by
  unfold wInt; split_ifs
  · exact le_refl 0
  · exact Real.rpow_nonneg (by positivity) _

private lemma wCap_nonneg (N : ℕ) (α C : ℝ) (hC : 0 ≤ C) (ξ : ℕ) : 0 ≤ wCap N α C ξ := by
  unfold wCap; split_ifs
  · exact le_refl 0
  · exact le_min (Real.rpow_nonneg (by positivity) _) hC

private lemma nyqSpike_t4Iter3_z0_zero (N t : ℕ) (hN : 3 ≤ N) (ht1 : 1 ≤ t) (htN : 2 * t + 2 ≤ N) :
    let z0 := ((inv2Three (N + 1)) ^ 1 * (1 : ZMod (3 ^ (N + 1)))).val
    fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 = 0 ∧
    fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z0 = 0 := by
  set z0 := ((inv2Three (N + 1)) ^ 1 * (1 : ZMod (3 ^ (N + 1)))).val
  set ξs := (inv2Three N).val
  have han := nyqSpike_fourier_anatomy N (by omega)
  have h2ξs : 2 * ξs = 3 ^ N + 1 := by
    have := inv2Three_val_eq N (by omega); have := three_pow_odd N; omega
  have hz0_mod : z0 % 3 ^ N = ξs := by
    have h2z0 : 2 * z0 = 3 ^ (N + 1) + 1 := by
      have hz0_eq : z0 = (inv2Three (N + 1)).val := by dsimp only [z0]; simp only [pow_one, mul_one]
      rw [hz0_eq, inv2Three_val_eq (N + 1) (by omega)]
      have := three_pow_odd (N + 1); omega
    have h3s : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
    have hdiff : z0 = ξs + 3 ^ N := by omega
    rw [hdiff, Nat.add_mod_right, Nat.mod_eq_of_lt (inv2Three N).val_lt]
  set ζt := ((inv2Three N) ^ (2 * t) * (z0 : ZMod (3 ^ N))).val
  have hz_c : ((2 * 4 ^ t * ζt : ℕ) : ZMod (3 ^ N)) = 1 := by
    push_cast; rw [ZMod.natCast_zmod_val]
    have h4 : (4 : ZMod (3 ^ N)) ^ t = (2 : ZMod (3 ^ N)) ^ (2 * t) := by rw [pow_mul]; norm_num
    have hz0_c : (z0 : ZMod (3 ^ N)) = inv2Three N := by
      apply ZMod.val_injective (3 ^ N); rw [ZMod.val_natCast, hz0_mod]
    rw [h4, hz0_c, ← mul_assoc, mul_assoc (2 : ZMod (3 ^ N)) ((2 : ZMod (3 ^ N)) ^ (2 * t)) ((inv2Three N) ^ (2 * t)),
      ← mul_pow, two_mul_inv2Three, one_pow, mul_one, two_mul_inv2Three]
  have h1val : (2 * 4 ^ t * ζt) % 3 ^ N = 1 := by
    have hv := congrArg ZMod.val hz_c
    have h3N : 3 ≤ 3 ^ N := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ N); simpa using this
    have h1c : (1 : ZMod (3 ^ N)).val = 1 := by
      have e : (1 : ZMod (3 ^ N)) = ((1 : ℕ) : ZMod (3 ^ N)) := by norm_num
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rwa [ZMod.val_natCast, h1c] at hv
  have h3Nm1 : 3 ≤ 3 ^ (N - 1) := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ N - 1); simpa using this
  have hsq0 : fMagSq N (fun x => nyqSpike N (t4Iter3 N t x)) z0 = 0 := by
    rw [fMagSq_t4Iter3_eq N t (nyqSpike N) z0]
    apply (han.2.2.1 ζt ?_ ?_).2
    · intro hmod
      have h1mod : (2 * 4 ^ t * ζt) % 3 ^ (N - 1) = 1 := by
        have hd := congrArg (· % 3 ^ (N - 1)) h1val
        rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.sub_le N 1)),
          Nat.mod_eq_of_lt (by omega : 1 < 3 ^ (N - 1))] at hd
      have h2ξ_m : (2 * ξs) % 3 ^ (N - 1) = 1 := by
        have h3s : 3 ^ N = 3 ^ (N - 1) * 3 := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ 3 (N - 1)]
        rw [h2ξs, h3s, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have h4t : (4 ^ t) % 3 ^ (N - 1) = 1 := by
        have hstep : (4 ^ t * (2 * ξs)) % 3 ^ (N - 1) = 1 := by
          rw [show 4 ^ t * (2 * ξs) = 2 * 4 ^ t * ξs by ring, Nat.mul_mod, ← hmod, ← Nat.mul_mod, h1mod]
        rw [Nat.mul_mod, h2ξ_m, mul_one, Nat.mod_mod] at hstep; exact hstep
      have hlt : 4 ^ t < 3 ^ (N - 1) := lt_of_lt_of_le (four_pow_lt_three_pow_two_mul t ht1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.mod_eq_of_lt hlt] at h4t
      have h4gt : 4 ≤ 4 ^ t := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 4) ht1; simpa only [pow_one] using this
      omega
    · intro hsum
      have h1mod3 : (2 * 4 ^ t * ζt) % 3 = 1 := by
        have hd := congrArg (· % 3) h1val
        rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at hd
      have hξs3 : ξs % 3 = 2 := by
        have h30 : 3 ^ N % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega)); omega
      have hsum3 : (ζt + ξs) % 3 = 0 := by
        have hd := congrArg (· % 3) hsum
        rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at hd
      have h43 := four_pow_mod3 t
      have h1 : (2 * 4 ^ t * ζt) % 3 = (2 * (4 ^ t % 3) * (ζt % 3)) % 3 := by
        simp only [Nat.mul_mod, Nat.mod_mod]
      rw [h43] at h1; omega
  unfold fMagSq at hsq0
  have hc : fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 ^ 2 = 0 := by
    nlinarith [sq_nonneg (fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0),
      sq_nonneg (fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z0)]
  have hs : fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z0 ^ 2 = 0 := by
    nlinarith [sq_nonneg (fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0),
      sq_nonneg (fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z0)]
  exact ⟨sq_eq_zero_iff.mp hc, sq_eq_zero_iff.mp hs⟩

private lemma nyqSpike_t4Iter3_z1_zero (N t : ℕ) (hN : 3 ≤ N) (htN : 2 * t + 3 ≤ N) :
    let z1 := ((inv2Three (N + 1)) ^ 2 * (1 : ZMod (3 ^ (N + 1)))).val
    fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z1 = 0 ∧
    fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z1 = 0 := by
  set z1 := ((inv2Three (N + 1)) ^ 2 * (1 : ZMod (3 ^ (N + 1)))).val
  set ξs := (inv2Three N).val
  have han := nyqSpike_fourier_anatomy N (by omega)
  have h2ξs : 2 * ξs = 3 ^ N + 1 := by
    have := inv2Three_val_eq N (by omega); have := three_pow_odd N; omega
  set ζt := ((inv2Three N) ^ (2 * t) * (z1 : ZMod (3 ^ N))).val
  have hz1_c : (4 : ZMod (3 ^ N)) * (z1 : ZMod (3 ^ N)) = 1 := by
    have hz1_big : (4 : ZMod (3 ^ (N + 1))) * (z1 : ZMod (3 ^ (N + 1))) = 1 := by
      dsimp only [z1]; rw [ZMod.natCast_zmod_val, mul_one]
      have h42 : (4 : ZMod (3 ^ (N + 1))) = (2 : ZMod (3 ^ (N + 1))) ^ 2 := by norm_num
      rw [h42, ← mul_pow, two_mul_inv2Three, one_pow]
    have hp := congrArg (projMod3 N) hz1_big
    simp only [map_mul, map_ofNat, map_natCast, map_one] at hp; exact hp
  have h2t_c : ((2 ^ (2 * t + 2) * ζt : ℕ) : ZMod (3 ^ N)) = 1 := by
    push_cast; rw [ZMod.natCast_zmod_val, pow_add (2 : ZMod (3 ^ N)) (2 * t) 2]
    have h2sq : (2 : ZMod (3 ^ N)) ^ 2 = 4 := by norm_num
    rw [h2sq, mul_assoc ((2 : ZMod (3 ^ N)) ^ (2 * t)), mul_left_comm (4 : ZMod (3 ^ N)) ((inv2Three N) ^ (2 * t)),
      ← mul_assoc ((2 : ZMod (3 ^ N)) ^ (2 * t)), ← mul_pow, two_mul_inv2Three, one_pow, one_mul, hz1_c]
  have h3Nm1 : 3 ≤ 3 ^ (N - 1) := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ N - 1); simpa using this
  have h1mod : (2 ^ (2 * t + 2) * ζt) % 3 ^ (N - 1) = 1 := by
    have hv := congrArg ZMod.val h2t_c
    have h3N : 3 ≤ 3 ^ N := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ N); simpa using this
    have h1c : (1 : ZMod (3 ^ N)).val = 1 := by
      have e : (1 : ZMod (3 ^ N)) = ((1 : ℕ) : ZMod (3 ^ N)) := by norm_num
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_natCast, h1c] at hv
    have hd := congrArg (· % 3 ^ (N - 1)) hv
    rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.sub_le N 1)),
      Nat.mod_eq_of_lt (by omega : 1 < 3 ^ (N - 1))] at hd
  have h2ξ_m : (2 * ξs) % 3 ^ (N - 1) = 1 := by
    have h3s : 3 ^ N = 3 ^ (N - 1) * 3 := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ 3 (N - 1)]
    rw [h2ξs, h3s, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hpow_mod3 : (2 ^ (2 * t + 1)) % 3 = 2 := by
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.mul_mod, four_pow_mod3]
  have hsq0 : fMagSq N (fun x => nyqSpike N (t4Iter3 N t x)) z1 = 0 := by
    rw [fMagSq_t4Iter3_eq N t (nyqSpike N) z1]
    apply (han.2.2.1 ζt ?_ ?_).2
    · intro hmod
      have hstep : (2 ^ (2 * t + 1)) % 3 ^ (N - 1) = 1 := by
        have h1 : (2 ^ (2 * t + 1) * (2 * ξs)) % 3 ^ (N - 1) = 1 := by
          rw [show 2 ^ (2 * t + 1) * (2 * ξs) = 2 ^ (2 * t + 2) * ξs by rw [pow_succ]; ring,
            Nat.mul_mod, ← hmod, ← Nat.mul_mod, h1mod]
        rw [Nat.mul_mod, h2ξ_m, mul_one, Nat.mod_mod] at h1; exact h1
      have h3 := congrArg (· % 3) hstep
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), hpow_mod3] at h3; omega
    · intro hsum
      have hstep : (2 ^ (2 * t + 1) + 1) % 3 ^ (N - 1) = 0 := by
        have h1 : (2 ^ (2 * t + 2) * (ζt + ξs)) % 3 ^ (N - 1) = 0 := by
          rw [Nat.mul_mod, hsum, mul_zero, Nat.zero_mod]
        have h2 : (2 ^ (2 * t + 2) * ζt + 2 ^ (2 * t + 1) * (2 * ξs)) % 3 ^ (N - 1) = 0 := by
          have heq : 2 ^ (2 * t + 2) * ζt + 2 ^ (2 * t + 1) * (2 * ξs) = 2 ^ (2 * t + 2) * (ζt + ξs) := by
            rw [pow_succ 2 (2 * t + 1)]; ring
          rw [heq]; exact h1
        have h3 : (2 ^ (2 * t + 1) * (2 * ξs)) % 3 ^ (N - 1) = 2 ^ (2 * t + 1) % 3 ^ (N - 1) := by
          rw [Nat.mul_mod, h2ξ_m, mul_one, Nat.mod_mod]
        rw [Nat.add_mod, h1mod, h3] at h2
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 3 ^ (N - 1)), add_comm]
        exact h2
      have hlt : 2 ^ (2 * t + 1) + 1 < 3 ^ (N - 1) := by
        have h1 := two_pow_add_one_lt_three_pow_succ (2 * t + 1)
        have h2 : 3 ^ (2 * t + 1 + 1) ≤ 3 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_lt_of_le h1 h2
      rw [Nat.mod_eq_of_lt hlt] at hstep; omega
  unfold fMagSq at hsq0
  have hc : fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z1 ^ 2 = 0 := by
    nlinarith [sq_nonneg (fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z1),
      sq_nonneg (fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z1)]
  have hs : fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z1 ^ 2 = 0 := by
    nlinarith [sq_nonneg (fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z1),
      sq_nonneg (fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z1)]
  exact ⟨sq_eq_zero_iff.mp hc, sq_eq_zero_iff.mp hs⟩

private lemma finset_range_split (K R : ℕ) (hK : K ≤ R) :
    Finset.range R = Finset.range K ∪ Finset.Ico K R ∧ Disjoint (Finset.range K) (Finset.Ico K R) := by
  constructor
  · ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  · rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega

private lemma resolventP3_fCos_fSin_series (q : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (ζ : ℕ) :
    fCos N (resolventP3 q N f) ζ =
      (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
        ∑ t ∈ Finset.range (3 ^ N), (q ^ 2) ^ t * fCos N (fun x => f (t4Iter3 N t x)) ζ ∧
    fSin N (resolventP3 q N f) ζ =
      (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
        ∑ t ∈ Finset.range (3 ^ N), (q ^ 2) ^ t * fSin N (fun x => f (t4Iter3 N t x)) ζ := by
  constructor
  · unfold fCos resolventP3
    have hpt : ∀ x : ZMod (3 ^ N),
        ((1 - (q ^ 2) ^ (3 ^ N))⁻¹ * ∑ t ∈ Finset.range (3 ^ N), (q ^ 2) ^ t * f (t4Iter3 N t x)) *
          Real.cos (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
        (1 - (q ^ 2) ^ (3 ^ N))⁻¹ * ∑ t ∈ Finset.range (3 ^ N),
          (q ^ 2) ^ t * (f (t4Iter3 N t x) * Real.cos (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) := fun x => by
      rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∑ t ∈ Finset.range (3 ^ N), ∑ x : ZMod (3 ^ N),
          (q ^ 2) ^ t * (f (t4Iter3 N t x) * Real.cos (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) =
        ∑ t ∈ Finset.range (3 ^ N), (q ^ 2) ^ t * ∑ x : ZMod (3 ^ N),
          f (t4Iter3 N t x) * Real.cos (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) :=
      Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
    rw [h2, ← mul_assoc, mul_comm ((3 ^ N : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun t _ => by ring)
  · unfold fSin resolventP3
    have hpt : ∀ x : ZMod (3 ^ N),
        ((1 - (q ^ 2) ^ (3 ^ N))⁻¹ * ∑ t ∈ Finset.range (3 ^ N), (q ^ 2) ^ t * f (t4Iter3 N t x)) *
          Real.sin (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) =
        (1 - (q ^ 2) ^ (3 ^ N))⁻¹ * ∑ t ∈ Finset.range (3 ^ N),
          (q ^ 2) ^ t * (f (t4Iter3 N t x) * Real.sin (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) := fun x => by
      rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∑ t ∈ Finset.range (3 ^ N), ∑ x : ZMod (3 ^ N),
          (q ^ 2) ^ t * (f (t4Iter3 N t x) * Real.sin (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ))) =
        ∑ t ∈ Finset.range (3 ^ N), (q ^ 2) ^ t * ∑ x : ZMod (3 ^ N),
          f (t4Iter3 N t x) * Real.sin (2 * Real.pi * ((ζ * x.val : ℕ) : ℝ) / (3 ^ N : ℝ)) :=
      Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
    rw [h2, ← mul_assoc, mul_comm ((3 ^ N : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun t _ => by ring)

private lemma nyqSpike_resolvent_z0_lb (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N T0 : ℕ) (hN : 3 ≤ N) (hT0_1 : 1 ≤ T0) (hNT : 2 * T0 + 2 ≤ N) :
    let z0 := ((inv2Three (N + 1)) ^ 1 * (1 : ZMod (3 ^ (N + 1)))).val
    1 / 3 - (q ^ 2) ^ T0 / ((1 - (q ^ 2) ^ 3) * (1 - q ^ 2)) ≤
      Real.sqrt (fMagSq N (resolventP3 q N (nyqSpike N)) z0) := by
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have h1q6 : 0 < 1 - (q ^ 2) ^ 3 := by
    have := pow_lt_one₀ (le_of_lt hq2_pos) hq2_lt (by decide : 3 ≠ 0); linarith
  have hden_ge : 1 - (q ^ 2) ^ 3 ≤ 1 - (q ^ 2) ^ (3 ^ N) := by
    have h3le : 3 ≤ 3 ^ N := by
      have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) (by omega); simpa only [pow_one] using this
    linarith [pow_le_pow_of_le_one (le_of_lt hq2_pos) (le_of_lt hq2_lt) h3le]
  have hden_pos : 0 < 1 - (q ^ 2) ^ (3 ^ N) := by linarith
  have hden_le1 : 1 - (q ^ 2) ^ (3 ^ N) ≤ 1 := by linarith [pow_pos hq2_pos (3 ^ N)]
  have hinv_ge1 : 1 ≤ (1 - (q ^ 2) ^ (3 ^ N))⁻¹ := (one_le_inv₀ hden_pos).mpr hden_le1
  have hinv_le : (1 - (q ^ 2) ^ (3 ^ N))⁻¹ ≤ (1 - (q ^ 2) ^ 3)⁻¹ := inv_anti₀ h1q6 hden_ge
  have hT0_lt : T0 < 3 ^ N := by have := nat_lt_three_pow N; omega
  let z0 := ((inv2Three (N + 1)) ^ 1 * (1 : ZMod (3 ^ (N + 1)))).val
  let ξs := (inv2Three N).val
  have han := nyqSpike_fourier_anatomy N (by omega)
  have h2ξs : 2 * ξs = 3 ^ N + 1 := by
    have := inv2Three_val_eq N (by omega); have := three_pow_odd N; omega
  have hz0_mod : z0 % 3 ^ N = ξs := by
    have h2z0 : 2 * z0 = 3 ^ (N + 1) + 1 := by
      have hz0_eq : z0 = (inv2Three (N + 1)).val := by dsimp only [z0]; simp only [pow_one, mul_one]
      rw [hz0_eq, inv2Three_val_eq (N + 1) (by omega)]
      have := three_pow_odd (N + 1); omega
    have h3s : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
    have hdiff : z0 = ξs + 3 ^ N := by omega
    rw [hdiff, Nat.add_mod_right, Nat.mod_eq_of_lt (inv2Three N).val_lt]
  have hsplit : ∑ t ∈ Finset.range (3 ^ N), (q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 =
      1 / 3 + ∑ t ∈ Finset.Ico T0 (3 ^ N), (q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 := by
    have hsp := finset_range_split T0 (3 ^ N) (le_of_lt hT0_lt)
    rw [hsp.1, Finset.sum_union hsp.2]
    have hhead : ∑ t ∈ Finset.range T0, (q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 = 1 / 3 := by
      have h0mem : 0 ∈ Finset.range T0 := Finset.mem_range.mpr hT0_1
      have hsub : ∑ t ∈ Finset.range T0, (q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 =
          ∑ t ∈ ({0} : Finset ℕ), (q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 := by
        symm; apply Finset.sum_subset (by simp [h0mem])
        intro t ht ht0
        simp only [Finset.mem_singleton] at ht0
        have ht_lt : t < T0 := Finset.mem_range.mp ht
        rw [(nyqSpike_t4Iter3_z0_zero N t hN (Nat.pos_of_ne_zero ht0) (by omega)).1, mul_zero]
      rw [hsub, Finset.sum_singleton, pow_zero, one_mul]
      have hf0 : (fun x => nyqSpike N (t4Iter3 N 0 x)) = nyqSpike N := rfl
      rw [hf0]
      have hc_mod : fCos N (nyqSpike N) z0 = fCos N (nyqSpike N) ξs := by
        unfold fCos; congr 1; refine Finset.sum_congr rfl (fun x _ => ?_); congr 1
        have hm := cos_angle_mod_eq (3 ^ N) (z0 * x.val) (ξs * x.val) (pow_pos (by decide) N)
          (by rw [Nat.mul_mod, hz0_mod, Nat.mod_eq_of_lt x.val_lt])
        have hcast : ((3 ^ N : ℕ) : ℝ) = (3 ^ N : ℝ) := by push_cast; rfl
        rwa [hcast] at hm
      rw [hc_mod]; exact han.2.1
    rw [hhead]
  have htail_ge : -(∑ t ∈ Finset.Ico T0 (3 ^ N), (q ^ 2) ^ t) ≤
      ∑ t ∈ Finset.Ico T0 (3 ^ N), (q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun t _ => ?_)
    have hsq1 : fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 ^ 2 ≤ 1 := by
      have h1 : fMagSq N (fun x => nyqSpike N (t4Iter3 N t x)) z0 ≤ 1 := by
        rw [fMagSq_t4Iter3_eq]; exact fMagSq_nyqSpike_le_one N _
      unfold fMagSq at h1; linarith [sq_nonneg (fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z0)]
    have hc_ge : -1 ≤ fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 := by nlinarith
    nlinarith [pow_nonneg (le_of_lt hq2_pos) t]
  have hcos_ge : 1 / 3 - (q ^ 2) ^ T0 / ((1 - (q ^ 2) ^ 3) * (1 - q ^ 2)) ≤
      fCos N (resolventP3 q N (nyqSpike N)) z0 := by
    rw [(resolventP3_fCos_fSin_series q N (nyqSpike N) z0).1, hsplit, mul_add]
    have h1 : (1 / 3 : ℝ) ≤ (1 - (q ^ 2) ^ (3 ^ N))⁻¹ * (1 / 3) := by nlinarith
    have ht1 := geom_Ico_sum_le (q ^ 2) hq2_pos hq2_lt T0 (3 ^ N) (le_of_lt hT0_lt)
    have ht2 : -((q ^ 2) ^ T0 / (1 - q ^ 2)) ≤
        ∑ t ∈ Finset.Ico T0 (3 ^ N), (q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z0 := by linarith
    have h3 := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ (1 - (q ^ 2) ^ (3 ^ N))⁻¹)
    have h4 := mul_le_mul_of_nonneg_right hinv_le (by positivity : (0 : ℝ) ≤ (q ^ 2) ^ T0 / (1 - q ^ 2))
    have h5 : (1 - (q ^ 2) ^ 3)⁻¹ * ((q ^ 2) ^ T0 / (1 - q ^ 2)) =
        (q ^ 2) ^ T0 / ((1 - (q ^ 2) ^ 3) * (1 - q ^ 2)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    linarith
  have hsqrt_ge : fCos N (resolventP3 q N (nyqSpike N)) z0 ≤
      Real.sqrt (fMagSq N (resolventP3 q N (nyqSpike N)) z0) := by
    unfold fMagSq
    have hle : fCos N (resolventP3 q N (nyqSpike N)) z0 ^ 2 ≤
        fCos N (resolventP3 q N (nyqSpike N)) z0 ^ 2 + fSin N (resolventP3 q N (nyqSpike N)) z0 ^ 2 := by
      linarith [sq_nonneg (fSin N (resolventP3 q N (nyqSpike N)) z0)]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle)
  linarith

private lemma nyqSpike_resolvent_z1_ub (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N T0 : ℕ) (hN : 3 ≤ N) (hNT : 2 * T0 + 2 ≤ N) :
    let z1 := ((inv2Three (N + 1)) ^ 2 * (1 : ZMod (3 ^ (N + 1)))).val
    Real.sqrt (fMagSq N (resolventP3 q N (nyqSpike N)) z1) ≤
      (q ^ 2) ^ T0 / ((1 - (q ^ 2) ^ 3) * (1 - q ^ 2)) := by
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have h1q6 : 0 < 1 - (q ^ 2) ^ 3 := by
    have := pow_lt_one₀ (le_of_lt hq2_pos) hq2_lt (by decide : 3 ≠ 0); linarith
  have hden_ge : 1 - (q ^ 2) ^ 3 ≤ 1 - (q ^ 2) ^ (3 ^ N) := by
    have h3le : 3 ≤ 3 ^ N := by
      have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) (by omega); simpa only [pow_one] using this
    linarith [pow_le_pow_of_le_one (le_of_lt hq2_pos) (le_of_lt hq2_lt) h3le]
  have hden_pos : 0 < 1 - (q ^ 2) ^ (3 ^ N) := by linarith
  have hinv_le : (1 - (q ^ 2) ^ (3 ^ N))⁻¹ ≤ (1 - (q ^ 2) ^ 3)⁻¹ := inv_anti₀ h1q6 hden_ge
  have hT0_lt : T0 < 3 ^ N := by have := nat_lt_three_pow N; omega
  let z1 := ((inv2Three (N + 1)) ^ 2 * (1 : ZMod (3 ^ (N + 1)))).val
  have hsp := finset_range_split T0 (3 ^ N) (le_of_lt hT0_lt)
  have hU_c : fCos N (resolventP3 q N (nyqSpike N)) z1 = (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
      ∑ t ∈ Finset.Ico T0 (3 ^ N), (q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z1 := by
    rw [(resolventP3_fCos_fSin_series q N (nyqSpike N) z1).1]; congr 1
    rw [hsp.1, Finset.sum_union hsp.2, Finset.sum_eq_zero (fun t ht => by
      have ht_lt : t < T0 := Finset.mem_range.mp ht
      rw [(nyqSpike_t4Iter3_z1_zero N t hN (by omega)).1, mul_zero]), zero_add]
  have hU_s : fSin N (resolventP3 q N (nyqSpike N)) z1 = (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
      ∑ t ∈ Finset.Ico T0 (3 ^ N), (q ^ 2) ^ t * fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z1 := by
    rw [(resolventP3_fCos_fSin_series q N (nyqSpike N) z1).2]; congr 1
    rw [hsp.1, Finset.sum_union hsp.2, Finset.sum_eq_zero (fun t ht => by
      have ht_lt : t < T0 := Finset.mem_range.mp ht
      rw [(nyqSpike_t4Iter3_z1_zero N t hN (by omega)).2, mul_zero]), zero_add]
  change Real.sqrt (fCos N (resolventP3 q N (nyqSpike N)) z1 ^ 2 + fSin N (resolventP3 q N (nyqSpike N)) z1 ^ 2) ≤ _
  rw [hU_c, hU_s, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have htri := vec2_sum_triangle (Finset.Ico T0 (3 ^ N))
    (fun t => (q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z1)
    (fun t => (q ^ 2) ^ t * fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z1)
  have hsum_le : ∑ t ∈ Finset.Ico T0 (3 ^ N),
        Real.sqrt (((q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z1) ^ 2 +
          ((q ^ 2) ^ t * fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z1) ^ 2) ≤
      (q ^ 2) ^ T0 / (1 - q ^ 2) := by
    calc ∑ t ∈ Finset.Ico T0 (3 ^ N),
          Real.sqrt (((q ^ 2) ^ t * fCos N (fun x => nyqSpike N (t4Iter3 N t x)) z1) ^ 2 +
            ((q ^ 2) ^ t * fSin N (fun x => nyqSpike N (t4Iter3 N t x)) z1) ^ 2)
        ≤ ∑ t ∈ Finset.Ico T0 (3 ^ N), (q ^ 2) ^ t := Finset.sum_le_sum (fun t _ => by
          rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (pow_nonneg (le_of_lt hq2_pos) t)]
          have h1 : fMagSq N (fun x => nyqSpike N (t4Iter3 N t x)) z1 ≤ 1 := by
            rw [fMagSq_t4Iter3_eq]; exact fMagSq_nyqSpike_le_one N _
          have hs1 : Real.sqrt (fMagSq N (fun x => nyqSpike N (t4Iter3 N t x)) z1) ≤ 1 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
          change (q ^ 2) ^ t * Real.sqrt (fMagSq N (fun x => nyqSpike N (t4Iter3 N t x)) z1) ≤ (q ^ 2) ^ t
          nlinarith [pow_nonneg (le_of_lt hq2_pos) t])
      _ ≤ (q ^ 2) ^ T0 / (1 - q ^ 2) := geom_Ico_sum_le (q ^ 2) hq2_pos hq2_lt T0 (3 ^ N) (le_of_lt hT0_lt)
  have h1 := mul_le_mul_of_nonneg_left (le_trans htri hsum_le) (by positivity : (0 : ℝ) ≤ (1 - (q ^ 2) ^ (3 ^ N))⁻¹)
  have h2 := mul_le_mul_of_nonneg_right hinv_le (by positivity : (0 : ℝ) ≤ (q ^ 2) ^ T0 / (1 - q ^ 2))
  have h3 : (1 - (q ^ 2) ^ 3)⁻¹ * ((q ^ 2) ^ T0 / (1 - q ^ 2)) =
      (q ^ 2) ^ T0 / ((1 - (q ^ 2) ^ 3) * (1 - q ^ 2)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  linarith

private lemma nyqSpike_stepOp3_low_freq_lb (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      p / 4 ≤ Real.sqrt (fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) 1) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have h1q2 : 0 < 1 - q ^ 2 := by linarith
  have h1q6 : 0 < 1 - (q ^ 2) ^ 3 := by
    have := pow_lt_one₀ (le_of_lt hq2_pos) hq2_lt (by decide : 3 ≠ 0); linarith
  have hε : 0 < (1 - (q ^ 2) ^ 3) * (1 - q ^ 2) / 24 := by positivity
  rcases exists_pow_lt_of_lt_one hq2_pos hq2_lt hε with ⟨T0, hT0_1, hqT0⟩
  refine ⟨max 3 (2 * T0 + 2), le_max_left 3 _, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left 3 _) hN
  have hNT : 2 * T0 + 2 ≤ N := le_trans (le_max_right 3 _) hN
  let U := resolventP3 q N (nyqSpike N)
  let z0 := ((inv2Three (N + 1)) ^ 1 * (1 : ZMod (3 ^ (N + 1)))).val
  let z1 := ((inv2Three (N + 1)) ^ 2 * (1 : ZMod (3 ^ (N + 1)))).val
  have htr := liftEP3_fCos_fSin_transfer 1 N p U 1
  let φ0 := 2 * Real.pi * (z0 : ℝ) / (3 ^ (N + 1) : ℝ)
  let φ1 := 2 * Real.pi * (z1 : ℝ) / (3 ^ (N + 1) : ℝ)
  let A1 := p * (Real.cos φ0 * fCos N U z0 - Real.sin φ0 * fSin N U z0)
  let A2 := p * (Real.sin φ0 * fCos N U z0 + Real.cos φ0 * fSin N U z0)
  let B1 := p * q * (Real.cos φ1 * fCos N U z1 - Real.sin φ1 * fSin N U z1)
  let B2 := p * q * (Real.sin φ1 * fCos N U z1 + Real.cos φ1 * fSin N U z1)
  have hmag_step : fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) 1 = (A1 + B1) ^ 2 + (A2 + B2) ^ 2 := by
    unfold fMagSq stepOp3
    change fCos (N + 1) (liftEP3 1 p N U) 1 ^ 2 + fSin (N + 1) (liftEP3 1 p N U) 1 ^ 2 = _
    rw [htr.1, htr.2]; dsimp only [A1, A2, B1, B2, q, φ0, φ1, z0, z1]
    simp only [Nat.cast_one]
  have hrotA : A1 ^ 2 + A2 ^ 2 = p ^ 2 * fMagSq N U z0 := by
    dsimp only [A1, A2]; unfold fMagSq; have hcs := Real.cos_sq_add_sin_sq φ0; nlinarith
  have hrotB : B1 ^ 2 + B2 ^ 2 = (p * q) ^ 2 * fMagSq N U z1 := by
    dsimp only [B1, B2]; unfold fMagSq; have hcs := Real.cos_sq_add_sin_sq φ1; nlinarith
  have hrev_step : p * Real.sqrt (fMagSq N U z0) - p * q * Real.sqrt (fMagSq N U z1) ≤
      Real.sqrt (fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) 1) := by
    have htri := vec2_triangle (A1 + B1) (A2 + B2) (-B1) (-B2)
    have hL : ((A1 + B1) + -B1) ^ 2 + ((A2 + B2) + -B2) ^ 2 = A1 ^ 2 + A2 ^ 2 := by ring
    have hR : (-B1) ^ 2 + (-B2) ^ 2 = B1 ^ 2 + B2 ^ 2 := by ring
    rw [hL, hR, hrotA, hrotB, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq (le_of_lt hp0),
      Real.sqrt_mul (sq_nonneg (p * q)), Real.sqrt_sq (by positivity), ← hmag_step] at htri
    linarith
  have hz0_lb := nyqSpike_resolvent_z0_lb q hq0 hq1 N T0 hN3 hT0_1 hNT
  have hz1_ub := nyqSpike_resolvent_z1_ub q hq0 hq1 N T0 hN3 hNT
  set E := (q ^ 2) ^ T0 / ((1 - (q ^ 2) ^ 3) * (1 - q ^ 2))
  have hE_nn : 0 ≤ E := div_nonneg (pow_nonneg (le_of_lt hq2_pos) T0) (mul_nonneg (le_of_lt h1q6) (le_of_lt h1q2))
  have hsmall : E < 1 / 24 := by
    dsimp only [E]; rw [div_lt_iff₀ (mul_pos h1q6 h1q2)]; linarith
  have h1 : p * q * Real.sqrt (fMagSq N U z1) ≤ p * E := by
    have ha : p * q * Real.sqrt (fMagSq N U z1) ≤ p * q * E :=
      mul_le_mul_of_nonneg_left hz1_ub (mul_nonneg (le_of_lt hp0) (le_of_lt hq0))
    have hb : p * q * E ≤ p * E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hE_nn (le_of_lt hq1)) (le_of_lt hp0)
    exact le_trans ha hb
  have h2 : p * (1 / 3 - E) ≤ p * Real.sqrt (fMagSq N U z0) :=
    mul_le_mul_of_nonneg_left hz0_lb (le_of_lt hp0)
  have hpE : p * E < p * (1 / 24) := mul_lt_mul_of_pos_left hsmall hp0
  linarith

/-- **Theorem 3.1 (`[MI3A]` FORMAL BARRIER `#54` — Exhaustive All-Weight Fourier No-Go Dichotomy on `V_L`)**:
1. **Exact Pure-`ℝ` Discrete Parseval Identity (`∀ N, f`)**:
   `∑ ξ ∈ Finset.range (3 ^ N), fMagSq N f ξ = meanSq3 N f`;
2. **Nyquist-Folding Spike `nyqSpike N ∈ V_N` (`∀ m ≥ 1`)**:
   Vanishes identically on `S_0`, satisfies `avgFiber3 m (nyqSpike (m + 1)) x = 0`, has `fSin ≡ 0`,
   `fCos (m + 1) (nyqSpike (m + 1)) (inv2Three (m + 1)).val = 1 / 3`, and EVERY nonzero frequency
   satisfies `3 ^ (m + 1) ≤ 9 * circDist3 (m + 1) ξ`;
3. **Case 1 (Unbounded Weights `θ^{-α}` and `(1 + |ξ|)^{-α}`, `∀ p ∈ (0, 1), ∀ α > 0`)**:
   There exists `N_0 ≥ 3` such that for EVERY `N ≥ N_0`:
   - `L^2(θ^{-α})` exponential blow-up:
     `(p / 4) ^ 2 * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) ≤ fourierL2SqW (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) / fourierL2SqW N (wTheta N α) (nyqSpike N)`;
   - `ℓ^1(θ^{-α})` exponential blow-up:
     `(p / 24) * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) ≤ fourierL1W (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) / fourierL1W N (wTheta N α) (nyqSpike N)`;
   - `L^2((1 + |ξ|)^{-α})` (`L`-independent!) exponential blow-up:
     `(p / 4) ^ 2 * 2 ^ (-α) * (3 : ℝ) ^ (α * ((N : ℝ) - 2)) ≤ fourierL2SqW (N + 1) (wInt (N + 1) α) (stepOp3 p N (nyqSpike N)) / fourierL2SqW N (wInt N α) (nyqSpike N)`;
4. **Case 2 (Capped `min(θ^{-α}, C)` `√C` Blow-Up & Arbitrary Bounded Weight `C`-Equivalence)**:
   - For EVERY `p ∈ (0, 1)`, `α > 0`, `C ≥ 1`: there exists `N_1 ≥ 3` such that for EVERY `N ≥ N_1`:
     `(p / 4) ^ 2 * 9 ^ (-α) * C ≤ fourierL2SqW (N + 1) (wCap (N + 1) α C) (stepOp3 p N (nyqSpike N)) / fourierL2SqW N (wCap N α C) (nyqSpike N)` (so `‖T_N‖_{L^2(w_C)} ≥ (p / (4 * 3^α)) * √C → +∞`!);
   - For ANY bounded weight `w` with `0 < c_min ≤ w ξ ≤ c_max` (`∀ ξ < 3 ^ N`) and ANY `f`:
     `c_min * meanSq3 N f ≤ fourierL2SqW N w f ∧ fourierL2SqW N w f ≤ c_max * meanSq3 N f`! -/
theorem formal_barrier_54_exhaustive_all_weight_fourier_no_go_dichotomy :
    (∀ (N : ℕ) (f : ZMod (3 ^ N) → ℝ),
      ∑ ξ ∈ Finset.range (3 ^ N), fMagSq N f ξ = meanSq3 N f) ∧
    (∀ (m : ℕ), 1 ≤ m →
      (∀ y : ZMod (3 ^ (m + 1)), y.val % 3 = 0 → nyqSpike (m + 1) y = 0) ∧
      (∀ x : ZMod (3 ^ m), avgFiber3 m (nyqSpike (m + 1)) x = 0) ∧
      fCos (m + 1) (nyqSpike (m + 1)) (inv2Three (m + 1)).val = 1 / 3 ∧
      (∀ ξ : ℕ, fMagSq (m + 1) (nyqSpike (m + 1)) ξ ≠ 0 → 3 ^ (m + 1) ≤ 9 * circDist3 (m + 1) ξ)) ∧
    (∀ (p α : ℝ), 0 < p → p < 1 → 0 < α →
      ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
        (p / 4) ^ 2 * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) ≤
          fourierL2SqW (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) /
            fourierL2SqW N (wTheta N α) (nyqSpike N) ∧
        (p / 24) * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) ≤
          fourierL1W (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) /
            fourierL1W N (wTheta N α) (nyqSpike N) ∧
        (p / 4) ^ 2 * (2 : ℝ) ^ (-α) * (3 : ℝ) ^ (α * ((N : ℝ) - 2)) ≤
          fourierL2SqW (N + 1) (wInt (N + 1) α) (stepOp3 p N (nyqSpike N)) /
            fourierL2SqW N (wInt N α) (nyqSpike N)) ∧
    (∀ (p α C : ℝ), 0 < p → p < 1 → 0 < α → 1 ≤ C →
      ∃ N1 : ℕ, 3 ≤ N1 ∧ ∀ N : ℕ, N1 ≤ N →
        (p / 4) ^ 2 * (9 : ℝ) ^ (-α) * C ≤
          fourierL2SqW (N + 1) (wCap (N + 1) α C) (stepOp3 p N (nyqSpike N)) /
            fourierL2SqW N (wCap N α C) (nyqSpike N)) ∧
    (∀ (N : ℕ) (w : ℕ → ℝ) (c_min c_max : ℝ) (f : ZMod (3 ^ N) → ℝ),
      (∀ ξ ∈ Finset.range (3 ^ N), c_min ≤ w ξ ∧ w ξ ≤ c_max) →
      c_min * meanSq3 N f ≤ fourierL2SqW N w f ∧ fourierL2SqW N w f ≤ c_max * meanSq3 N f) := by
  have hmean_le1 : ∀ N : ℕ, meanSq3 N (nyqSpike N) ≤ 1 := fun N => by
    unfold meanSq3
    have hsum : ∑ x : ZMod (3 ^ N), nyqSpike N x ^ 2 ≤ (3 ^ N : ℝ) := by
      calc ∑ x : ZMod (3 ^ N), nyqSpike N x ^ 2
          ≤ ∑ _x : ZMod (3 ^ N), (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
            unfold nyqSpike; split_ifs
            · norm_num
            · rw [one_mul]; exact Real.cos_sq_le_one _)
        _ = (3 ^ N : ℝ) := by simp [Finset.sum_const, ZMod.card]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (3 ^ N : ℝ)⁻¹)
    rwa [inv_mul_cancel₀ (by positivity : (3 : ℝ) ^ N ≠ 0)] at hmul
  have hwTheta_ub : ∀ (N : ℕ), 2 ≤ N → ∀ (α : ℝ), 0 < α →
      fourierL2SqW N (wTheta N α) (nyqSpike N) ≤ (9 : ℝ) ^ α ∧
      0 < fourierL2SqW N (wTheta N α) (nyqSpike N) := by
    intro N hN α hα
    have han := nyqSpike_fourier_anatomy N hN
    have hub : fourierL2SqW N (wTheta N α) (nyqSpike N) ≤ (9 : ℝ) ^ α := by
      unfold fourierL2SqW
      calc ∑ ξ ∈ Finset.range (3 ^ N), wTheta N α ξ * fMagSq N (nyqSpike N) ξ
          ≤ ∑ ξ ∈ Finset.range (3 ^ N), (9 : ℝ) ^ α * fMagSq N (nyqSpike N) ξ := by
            refine Finset.sum_le_sum (fun ξ _ => ?_)
            by_cases h0 : fMagSq N (nyqSpike N) ξ = 0
            · rw [h0, mul_zero, mul_zero]
            · refine mul_le_mul_of_nonneg_right ?_ (by unfold fMagSq; positivity)
              have hd := han.2.2.2 ξ h0
              have hd_pos : (0 : ℝ) < (circDist3 N ξ : ℝ) := by
                have : 0 < circDist3 N ξ := by have := pow_pos (by decide : 0 < 3) N; omega
                exact Nat.cast_pos.mpr this
              have h3pos : (0 : ℝ) < (3 ^ N : ℝ) := by positivity
              have hfrac : (9 : ℝ)⁻¹ ≤ (circDist3 N ξ : ℝ) / (3 ^ N : ℝ) := by
                rw [le_div_iff₀ h3pos]
                have hdR : (3 ^ N : ℝ) ≤ 9 * (circDist3 N ξ : ℝ) := by exact_mod_cast hd
                linarith
              unfold wTheta; split_ifs
              · exact Real.rpow_nonneg (by norm_num) α
              · have hr := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 9⁻¹) hfrac (by linarith : -α ≤ 0)
                rwa [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 9), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 9), neg_neg] at hr
        _ = (9 : ℝ) ^ α * ∑ ξ ∈ Finset.range (3 ^ N), fMagSq N (nyqSpike N) ξ := by rw [← Finset.mul_sum]
        _ = (9 : ℝ) ^ α * meanSq3 N (nyqSpike N) := by rw [discrete_parseval_three]
        _ ≤ (9 : ℝ) ^ α * 1 := mul_le_mul_of_nonneg_left (hmean_le1 N) (Real.rpow_nonneg (by norm_num) α)
        _ = (9 : ℝ) ^ α := mul_one _
    have hpos : 0 < fourierL2SqW N (wTheta N α) (nyqSpike N) := by
      set ξs := (inv2Three N).val
      have hξs_lt : ξs < 3 ^ N := (inv2Three N).val_lt
      have hξs_pos : 0 < ξs := by
        have := inv2Three_val_eq N (by omega); have := pow_pos (by decide : 0 < 3) N; omega
      have hξs_ne0 : ξs % 3 ^ N ≠ 0 := by rw [Nat.mod_eq_of_lt hξs_lt]; omega
      have hmag_pos : 0 < fMagSq N (nyqSpike N) ξs := by
        unfold fMagSq; rw [han.2.1, han.1]; norm_num
      have hd_pos : 0 < circDist3 N ξs := by
        have := han.2.2.2 ξs (ne_of_gt hmag_pos); have := pow_pos (by decide : 0 < 3) N; omega
      have hw_pos : 0 < wTheta N α ξs := by
        unfold wTheta; simp only [hξs_ne0, ↓reduceIte]
        exact Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hd_pos) (by positivity)) _
      have hle := Finset.single_le_sum (f := fun ξ => wTheta N α ξ * fMagSq N (nyqSpike N) ξ)
        (fun ξ _ => mul_nonneg (wTheta_nonneg N α ξ) (by unfold fMagSq; positivity))
        (Finset.mem_range.mpr hξs_lt)
      unfold fourierL2SqW; linarith [mul_pos hw_pos hmag_pos]
    exact ⟨hub, hpos⟩
  have h1_dist : ∀ N : ℕ, 1 ≤ N → circDist3 (N + 1) 1 = 1 := fun N hN => by
    unfold circDist3
    have h3 : 3 ≤ 3 ^ (N + 1) := by
      have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
    rw [Nat.mod_eq_of_lt (by omega : 1 < 3 ^ (N + 1))]; omega
  have h1_ne0 : ∀ N : ℕ, 1 ≤ N → 1 % 3 ^ (N + 1) ≠ 0 := fun N hN => by
    have h3 : 3 ≤ 3 ^ (N + 1) := by
      have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
    rw [Nat.mod_eq_of_lt (by omega : 1 < 3 ^ (N + 1))]; decide
  have h1_mem : ∀ N : ℕ, 1 ∈ Finset.range (3 ^ (N + 1)) := fun N => by
    rw [Finset.mem_range]
    have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  refine ⟨discrete_parseval_three, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have han := nyqSpike_fourier_anatomy (m + 1) (by omega)
    refine ⟨fun y hy0 => by unfold nyqSpike; simp only [hy0, ↓reduceIte, zero_mul],
      avgFiber3_nyqSpike_succ m hm, han.2.1, han.2.2.2⟩
  · intro p α hp0 hp1 hα
    rcases nyqSpike_stepOp3_low_freq_lb p hp0 hp1 with ⟨N0, hN0, hlb⟩
    refine ⟨N0, hN0, fun N hN => ?_⟩
    have hN3 : 3 ≤ N := le_trans hN0 hN
    have hf1 := hlb N hN
    have hf1_sq : (p / 4) ^ 2 ≤ fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) 1 := by
      have h1 : (p / 4) ^ 2 ≤ Real.sqrt (fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) 1) ^ 2 := by
        nlinarith [div_pos hp0 (by norm_num : (0 : ℝ) < 4)]
      rwa [Real.sq_sqrt (by unfold fMagSq; positivity)] at h1
    have hw_1_theta : wTheta (N + 1) α 1 = (3 : ℝ) ^ (α * ((N + 1 : ℕ) : ℝ)) := by
      unfold wTheta; simp only [h1_ne0 N (by omega), ↓reduceIte, h1_dist N (by omega), Nat.cast_one]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
        ← Real.rpow_natCast 3 (N + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
    -- 1. L^2(θ^{-α})
    have hL2_theta : (p / 4) ^ 2 * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) ≤
        fourierL2SqW (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) /
          fourierL2SqW N (wTheta N α) (nyqSpike N) := by
      have hden := hwTheta_ub N (by omega) α hα
      have hnum : (3 : ℝ) ^ (α * ((N + 1 : ℕ) : ℝ)) * (p / 4) ^ 2 ≤
          fourierL2SqW (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) := by
        unfold fourierL2SqW
        have hle := Finset.single_le_sum (f := fun ξ => wTheta (N + 1) α ξ * fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) ξ)
          (fun ξ _ => mul_nonneg (wTheta_nonneg (N + 1) α ξ) (by unfold fMagSq; positivity)) (h1_mem N)
        rw [hw_1_theta] at hle
        exact le_trans (mul_le_mul_of_nonneg_left hf1_sq (Real.rpow_nonneg (by norm_num) _)) hle
      rw [le_div_iff₀ hden.2]
      have hpow_eq : (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) * (9 : ℝ) ^ α =
          (3 : ℝ) ^ (α * ((N + 1 : ℕ) : ℝ)) := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        congr 1; push_cast; ring
      calc (p / 4) ^ 2 * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) * fourierL2SqW N (wTheta N α) (nyqSpike N)
          ≤ (p / 4) ^ 2 * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) * (9 : ℝ) ^ α :=
            mul_le_mul_of_nonneg_left hden.1 (by positivity)
        _ = (3 : ℝ) ^ (α * ((N + 1 : ℕ) : ℝ)) * (p / 4) ^ 2 := by rw [mul_assoc, hpow_eq]; ring
        _ ≤ fourierL2SqW (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) := hnum
    -- 2. ℓ^1(θ^{-α})
    have hL1_theta : (p / 24) * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) ≤
        fourierL1W (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) /
          fourierL1W N (wTheta N α) (nyqSpike N) := by
      have han := nyqSpike_fourier_anatomy N (by omega)
      set ξs := (inv2Three N).val
      set Mp := 3 ^ (N - 1)
      have hMp_pos : 0 < Mp := pow_pos (by decide) (N - 1)
      have h3N : 3 ^ N = 3 * Mp := by
        dsimp only [Mp]; conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ' 3 (N - 1)]
      -- At most 6 frequencies in range (3^N) have fMagSq ≠ 0
      set r1 := ξs % Mp
      set r2 := (Mp - r1) % Mp
      set S6 : Finset ℕ := {r1, r1 + Mp, r1 + 2 * Mp, r2, r2 + Mp, r2 + 2 * Mp}
      have hS6_card : S6.card ≤ 6 := by
        dsimp only [S6]
        calc ({r1, r1 + Mp, r1 + 2 * Mp, r2, r2 + Mp, r2 + 2 * Mp} : Finset ℕ).card
            ≤ ({r1 + Mp, r1 + 2 * Mp, r2, r2 + Mp, r2 + 2 * Mp} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({r1 + 2 * Mp, r2, r2 + Mp, r2 + 2 * Mp} : Finset ℕ).card + 2 := by linarith [Finset.card_insert_le (r1 + Mp) {r1 + 2 * Mp, r2, r2 + Mp, r2 + 2 * Mp}]
          _ ≤ ({r2, r2 + Mp, r2 + 2 * Mp} : Finset ℕ).card + 3 := by linarith [Finset.card_insert_le (r1 + 2 * Mp) {r2, r2 + Mp, r2 + 2 * Mp}]
          _ ≤ ({r2 + Mp, r2 + 2 * Mp} : Finset ℕ).card + 4 := by linarith [Finset.card_insert_le r2 {r2 + Mp, r2 + 2 * Mp}]
          _ ≤ ({r2 + 2 * Mp} : Finset ℕ).card + 5 := by linarith [Finset.card_insert_le (r2 + Mp) {r2 + 2 * Mp}]
          _ = 6 := by simp
      have hden_ub : fourierL1W N (wTheta N α) (nyqSpike N) ≤ 6 * (9 : ℝ) ^ α := by
        unfold fourierL1W
        have hsub : ∑ ξ ∈ Finset.range (3 ^ N), wTheta N α ξ * Real.sqrt (fMagSq N (nyqSpike N) ξ) =
            ∑ ξ ∈ (Finset.range (3 ^ N)).filter (fun ξ => ξ ∈ S6),
              wTheta N α ξ * Real.sqrt (fMagSq N (nyqSpike N) ξ) := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro ξ hξ hnot
          have hns : ξ ∉ S6 := fun h => hnot (Finset.mem_filter.mpr ⟨hξ, h⟩)
          have hξ_lt : ξ < 3 ^ N := Finset.mem_range.mp hξ
          have hq_lt : ξ / Mp < 3 := (Nat.div_lt_iff_lt_mul hMp_pos).mpr (by omega)
          have hdm : ξ = ξ % Mp + (ξ / Mp) * Mp := by have := Nat.div_add_mod ξ Mp; linarith
          have h1 : ξ % Mp ≠ r1 := by
            intro heq; apply hns; dsimp only [S6]
            have hqv : ξ / Mp < 3 := hq_lt
            interval_cases h0 : ξ / Mp
            · rw [hdm, heq]; simp
            · rw [hdm, heq]; simp
            · rw [hdm, heq]; simp
          have h2 : (ξ + ξs) % Mp ≠ 0 := by
            intro heq; apply hns; dsimp only [S6]
            have hrm : ξ % Mp = r2 := by
              have hlt1 : ξ % Mp < Mp := Nat.mod_lt ξ hMp_pos
              have hlt2 : r1 < Mp := Nat.mod_lt ξs hMp_pos
              have hs : (ξ % Mp + r1) % Mp = 0 := by dsimp only [r1]; rw [← Nat.add_mod, heq]
              rcases Nat.dvd_of_mod_eq_zero hs with ⟨k, hk⟩
              have hk_lt : k < 2 := by nlinarith
              dsimp only [r2]
              interval_cases k
              · have hr1z : r1 = 0 := by omega
                have hxmz : ξ % Mp = 0 := by omega
                rw [hr1z, hxmz, Nat.sub_zero, Nat.mod_self]
              · have hxm : ξ % Mp = Mp - r1 := by omega
                rw [hxm, Nat.mod_eq_of_lt (by omega)]
            have hqv : ξ / Mp < 3 := hq_lt
            interval_cases h0 : ξ / Mp
            · rw [hdm, hrm]; simp
            · rw [hdm, hrm]; simp
            · rw [hdm, hrm]; simp
          rw [(han.2.2.1 ξ h1 h2).2, Real.sqrt_zero, mul_zero]
        rw [hsub]
        calc ∑ ξ ∈ (Finset.range (3 ^ N)).filter (fun ξ => ξ ∈ S6),
              wTheta N α ξ * Real.sqrt (fMagSq N (nyqSpike N) ξ)
            ≤ ∑ _ξ ∈ (Finset.range (3 ^ N)).filter (fun ξ => ξ ∈ S6), (9 : ℝ) ^ α := by
              refine Finset.sum_le_sum (fun ξ _ => ?_)
              by_cases h0 : fMagSq N (nyqSpike N) ξ = 0
              · rw [h0, Real.sqrt_zero, mul_zero]; exact Real.rpow_nonneg (by norm_num) α
              · have hd := han.2.2.2 ξ h0
                have h3pos : (0 : ℝ) < (3 ^ N : ℝ) := by positivity
                have hfrac : (9 : ℝ)⁻¹ ≤ (circDist3 N ξ : ℝ) / (3 ^ N : ℝ) := by
                  rw [le_div_iff₀ h3pos]; have hdR : (3 ^ N : ℝ) ≤ 9 * (circDist3 N ξ : ℝ) := by exact_mod_cast hd
                  linarith
                have hw_le : wTheta N α ξ ≤ (9 : ℝ) ^ α := by
                  unfold wTheta; split_ifs
                  · exact Real.rpow_nonneg (by norm_num) α
                  · have hr := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 9⁻¹) hfrac (by linarith : -α ≤ 0)
                    rwa [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 9), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 9), neg_neg] at hr
                have hs_le1 : Real.sqrt (fMagSq N (nyqSpike N) ξ) ≤ 1 := by
                  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (fMagSq_nyqSpike_le_one N ξ)
                have hw_nn : 0 ≤ wTheta N α ξ := wTheta_nonneg N α ξ
                nlinarith
          _ = (((Finset.range (3 ^ N)).filter (fun ξ => ξ ∈ S6)).card : ℝ) * (9 : ℝ) ^ α := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 6 * (9 : ℝ) ^ α := by
                have hcle : ((Finset.range (3 ^ N)).filter (fun ξ => ξ ∈ S6)).card ≤ 6 :=
                  le_trans (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)) hS6_card
                have hcR : (((Finset.range (3 ^ N)).filter (fun ξ => ξ ∈ S6)).card : ℝ) ≤ 6 := by exact_mod_cast hcle
                exact mul_le_mul_of_nonneg_right hcR (Real.rpow_nonneg (by norm_num) α)
      have hden_pos : 0 < fourierL1W N (wTheta N α) (nyqSpike N) := by
        have hξs_lt : ξs < 3 ^ N := (inv2Three N).val_lt
        have hξs_pos : 0 < ξs := by
          have := inv2Three_val_eq N (by omega); have := pow_pos (by decide : 0 < 3) N; omega
        have hξs_ne0 : ξs % 3 ^ N ≠ 0 := by rw [Nat.mod_eq_of_lt hξs_lt]; omega
        have hmag_pos : 0 < fMagSq N (nyqSpike N) ξs := by unfold fMagSq; rw [han.2.1, han.1]; norm_num
        have hd_pos : 0 < circDist3 N ξs := by
          have := han.2.2.2 ξs (ne_of_gt hmag_pos); have := pow_pos (by decide : 0 < 3) N; omega
        have hw_pos : 0 < wTheta N α ξs := by
          unfold wTheta; simp only [hξs_ne0, ↓reduceIte]
          exact Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hd_pos) (by positivity)) _
        have hle := Finset.single_le_sum (f := fun ξ => wTheta N α ξ * Real.sqrt (fMagSq N (nyqSpike N) ξ))
          (fun ξ _ => mul_nonneg (wTheta_nonneg N α ξ) (Real.sqrt_nonneg _)) (Finset.mem_range.mpr hξs_lt)
        unfold fourierL1W; linarith [mul_pos hw_pos (Real.sqrt_pos.mpr hmag_pos)]
      have hnum : (3 : ℝ) ^ (α * ((N + 1 : ℕ) : ℝ)) * (p / 4) ≤
          fourierL1W (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) := by
        unfold fourierL1W
        have hle := Finset.single_le_sum
          (f := fun ξ => wTheta (N + 1) α ξ * Real.sqrt (fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) ξ))
          (fun ξ _ => mul_nonneg (wTheta_nonneg (N + 1) α ξ) (Real.sqrt_nonneg _)) (h1_mem N)
        rw [hw_1_theta] at hle
        exact le_trans (mul_le_mul_of_nonneg_left hf1 (Real.rpow_nonneg (by norm_num) _)) hle
      rw [le_div_iff₀ hden_pos]
      have hpow_eq : (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) * (9 : ℝ) ^ α =
          (3 : ℝ) ^ (α * ((N + 1 : ℕ) : ℝ)) := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        congr 1; push_cast; ring
      calc (p / 24) * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) * fourierL1W N (wTheta N α) (nyqSpike N)
          ≤ (p / 24) * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) * (6 * (9 : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_left hden_ub (by positivity)
        _ = (p / 4) * ((3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) * (9 : ℝ) ^ α) := by ring
        _ = (3 : ℝ) ^ (α * ((N + 1 : ℕ) : ℝ)) * (p / 4) := by rw [hpow_eq]; ring
        _ ≤ fourierL1W (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) := hnum
    -- 3. L^2((1 + |ξ|)^{-α})
    have hL2_int : (p / 4) ^ 2 * (2 : ℝ) ^ (-α) * (3 : ℝ) ^ (α * ((N : ℝ) - 2)) ≤
        fourierL2SqW (N + 1) (wInt (N + 1) α) (stepOp3 p N (nyqSpike N)) /
          fourierL2SqW N (wInt N α) (nyqSpike N) := by
      have han := nyqSpike_fourier_anatomy N (by omega)
      have hden_ub : fourierL2SqW N (wInt N α) (nyqSpike N) ≤ (3 : ℝ) ^ (-α * ((N : ℝ) - 2)) := by
        unfold fourierL2SqW
        calc ∑ ξ ∈ Finset.range (3 ^ N), wInt N α ξ * fMagSq N (nyqSpike N) ξ
            ≤ ∑ ξ ∈ Finset.range (3 ^ N), (3 : ℝ) ^ (-α * ((N : ℝ) - 2)) * fMagSq N (nyqSpike N) ξ := by
              refine Finset.sum_le_sum (fun ξ _ => ?_)
              by_cases h0 : fMagSq N (nyqSpike N) ξ = 0
              · rw [h0, mul_zero, mul_zero]
              · refine mul_le_mul_of_nonneg_right ?_ (by unfold fMagSq; positivity)
                have hd := han.2.2.2 ξ h0
                have h3ge : (3 : ℝ) ^ ((N : ℝ) - 2) ≤ 1 + (circDist3 N ξ : ℝ) := by
                  have h1 : (3 : ℝ) ^ ((N : ℝ) - 2) = (3 : ℝ) ^ N / 9 := by
                    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast,
                      show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num]
                  have hdR : (3 : ℝ) ^ N ≤ 9 * (circDist3 N ξ : ℝ) := by exact_mod_cast hd
                  rw [h1]; linarith
                unfold wInt; split_ifs
                · exact Real.rpow_nonneg (by norm_num) _
                · have hr := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by norm_num) _) h3ge (by linarith : -α ≤ 0)
                  rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm ((N : ℝ) - 2) (-α)] at hr
          _ = (3 : ℝ) ^ (-α * ((N : ℝ) - 2)) * meanSq3 N (nyqSpike N) := by
                rw [← Finset.mul_sum, discrete_parseval_three]
          _ ≤ (3 : ℝ) ^ (-α * ((N : ℝ) - 2)) * 1 :=
                mul_le_mul_of_nonneg_left (hmean_le1 N) (Real.rpow_nonneg (by norm_num) _)
          _ = (3 : ℝ) ^ (-α * ((N : ℝ) - 2)) := mul_one _
      have hden_pos : 0 < fourierL2SqW N (wInt N α) (nyqSpike N) := by
        set ξs := (inv2Three N).val
        have hξs_lt : ξs < 3 ^ N := (inv2Three N).val_lt
        have hξs_pos : 0 < ξs := by
          have := inv2Three_val_eq N (by omega); have := pow_pos (by decide : 0 < 3) N; omega
        have hξs_ne0 : ξs % 3 ^ N ≠ 0 := by rw [Nat.mod_eq_of_lt hξs_lt]; omega
        have hmag_pos : 0 < fMagSq N (nyqSpike N) ξs := by unfold fMagSq; rw [han.2.1, han.1]; norm_num
        have hw_pos : 0 < wInt N α ξs := by
          unfold wInt; simp only [hξs_ne0, ↓reduceIte]; exact Real.rpow_pos_of_pos (by positivity) _
        have hle := Finset.single_le_sum (f := fun ξ => wInt N α ξ * fMagSq N (nyqSpike N) ξ)
          (fun ξ _ => mul_nonneg (wInt_nonneg N α ξ) (by unfold fMagSq; positivity)) (Finset.mem_range.mpr hξs_lt)
        unfold fourierL2SqW; linarith [mul_pos hw_pos hmag_pos]
      have hw1_int : wInt (N + 1) α 1 = (2 : ℝ) ^ (-α) := by
        unfold wInt; simp only [h1_ne0 N (by omega), ↓reduceIte, h1_dist N (by omega), Nat.cast_one]
        norm_num
      have hnum : (2 : ℝ) ^ (-α) * (p / 4) ^ 2 ≤
          fourierL2SqW (N + 1) (wInt (N + 1) α) (stepOp3 p N (nyqSpike N)) := by
        unfold fourierL2SqW
        have hle := Finset.single_le_sum (f := fun ξ => wInt (N + 1) α ξ * fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) ξ)
          (fun ξ _ => mul_nonneg (wInt_nonneg (N + 1) α ξ) (by unfold fMagSq; positivity)) (h1_mem N)
        rw [hw1_int] at hle
        exact le_trans (mul_le_mul_of_nonneg_left hf1_sq (Real.rpow_nonneg (by norm_num) _)) hle
      rw [le_div_iff₀ hden_pos]
      have hcancel : (3 : ℝ) ^ (α * ((N : ℝ) - 2)) * (3 : ℝ) ^ (-α * ((N : ℝ) - 2)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; ring_nf; exact Real.rpow_zero 3
      calc (p / 4) ^ 2 * (2 : ℝ) ^ (-α) * (3 : ℝ) ^ (α * ((N : ℝ) - 2)) *
              fourierL2SqW N (wInt N α) (nyqSpike N)
          ≤ (p / 4) ^ 2 * (2 : ℝ) ^ (-α) * (3 : ℝ) ^ (α * ((N : ℝ) - 2)) *
              (3 : ℝ) ^ (-α * ((N : ℝ) - 2)) := mul_le_mul_of_nonneg_left hden_ub (by positivity)
        _ = (2 : ℝ) ^ (-α) * (p / 4) ^ 2 := by rw [mul_assoc, hcancel]; ring
        _ ≤ fourierL2SqW (N + 1) (wInt (N + 1) α) (stepOp3 p N (nyqSpike N)) := hnum
    exact ⟨hL2_theta, hL1_theta, hL2_int⟩
  · intro p α C hp0 hp1 hα hC1
    rcases nyqSpike_stepOp3_low_freq_lb p hp0 hp1 with ⟨N0, hN0, hlb⟩
    rcases exists_nat_gt (Real.log C / (α * Real.log 3)) with ⟨M0, hM0⟩
    refine ⟨max N0 M0, le_trans hN0 (le_max_left _ _), fun N hN => ?_⟩
    have hN0_le : N0 ≤ N := le_trans (le_max_left _ _) hN
    have hM0_le : M0 ≤ N := le_trans (le_max_right _ _) hN
    have hN3 : 3 ≤ N := le_trans hN0 hN0_le
    have hf1 := hlb N hN0_le
    have hf1_sq : (p / 4) ^ 2 ≤ fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) 1 := by
      have h1 : (p / 4) ^ 2 ≤ Real.sqrt (fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) 1) ^ 2 := by
        nlinarith [div_pos hp0 (by norm_num : (0 : ℝ) < 4)]
      rwa [Real.sq_sqrt (by unfold fMagSq; positivity)] at h1
    have hC_le_3 : C ≤ (3 : ℝ) ^ (α * ((N + 1 : ℕ) : ℝ)) := by
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hM_lt : Real.log C / (α * Real.log 3) < ((N + 1 : ℕ) : ℝ) := by
        have h1 : (M0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hM0_le
        push_cast; linarith
      have hlog_lt : Real.log C < α * ((N + 1 : ℕ) : ℝ) * Real.log 3 := by
        have h1 := (div_lt_iff₀ (mul_pos hα hlog3)).mp hM_lt; linarith
      rw [← Real.exp_log (by linarith : 0 < C), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact le_of_lt (Real.exp_lt_exp.mpr (by linarith))
    have hw1_cap : wCap (N + 1) α C 1 = C := by
      unfold wCap; simp only [h1_ne0 N (by omega), ↓reduceIte, h1_dist N (by omega), Nat.cast_one]
      have h1 : (1 / (3 ^ (N + 1) : ℝ)) ^ (-α) = (3 : ℝ) ^ (α * ((N + 1 : ℕ) : ℝ)) := by
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
          ← Real.rpow_natCast 3 (N + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
      rw [h1, min_eq_right hC_le_3]
    have hden_ub : fourierL2SqW N (wCap N α C) (nyqSpike N) ≤ (9 : ℝ) ^ α := by
      have h1 : fourierL2SqW N (wCap N α C) (nyqSpike N) ≤ fourierL2SqW N (wTheta N α) (nyqSpike N) := by
        unfold fourierL2SqW; refine Finset.sum_le_sum (fun ξ _ => mul_le_mul_of_nonneg_right ?_ (by unfold fMagSq; positivity))
        unfold wCap wTheta; split_ifs
        · exact le_refl 0
        · exact min_le_left _ _
      exact le_trans h1 (hwTheta_ub N (by omega) α hα).1
    have hden_pos : 0 < fourierL2SqW N (wCap N α C) (nyqSpike N) := by
      have han := nyqSpike_fourier_anatomy N (by omega)
      set ξs := (inv2Three N).val
      have hξs_lt : ξs < 3 ^ N := (inv2Three N).val_lt
      have hξs_pos : 0 < ξs := by
        have := inv2Three_val_eq N (by omega); have := pow_pos (by decide : 0 < 3) N; omega
      have hξs_ne0 : ξs % 3 ^ N ≠ 0 := by rw [Nat.mod_eq_of_lt hξs_lt]; omega
      have hmag_pos : 0 < fMagSq N (nyqSpike N) ξs := by unfold fMagSq; rw [han.2.1, han.1]; norm_num
      have hd_pos : 0 < circDist3 N ξs := by
        have := han.2.2.2 ξs (ne_of_gt hmag_pos); have := pow_pos (by decide : 0 < 3) N; omega
      have hw_pos : 0 < wCap N α C ξs := by
        unfold wCap; simp only [hξs_ne0, ↓reduceIte]
        exact lt_min (Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hd_pos) (by positivity)) _) (by linarith)
      have hle := Finset.single_le_sum (f := fun ξ => wCap N α C ξ * fMagSq N (nyqSpike N) ξ)
        (fun ξ _ => mul_nonneg (wCap_nonneg N α C (by linarith) ξ) (by unfold fMagSq; positivity)) (Finset.mem_range.mpr hξs_lt)
      unfold fourierL2SqW; linarith [mul_pos hw_pos hmag_pos]
    have hnum : C * (p / 4) ^ 2 ≤ fourierL2SqW (N + 1) (wCap (N + 1) α C) (stepOp3 p N (nyqSpike N)) := by
      unfold fourierL2SqW
      have hle := Finset.single_le_sum (f := fun ξ => wCap (N + 1) α C ξ * fMagSq (N + 1) (stepOp3 p N (nyqSpike N)) ξ)
        (fun ξ _ => mul_nonneg (wCap_nonneg (N + 1) α C (by linarith) ξ) (by unfold fMagSq; positivity)) (h1_mem N)
      rw [hw1_cap] at hle
      exact le_trans (mul_le_mul_of_nonneg_left hf1_sq (by linarith)) hle
    rw [le_div_iff₀ hden_pos]
    have h9cancel : (9 : ℝ) ^ (-α) * (9 : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 9), neg_add_cancel, Real.rpow_zero]
    calc (p / 4) ^ 2 * (9 : ℝ) ^ (-α) * C * fourierL2SqW N (wCap N α C) (nyqSpike N)
        ≤ (p / 4) ^ 2 * (9 : ℝ) ^ (-α) * C * (9 : ℝ) ^ α := mul_le_mul_of_nonneg_left hden_ub (by positivity)
      _ = (p / 4) ^ 2 * C * ((9 : ℝ) ^ (-α) * (9 : ℝ) ^ α) := by ring
      _ = C * (p / 4) ^ 2 := by rw [h9cancel]; ring
      _ ≤ fourierL2SqW (N + 1) (wCap (N + 1) α C) (stepOp3 p N (nyqSpike N)) := hnum
  · intro N w c_min c_max f hbd
    unfold fourierL2SqW
    rw [← discrete_parseval_three N f, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum (fun ξ hξ => mul_le_mul_of_nonneg_right (hbd ξ hξ).1 (by unfold fMagSq; positivity)),
      Finset.sum_le_sum (fun ξ hξ => mul_le_mul_of_nonneg_right (hbd ξ hξ).2 (by unfold fMagSq; positivity))⟩



/-!
## Section 4: Exact Fourier Shell Identity (`[MH1]`), Universal `1`-Line Nyquist-Drift Phase Law &
## `3`-Way Blowup Anatomy (`[MH3C]` + `[MJ3B]`), & Exact Discrete Haar `2√2` Benchmark (`[MI3B]`)
-/

/-- Exact `q`-adic `γ`-tilted active-branch probability `p_q(γ) = 1 / (1 + q^(1 - γ))`. -/
noncomputable def pTiltQ (q : ℕ) (γ : ℝ) : ℝ :=
  1 / (1 + (q : ℝ) ^ (1 - γ))

/-- Exact mean `2`-adic valuation drift `E[v] = 1 / p + v_min - 1`. -/
noncomputable def driftMean (v_min : ℕ) (p : ℝ) : ℝ :=
  1 / p + (v_min : ℝ) - 1

/-- Exact Nyquist threshold `log_2(q) = log(q) / log(2)`. -/
noncomputable def nyquistLog (q : ℕ) : ℝ :=
  Real.log (q : ℝ) / Real.log 2

/-- Exact `0`-alias `θ^{-α}` Lyapunov multiplier `M_q(v_min, p, α) = q^α p 2^α / (2^(v_min α) (2^α - (1 - p)))`. -/
noncomputable def zeroAliasMult (q v_min : ℕ) (p α : ℝ) : ℝ :=
  (q : ℝ) ^ α * p * (2 : ℝ) ^ α / ((2 : ℝ) ^ ((v_min : ℝ) * α) * ((2 : ℝ) ^ α - (1 - p)))

/-- Exact `q`-adic renewal eigenvalue `α_q(p) = q * p / (2 - p)` (`= 1` at `q = 3, p = 1/2`). -/
noncomputable def alphaRenewal (q : ℕ) (p : ℝ) : ℝ :=
  (q : ℝ) * p / (2 - p)

/-- Exact discrete Haar mean of `θ^{-1/2} = (|ξ|_N / 3^N)^{-1/2}` over `1 ≤ ξ < 3^N`. -/
noncomputable def haarMeanHalf (N : ℕ) : ℝ :=
  ((3 ^ N : ℝ)⁻¹) * ∑ ξ ∈ Finset.Ico 1 (3 ^ N), ((circDist3 N ξ : ℝ) / (3 ^ N : ℝ)) ^ (-(1 / 2 : ℝ))

private lemma fCos_projMod3_eq_zero (L : ℕ) (g : ZMod (3 ^ L) → ℝ) (ξ : ℕ) (hξ : ξ % 3 ≠ 0) :
    fCos (L + 1) (fun y => g (projMod3 L y)) ξ = 0 := by
  unfold fCos
  rw [sum_zmod_eq_sum_fiber]
  have hzero : ∀ x : ZMod (3 ^ L),
      ∑ j ∈ Finset.range 3,
        g (projMod3 L (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))) *
        Real.cos (2 * Real.pi * ((ξ * (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val : ℕ) : ℝ) /
          (3 ^ (L + 1) : ℝ)) = 0 := by
    intro x
    have hpt : ∀ j ∈ Finset.range 3,
        g (projMod3 L (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))) *
        Real.cos (2 * Real.pi * ((ξ * (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val : ℕ) : ℝ) /
          (3 ^ (L + 1) : ℝ)) =
        g x * Real.cos (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ) +
          2 * Real.pi * ((j : ℝ) * (ξ : ℝ)) / 3) := by
      intro j _
      rw [projMod3_fiber_lift]; congr 1
      have hmod : (ξ * (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val) % 3 ^ (L + 1) =
          (ξ * (x.val + j * 3 ^ L)) % 3 ^ (L + 1) := by
        rw [ZMod.val_natCast, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hc := cos_angle_mod_eq (3 ^ (L + 1)) _ _ (pow_pos (by decide) (L + 1)) hmod
      have hcast : ((3 ^ (L + 1) : ℕ) : ℝ) = (3 ^ (L + 1) : ℝ) := by push_cast; rfl
      rw [hcast] at hc; rw [hc]; congr 1
      push_cast; rw [pow_succ' (3 : ℝ) L]
      have h3ne : (3 : ℝ) ^ L ≠ 0 := by positivity
      field_simp [h3ne]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hnd : ¬ ((3 : ℕ) : ℤ) ∣ (ξ : ℤ) := by intro h; have : 3 ∣ ξ := Int.ofNat_dvd.mp h; omega
    have hdir := sum_cos_shift_dirichlet 3 (by decide) (ξ : ℤ) hnd
      (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ))
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hdir; simp only [Int.cast_natCast] at hdir
    rw [hdir, mul_zero]
  rw [Finset.sum_eq_zero (fun x _ => hzero x), mul_zero]

private lemma fSin_projMod3_eq_zero (L : ℕ) (g : ZMod (3 ^ L) → ℝ) (ξ : ℕ) (hξ : ξ % 3 ≠ 0) :
    fSin (L + 1) (fun y => g (projMod3 L y)) ξ = 0 := by
  unfold fSin
  rw [sum_zmod_eq_sum_fiber]
  have hzero : ∀ x : ZMod (3 ^ L),
      ∑ j ∈ Finset.range 3,
        g (projMod3 L (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))) *
        Real.sin (2 * Real.pi * ((ξ * (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val : ℕ) : ℝ) /
          (3 ^ (L + 1) : ℝ)) = 0 := by
    intro x
    have hpt : ∀ j ∈ Finset.range 3,
        g (projMod3 L (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))) *
        Real.sin (2 * Real.pi * ((ξ * (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val : ℕ) : ℝ) /
          (3 ^ (L + 1) : ℝ)) =
        g x * Real.sin (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ) +
          2 * Real.pi * ((j : ℝ) * (ξ : ℝ)) / 3) := by
      intro j _
      rw [projMod3_fiber_lift]; congr 1
      have hmod : (ξ * (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val) % 3 ^ (L + 1) =
          (ξ * (x.val + j * 3 ^ L)) % 3 ^ (L + 1) := by
        rw [ZMod.val_natCast, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hs := sin_angle_mod_eq (3 ^ (L + 1)) _ _ (pow_pos (by decide) (L + 1)) hmod
      have hcast : ((3 ^ (L + 1) : ℕ) : ℝ) = (3 ^ (L + 1) : ℝ) := by push_cast; rfl
      rw [hcast] at hs; rw [hs]; congr 1
      push_cast; rw [pow_succ' (3 : ℝ) L]
      have h3ne : (3 : ℝ) ^ L ≠ 0 := by positivity
      field_simp [h3ne]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hnd : ¬ ((3 : ℕ) : ℤ) ∣ (ξ : ℤ) := by intro h; have : 3 ∣ ξ := Int.ofNat_dvd.mp h; omega
    have hdir := sum_sin_shift_dirichlet 3 (by decide) (ξ : ℤ) hnd
      (2 * Real.pi * ((ξ * x.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ))
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hdir; simp only [Int.cast_natCast] at hdir
    rw [hdir, mul_zero]
  rw [Finset.sum_eq_zero (fun x _ => hzero x), mul_zero]

private lemma sum_Ico_telescope (g : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Ico 1 (K + 1), (g k - g (k - 1)) = g K - g 0 := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]; simp

private lemma sum_Ico_telescope_shift (g : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Ico 1 (K + 1), (g (k + 1) - g k) = g (K + 1) - g 1 := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]; ring

private lemma nyquistLog_three_bounds : 1 < nyquistLog 3 ∧ nyquistLog 3 < 2 := by
  unfold nyquistLog; simp only [Nat.cast_ofNat]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log 3 < Real.log ((2 : ℝ) ^ (2 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2; push_cast at h2
  exact ⟨(one_lt_div hlog2).mpr h1, (div_lt_iff₀ hlog2).mpr (by linarith)⟩

private lemma nyquistLog_five_bounds : 2 < nyquistLog 5 ∧ nyquistLog 5 < 3 := by
  unfold nyquistLog; simp only [Nat.cast_ofNat]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log 5 < Real.log ((2 : ℝ) ^ (3 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1 h2; push_cast at h1 h2
  exact ⟨(lt_div_iff₀ hlog2).mpr (by linarith), (div_lt_iff₀ hlog2).mpr (by linarith)⟩

private lemma haarMeanHalf_bounds (N : ℕ) (hN : 1 ≤ N) :
    2 * Real.sqrt 2 * (1 - 2 / Real.sqrt (3 ^ N)) ≤ 2 * Real.sqrt 2 - 4 / Real.sqrt (3 ^ N) ∧
    2 * Real.sqrt 2 - 4 / Real.sqrt (3 ^ N) ≤ haarMeanHalf N ∧
    haarMeanHalf N < 2 * Real.sqrt 2 := by
  set M := 3 ^ N
  have hM3 : 3 ≤ M := by
    have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN; simpa using this
  have hodd := three_pow_odd N
  set K := (M - 1) / 2
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have h2K : 2 * K + 1 = M := by dsimp only [K]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsqrtM_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- First inequality: 2√2 * (1 - 2 / √M) ≤ 2√2 - 4 / √M
  have hcomp : 2 * Real.sqrt 2 * (1 - 2 / Real.sqrt (3 ^ N)) ≤ 2 * Real.sqrt 2 - 4 / Real.sqrt (3 ^ N) := by
    have h1 : (4 : ℝ) / Real.sqrt (3 ^ N) ≤ 4 * Real.sqrt 2 / Real.sqrt (3 ^ N) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      nlinarith
    have h2 : 2 * Real.sqrt 2 * (1 - 2 / Real.sqrt (3 ^ N)) =
        2 * Real.sqrt 2 - 4 * Real.sqrt 2 / Real.sqrt (3 ^ N) := by ring
    linarith
  -- Fold Ico 1 M into 2 * ∑_{k=1}^K (k / M)^(-1/2)
  have hfold : haarMeanHalf N =
      (2 / Real.sqrt (M : ℝ)) * ∑ k ∈ Finset.Ico 1 (K + 1), (Real.sqrt (k : ℝ))⁻¹ := by
    unfold haarMeanHalf
    have hpart : Finset.Ico 1 M = Finset.Ico 1 (K + 1) ∪ Finset.Ico (K + 1) M := by
      ext ξ; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 (K + 1)) (Finset.Ico (K + 1) M) := by
      rw [Finset.disjoint_left]; intro ξ h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    have hL : ∑ ξ ∈ Finset.Ico 1 (K + 1), ((circDist3 N ξ : ℝ) / (3 ^ N : ℝ)) ^ (-(1 / 2 : ℝ)) =
        ∑ k ∈ Finset.Ico 1 (K + 1), Real.sqrt (M : ℝ) * (Real.sqrt (k : ℝ))⁻¹ := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk_ge : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_lt : k < K + 1 := (Finset.mem_Ico.mp hk).2
      have hcd : circDist3 N k = k := by
        unfold circDist3; rw [Nat.mod_eq_of_lt (by omega : k < 3 ^ N)]; omega
      rw [hcd]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_eq : (3 ^ N : ℝ) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
      rw [hM_eq, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (le_of_lt hk_pos),
        inv_div, div_eq_mul_inv]
    have hR : ∑ ξ ∈ Finset.Ico (K + 1) M, ((circDist3 N ξ : ℝ) / (3 ^ N : ℝ)) ^ (-(1 / 2 : ℝ)) =
        ∑ k ∈ Finset.Ico 1 (K + 1), Real.sqrt (M : ℝ) * (Real.sqrt (k : ℝ))⁻¹ := by
      symm
      refine Finset.sum_bij (fun k _ => M - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro ξ hξ; simp only [Finset.mem_Ico] at hξ
        exact ⟨M - ξ, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk_ge : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_lt : k < K + 1 := (Finset.mem_Ico.mp hk).2
        have hcd : circDist3 N (M - k) = k := by
          unfold circDist3; rw [Nat.mod_eq_of_lt (by omega : M - k < 3 ^ N)]; omega
        rw [hcd]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hM_eq : (3 ^ N : ℝ) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
        rw [hM_eq, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (le_of_lt hk_pos),
          inv_div, div_eq_mul_inv]
    have hM_eq : (3 ^ N : ℝ) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    have hM_c : M = 3 ^ N := rfl
    rw [← hM_c, hpart, Finset.sum_union hdisj, hL, hR, ← two_mul, ← Finset.mul_sum, hM_eq]
    have hsc : (M : ℝ)⁻¹ * 2 * Real.sqrt (M : ℝ) = 2 / Real.sqrt (M : ℝ) := by
      field_simp [hsqrtM_ne, ne_of_gt hM_pos]
      nlinarith [Real.sq_sqrt (le_of_lt hM_pos)]
    rw [← mul_assoc, ← mul_assoc, hsc]
  -- Exact telescoping upper bound: ∑_{k=1}^K 1/√k < 2√K
  have hsum_ub : ∑ k ∈ Finset.Ico 1 (K + 1), (Real.sqrt (k : ℝ))⁻¹ < 2 * Real.sqrt (K : ℝ) := by
    have hne : (Finset.Ico 1 (K + 1)).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩⟩
    have hlt : ∑ k ∈ Finset.Ico 1 (K + 1), (Real.sqrt (k : ℝ))⁻¹ <
        ∑ k ∈ Finset.Ico 1 (K + 1), (2 * Real.sqrt (k : ℝ) - 2 * Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty hne (fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hlt_s : Real.sqrt ((k - 1 : ℕ) : ℝ) < Real.sqrt (k : ℝ) :=
        Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k - 1 < k))
      have hsq_diff : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hk1]
        push_cast; ring
      have hsum_pos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by
        linarith [Real.sqrt_nonneg ((k - 1 : ℕ) : ℝ)]
      have hprod : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by nlinarith
      have hgt : 1 < (2 * Real.sqrt (k : ℝ) - 2 * Real.sqrt ((k - 1 : ℕ) : ℝ)) * Real.sqrt (k : ℝ) := by
        have hdiff_pos : 0 < Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) := by linarith
        nlinarith
      exact (inv_lt_iff_one_lt_mul₀ hsk_pos).mpr (by linarith)
    have htel := sum_Ico_telescope (fun n => 2 * Real.sqrt (n : ℝ)) K
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, sub_zero] at htel
    linarith
  -- Exact telescoping lower bound: 2(√(K+1) - 1) ≤ ∑_{k=1}^K 1/√k
  have hsum_lb : 2 * (Real.sqrt ((K + 1 : ℕ) : ℝ) - 1) ≤
      ∑ k ∈ Finset.Ico 1 (K + 1), (Real.sqrt (k : ℝ))⁻¹ := by
    have hle : ∑ k ∈ Finset.Ico 1 (K + 1), (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) ≤
        ∑ k ∈ Finset.Ico 1 (K + 1), (Real.sqrt (k : ℝ))⁻¹ := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hlt_s : Real.sqrt (k : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k < k + 1))
      have hsq_diff : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
      have hprod : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by nlinarith
      have hle1 : (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) ≤ 1 := by
        have hdiff_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by linarith
        nlinarith
      rw [← one_div, le_div_iff₀ hsk_pos]; exact hle1
    have htel := sum_Ico_telescope_shift (fun n => 2 * Real.sqrt (n : ℝ)) K
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at htel
    linarith
  -- Combine into exact sharp sandwich!
  have hM_eq : (3 ^ N : ℝ) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
  refine ⟨hcomp, ?_, ?_⟩
  · rw [hfold, hM_eq]
    have hK1_ge : (M : ℝ) / 2 ≤ ((K + 1 : ℕ) : ℝ) := by
      have : M ≤ 2 * (K + 1) := by omega
      have hR : (M : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hsq_ge : Real.sqrt (M : ℝ) / Real.sqrt 2 ≤ Real.sqrt ((K + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_div (le_of_lt hM_pos)]; exact Real.sqrt_le_sqrt hK1_ge
    have hstep1 : 2 * (Real.sqrt (M : ℝ) / Real.sqrt 2 - 1) ≤
        ∑ k ∈ Finset.Ico 1 (K + 1), (Real.sqrt (k : ℝ))⁻¹ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ 2 / Real.sqrt (M : ℝ))
    have hsimp : (2 / Real.sqrt (M : ℝ)) * (2 * (Real.sqrt (M : ℝ) / Real.sqrt 2 - 1)) =
        2 * Real.sqrt 2 - 4 / Real.sqrt (M : ℝ) := by
      have h2eq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
      field_simp [hsqrtM_ne, ne_of_gt hsqrt2_pos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · rw [hfold]
    have hK_lt : (K : ℝ) < (M : ℝ) / 2 := by
      have : 2 * K < M := by omega
      have hR : 2 * (K : ℝ) < (M : ℝ) := by exact_mod_cast this
      linarith
    have hsq_lt : Real.sqrt (K : ℝ) < Real.sqrt (M : ℝ) / Real.sqrt 2 := by
      rw [← Real.sqrt_div (le_of_lt hM_pos)]
      exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hK_lt
    have hstep : ∑ k ∈ Finset.Ico 1 (K + 1), (Real.sqrt (k : ℝ))⁻¹ <
        2 * (Real.sqrt (M : ℝ) / Real.sqrt 2) := by linarith
    have hmul := mul_lt_mul_of_pos_left hstep (by positivity : 0 < 2 / Real.sqrt (M : ℝ))
    have hsimp : (2 / Real.sqrt (M : ℝ)) * (2 * (Real.sqrt (M : ℝ) / Real.sqrt 2)) =
        2 * Real.sqrt 2 := by
      field_simp [hsqrtM_ne, ne_of_gt hsqrt2_pos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

/-- **Theorem 4.1 (`[MH1]` + `[MH3C]` + `[MI3B]` + `[MJ3B]` — Exact Fourier Shell Identity,
Universal `1`-Line Nyquist-Drift Phase Law, `3`-Way Blowup Anatomy, & Exact Discrete Haar `2√2` Benchmark)**:
1. **Exact Fourier Shell Identity (`∀ v_min, p, L, ξ` with `ξ % 3 ≠ 0`, incl. `ξ = 2 ^ k`)**:
   `fCos (L + 1) (hP3 v_min p (L + 1)) ξ = fCos (L + 1) (deltaYP3 v_min p L) ξ`,
   `fSin` equal, AND `fMagSq` equal (zero leakage from `hP3 L ∘ projMod3 L` onto any non-multiple of `3`!);
2. **`TRUE` (`v_min = 1, q = 3`) & `V ≥ 2` (`v_min = 2, q = 3`) Super-Nyquist + Pointwise `L^2`-Subcritical**:
   - `∀ γ ≤ 1`: `nyquistLog 3 < driftMean 1 (pTiltQ 3 γ)`, `nyquistLog 3 < driftMean 2 (pTiltQ 3 γ)`,
     `3 * pTiltQ 3 γ ^ 2 ≤ 3 / 4`, `alphaRenewal 3 (pTiltQ 3 γ) ≤ 1` (with `= 1` at `γ = 1` and `< 1` for `γ < 1`);
   - Exact `0`-alias `θ^{-1/2}` Lyapunov contraction:
     `zeroAliasMult 3 1 (1 / 2) (1 / 2) < 1` AND `zeroAliasMult 3 2 (1 / 2) (1 / 2) < 7 / 10`;
3. **`SHIFT` (`v_min = 0, q = 3, γ = 1`, `p = 1/2`) Pointwise `L^2`-Subcritical YET Sub-Nyquist Blowup**:
   - `3 * (1 / 2 : ℝ) ^ 2 = 3 / 4 < 1` AND `alphaRenewal 3 (1 / 2) = 1`;
   - YET `driftMean 0 (1 / 2) = 1 < nyquistLog 3` AND `∀ α > 0, 1 < zeroAliasMult 3 0 (1 / 2) α`!
4. **`5x + 1` (`v_min = 1, q = 5`) Exact Dual Phase Crossings & Intermediate Window**:
   - Exact `L^2`-criticality crossing `γ_c = 1 - Real.log 2 / Real.log 5`:
     `∀ γ : ℝ, alphaRenewal 5 (pTiltQ 5 γ) < 1 ↔ γ < γ_c`;
   - Exact Nyquist crossing `γ_* = 1 - Real.log (nyquistLog 5 - 1) / Real.log 5`:
     `∀ γ : ℝ, nyquistLog 5 < driftMean 1 (pTiltQ 5 γ) ↔ γ < γ_*`;
   - Strict ordering `γ_c < γ_*` (creating the super-Nyquist YET `L^2`-supercritical window `(γ_c, γ_*)`!);
   - Explicit witnesses: at `γ = 1 / 2`, `nyquistLog 5 < driftMean 1 (pTiltQ 5 (1 / 2))`,
     `5 * pTiltQ 5 (1 / 2) ^ 2 < 1`, AND `alphaRenewal 5 (pTiltQ 5 (1 / 2)) < 1`;
     at `γ = 1`, `driftMean 1 (pTiltQ 5 1) = 2 < nyquistLog 5`, `5 * pTiltQ 5 1 ^ 2 = 5 / 4 > 1`,
     AND `alphaRenewal 5 (pTiltQ 5 1) = 5 / 3 > 1`!
5. **Exact Discrete Haar `θ^{-1/2}` Benchmark (`∀ N ≥ 1`)**:
   `2 * Real.sqrt 2 * (1 - 2 / Real.sqrt (3 ^ N)) ≤ 2 * Real.sqrt 2 - 4 / Real.sqrt (3 ^ N) ∧
    2 * Real.sqrt 2 - 4 / Real.sqrt (3 ^ N) ≤ haarMeanHalf N ∧ haarMeanHalf N < 2 * Real.sqrt 2`! -/
theorem exact_fourier_shell_identity_nyquist_drift_phase_law_haar_benchmark_and_three_way_blowup :
    (∀ (v_min : ℕ) (p : ℝ) (L ξ : ℕ), ξ % 3 ≠ 0 →
      fCos (L + 1) (hP3 v_min p (L + 1)) ξ = fCos (L + 1) (deltaYP3 v_min p L) ξ ∧
      fSin (L + 1) (hP3 v_min p (L + 1)) ξ = fSin (L + 1) (deltaYP3 v_min p L) ξ ∧
      fMagSq (L + 1) (hP3 v_min p (L + 1)) ξ = fMagSq (L + 1) (deltaYP3 v_min p L) ξ) ∧
    (∀ (v_min : ℕ) (p : ℝ) (L k : ℕ),
      fMagSq (L + 1) (hP3 v_min p (L + 1)) (2 ^ k) = fMagSq (L + 1) (deltaYP3 v_min p L) (2 ^ k)) ∧
    ((∀ γ : ℝ, γ ≤ 1 →
      nyquistLog 3 < driftMean 1 (pTiltQ 3 γ) ∧
      nyquistLog 3 < driftMean 2 (pTiltQ 3 γ) ∧
      3 * pTiltQ 3 γ ^ 2 ≤ 3 / 4 ∧
      alphaRenewal 3 (pTiltQ 3 γ) ≤ 1) ∧
      alphaRenewal 3 (pTiltQ 3 1) = 1 ∧
      (∀ γ : ℝ, γ < 1 → alphaRenewal 3 (pTiltQ 3 γ) < 1) ∧
      zeroAliasMult 3 1 (1 / 2) (1 / 2) < 1 ∧
      zeroAliasMult 3 2 (1 / 2) (1 / 2) < 7 / 10) ∧
    (3 * (1 / 2 : ℝ) ^ 2 = 3 / 4 ∧
      alphaRenewal 3 (1 / 2) = 1 ∧
      driftMean 0 (1 / 2) = 1 ∧
      driftMean 0 (1 / 2) < nyquistLog 3 ∧
      ∀ α : ℝ, 0 < α → 1 < zeroAliasMult 3 0 (1 / 2) α) ∧
    (let γc := 1 - Real.log 2 / Real.log 5
      let γs := 1 - Real.log (nyquistLog 5 - 1) / Real.log 5
      (∀ γ : ℝ, alphaRenewal 5 (pTiltQ 5 γ) < 1 ↔ γ < γc) ∧
      (∀ γ : ℝ, nyquistLog 5 < driftMean 1 (pTiltQ 5 γ) ↔ γ < γs) ∧
      γc < γs ∧
      nyquistLog 5 < driftMean 1 (pTiltQ 5 (1 / 2)) ∧
      5 * pTiltQ 5 (1 / 2) ^ 2 < 1 ∧
      alphaRenewal 5 (pTiltQ 5 (1 / 2)) < 1 ∧
      driftMean 1 (pTiltQ 5 1) = 2 ∧
      driftMean 1 (pTiltQ 5 1) < nyquistLog 5 ∧
      5 * pTiltQ 5 1 ^ 2 = 5 / 4 ∧
      alphaRenewal 5 (pTiltQ 5 1) = 5 / 3) ∧
    (∀ N : ℕ, 1 ≤ N →
      2 * Real.sqrt 2 * (1 - 2 / Real.sqrt (3 ^ N)) ≤ 2 * Real.sqrt 2 - 4 / Real.sqrt (3 ^ N) ∧
      2 * Real.sqrt 2 - 4 / Real.sqrt (3 ^ N) ≤ haarMeanHalf N ∧
      haarMeanHalf N < 2 * Real.sqrt 2) := by
  have hshell : ∀ (v_min : ℕ) (p : ℝ) (L ξ : ℕ), ξ % 3 ≠ 0 →
      fCos (L + 1) (hP3 v_min p (L + 1)) ξ = fCos (L + 1) (deltaYP3 v_min p L) ξ ∧
      fSin (L + 1) (hP3 v_min p (L + 1)) ξ = fSin (L + 1) (deltaYP3 v_min p L) ξ ∧
      fMagSq (L + 1) (hP3 v_min p (L + 1)) ξ = fMagSq (L + 1) (deltaYP3 v_min p L) ξ := by
    intro v_min p L ξ hξ
    have hcos_sub : fCos (L + 1) (deltaYP3 v_min p L) ξ =
        fCos (L + 1) (hP3 v_min p (L + 1)) ξ -
          fCos (L + 1) (fun y => hP3 v_min p L (projMod3 L y)) ξ := by
      unfold fCos deltaYP3
      have hpt : ∀ y : ZMod (3 ^ (L + 1)),
          (hP3 v_min p (L + 1) y - hP3 v_min p L (projMod3 L y)) *
            Real.cos (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
          hP3 v_min p (L + 1) y * Real.cos (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) -
          hP3 v_min p L (projMod3 L y) * Real.cos (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_sub_distrib, mul_sub]
    have hsin_sub : fSin (L + 1) (deltaYP3 v_min p L) ξ =
        fSin (L + 1) (hP3 v_min p (L + 1)) ξ -
          fSin (L + 1) (fun y => hP3 v_min p L (projMod3 L y)) ξ := by
      unfold fSin deltaYP3
      have hpt : ∀ y : ZMod (3 ^ (L + 1)),
          (hP3 v_min p (L + 1) y - hP3 v_min p L (projMod3 L y)) *
            Real.sin (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) =
          hP3 v_min p (L + 1) y * Real.sin (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) -
          hP3 v_min p L (projMod3 L y) * Real.sin (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ)) :=
        fun _ => by ring
      rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_sub_distrib, mul_sub]
    rw [fCos_projMod3_eq_zero L (hP3 v_min p L) ξ hξ, sub_zero] at hcos_sub
    rw [fSin_projMod3_eq_zero L (hP3 v_min p L) ξ hξ, sub_zero] at hsin_sub
    refine ⟨hcos_sub.symm, hsin_sub.symm, ?_⟩
    unfold fMagSq; rw [hcos_sub, hsin_sub]
  refine ⟨hshell, fun v_min p L k => (hshell v_min p L (2 ^ k) (two_pow_mod3_ne_zero k)).2.2,
    ?_, ?_, ?_, haarMeanHalf_bounds⟩
  · -- Part 2: TRUE & V ≥ 2
    have hnyq3 := nyquistLog_three_bounds
    have hp3_eq : ∀ γ : ℝ, 1 / pTiltQ 3 γ = 1 + (3 : ℝ) ^ (1 - γ) := fun γ => by
      unfold pTiltQ; simp
    have halpha3_eq : ∀ γ : ℝ, alphaRenewal 3 (pTiltQ 3 γ) = 3 / (1 + 2 * (3 : ℝ) ^ (1 - γ)) := fun γ => by
      unfold alphaRenewal pTiltQ; simp only [Nat.cast_ofNat]
      have hpos : (0 : ℝ) < 1 + (3 : ℝ) ^ (1 - γ) := by
        have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 - γ); linarith
      have hne1 : 1 + (3 : ℝ) ^ (1 - γ) ≠ 0 := ne_of_gt hpos
      have hne2 : 1 + 2 * (3 : ℝ) ^ (1 - γ) ≠ 0 := by
        have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 - γ); linarith
      have hsub : 2 - 1 / (1 + (3 : ℝ) ^ (1 - γ)) = (1 + 2 * (3 : ℝ) ^ (1 - γ)) / (1 + (3 : ℝ) ^ (1 - γ)) := by
        field_simp [hne1]; ring
      rw [hsub]; field_simp [hne1, hne2]
    have hgamma_le : ∀ γ : ℝ, γ ≤ 1 →
        nyquistLog 3 < driftMean 1 (pTiltQ 3 γ) ∧
        nyquistLog 3 < driftMean 2 (pTiltQ 3 γ) ∧
        3 * pTiltQ 3 γ ^ 2 ≤ 3 / 4 ∧
        alphaRenewal 3 (pTiltQ 3 γ) ≤ 1 := by
      intro γ hγ
      have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ (1 - γ) := Real.one_le_rpow (by norm_num) (by linarith)
      have hd1 : driftMean 1 (pTiltQ 3 γ) = 1 + (3 : ℝ) ^ (1 - γ) := by
        unfold driftMean; rw [hp3_eq]; simp only [Nat.cast_one]; ring
      have hd2 : driftMean 2 (pTiltQ 3 γ) = 2 + (3 : ℝ) ^ (1 - γ) := by
        unfold driftMean; rw [hp3_eq]; simp only [Nat.cast_ofNat]; ring
      have hp_le : pTiltQ 3 γ ≤ 1 / 2 := by
        unfold pTiltQ; simp only [Nat.cast_ofNat]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hp_pos : 0 < pTiltQ 3 γ := by unfold pTiltQ; positivity
      refine ⟨by linarith, by linarith, by nlinarith, ?_⟩
      rw [halpha3_eq, div_le_one (by linarith)]; linarith
    have ha1 : alphaRenewal 3 (pTiltQ 3 1) = 1 := by
      rw [halpha3_eq]; simp; norm_num
    have ha_lt : ∀ γ : ℝ, γ < 1 → alphaRenewal 3 (pTiltQ 3 γ) < 1 := by
      intro γ hγ
      have h3gt : (1 : ℝ) < (3 : ℝ) ^ (1 - γ) := Real.one_lt_rpow (by norm_num) (by linarith)
      rw [halpha3_eq, div_lt_one (by linarith)]; linarith
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hM_true : zeroAliasMult 3 1 (1 / 2) (1 / 2) < 1 := by
      unfold zeroAliasMult
      simp only [Nat.cast_ofNat, Nat.cast_one, one_mul]
      rw [← Real.sqrt_eq_rpow 3, ← Real.sqrt_eq_rpow 2]
      have hden_pos : 0 < Real.sqrt 2 * (Real.sqrt 2 - (1 - 1 / 2)) := by
        have hgt1 : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        nlinarith
      rw [div_lt_one hden_pos]
      have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
        have h2 : (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h2]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hkey : Real.sqrt 3 < 2 * Real.sqrt 2 - 1 := by nlinarith
      nlinarith
    have hM_v2 : zeroAliasMult 3 2 (1 / 2) (1 / 2) < 7 / 10 := by
      unfold zeroAliasMult
      simp only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
        ← Real.sqrt_eq_rpow 3, ← Real.sqrt_eq_rpow 2]
      have hgt1 : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hden_pos : 0 < 2 * (Real.sqrt 2 - (1 - 1 / 2)) := by linarith
      rw [div_lt_iff₀ hden_pos]
      -- Goal: √3 * (1/2) * √2 < 7/10 * (2 * (√2 - 1/2))
      -- Multiply both sides by √2: √3 < 7/10 * (4 - √2) ⇔ 10√3 + 7√2 < 28
      have hs3_lt : Real.sqrt 3 < 7 / 4 := by
        have h1 : (Real.sqrt 3) ^ 2 < (7 / 4 : ℝ) ^ 2 := by rw [hsq3]; norm_num
        nlinarith
      have hs2_lt : Real.sqrt 2 < 142 / 100 := by
        have h1 : (Real.sqrt 2) ^ 2 < (142 / 100 : ℝ) ^ 2 := by rw [hsq2]; norm_num
        nlinarith
      have h10 : 10 * Real.sqrt 3 + 7 * Real.sqrt 2 < 28 := by linarith
      have hmul : Real.sqrt 3 * Real.sqrt 2 * Real.sqrt 2 <
          (7 / 5 * (2 * Real.sqrt 2 - 1)) * Real.sqrt 2 := by nlinarith
      nlinarith
    exact ⟨hgamma_le, ha1, ha_lt, hM_true, hM_v2⟩
  · -- Part 3: SHIFT
    have hnyq3 := nyquistLog_three_bounds
    have ha : alphaRenewal 3 (1 / 2) = 1 := by unfold alphaRenewal; norm_num
    have hd : driftMean 0 (1 / 2) = 1 := by unfold driftMean; norm_num
    refine ⟨by norm_num, ha, hd, by linarith, fun α hα => ?_⟩
    unfold zeroAliasMult
    simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul]
    have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    have hden_pos : 0 < (2 : ℝ) ^ α - (1 - 1 / 2) := by linarith
    rw [one_lt_div hden_pos]
    have h4lt6 : (2 : ℝ) ^ α * (2 : ℝ) ^ α < (3 : ℝ) ^ α * (2 : ℝ) ^ α := by
      have h32 : (2 : ℝ) ^ α < (3 : ℝ) ^ α := Real.rpow_lt_rpow (by norm_num) (by norm_num) hα
      exact mul_lt_mul_of_pos_right h32 (by linarith)
    nlinarith [sq_nonneg ((2 : ℝ) ^ α - 1)]
  · -- Part 4: 5x + 1 dual phase crossings & witnesses
    have hnyq5 := nyquistLog_five_bounds
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h5eq : ∀ γ : ℝ, alphaRenewal 5 (pTiltQ 5 γ) = 5 / (1 + 2 * (5 : ℝ) ^ (1 - γ)) := fun γ => by
      unfold alphaRenewal pTiltQ; simp only [Nat.cast_ofNat]
      have h5p := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) (1 - γ)
      have hne1 : 1 + (5 : ℝ) ^ (1 - γ) ≠ 0 := by linarith
      have hne2 : 1 + 2 * (5 : ℝ) ^ (1 - γ) ≠ 0 := by linarith
      have hsub : 2 - 1 / (1 + (5 : ℝ) ^ (1 - γ)) = (1 + 2 * (5 : ℝ) ^ (1 - γ)) / (1 + (5 : ℝ) ^ (1 - γ)) := by
        field_simp [hne1]; ring
      rw [hsub]; field_simp [hne1, hne2]
    have hd5eq : ∀ γ : ℝ, driftMean 1 (pTiltQ 5 γ) = 1 + (5 : ℝ) ^ (1 - γ) := fun γ => by
      unfold driftMean pTiltQ; simp
    have hiff_c : ∀ γ : ℝ, alphaRenewal 5 (pTiltQ 5 γ) < 1 ↔ γ < 1 - Real.log 2 / Real.log 5 := by
      intro γ
      have h5p := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) (1 - γ)
      rw [h5eq, div_lt_one (by linarith)]
      constructor
      · intro h
        have h2lt : (2 : ℝ) < (5 : ℝ) ^ (1 - γ) := by linarith
        have hlg := Real.log_lt_log (by norm_num) h2lt
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at hlg
        have hdiv : Real.log 2 / Real.log 5 < 1 - γ := (div_lt_iff₀ hlog5).mpr (by linarith)
        linarith
      · intro h
        have hdiv : Real.log 2 / Real.log 5 < 1 - γ := by linarith
        have hmul : Real.log 2 < (1 - γ) * Real.log 5 := (div_lt_iff₀ hlog5).mp hdiv
        have hexp : (2 : ℝ) < (5 : ℝ) ^ (1 - γ) := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
          exact Real.exp_lt_exp.mpr (by linarith)
        linarith
    have hiff_s : ∀ γ : ℝ, nyquistLog 5 < driftMean 1 (pTiltQ 5 γ) ↔
        γ < 1 - Real.log (nyquistLog 5 - 1) / Real.log 5 := by
      intro γ
      have hpos_n : 0 < nyquistLog 5 - 1 := by linarith
      rw [hd5eq]
      constructor
      · intro h
        have hlt : nyquistLog 5 - 1 < (5 : ℝ) ^ (1 - γ) := by linarith
        have hlg := Real.log_lt_log hpos_n hlt
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at hlg
        have hdiv : Real.log (nyquistLog 5 - 1) / Real.log 5 < 1 - γ := (div_lt_iff₀ hlog5).mpr (by linarith)
        linarith
      · intro h
        have hdiv : Real.log (nyquistLog 5 - 1) / Real.log 5 < 1 - γ := by linarith
        have hmul : Real.log (nyquistLog 5 - 1) < (1 - γ) * Real.log 5 := (div_lt_iff₀ hlog5).mp hdiv
        have hexp : nyquistLog 5 - 1 < (5 : ℝ) ^ (1 - γ) := by
          rw [← Real.exp_log hpos_n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
          exact Real.exp_lt_exp.mpr (by linarith)
        linarith
    have hord : 1 - Real.log 2 / Real.log 5 < 1 - Real.log (nyquistLog 5 - 1) / Real.log 5 := by
      have hlg : Real.log (nyquistLog 5 - 1) < Real.log 2 :=
        Real.log_lt_log (by linarith) (by linarith)
      have hdiv : Real.log (nyquistLog 5 - 1) / Real.log 5 < Real.log 2 / Real.log 5 :=
        div_lt_div_of_pos_right hlg hlog5
      linarith
    have hsqrt5_gt2 : (2 : ℝ) < (5 : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
      have h2 : (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow 5, h2]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h5_half_nyq : nyquistLog 5 < driftMean 1 (pTiltQ 5 (1 / 2)) := by
      rw [hd5eq]; linarith
    have h5_half_L2 : 5 * pTiltQ 5 (1 / 2) ^ 2 < 1 := by
      unfold pTiltQ; simp only [Nat.cast_ofNat]
      have hden_pos : 0 < 1 + (5 : ℝ) ^ (1 - (1 / 2 : ℝ)) := by linarith
      have hsq_gt5 : (5 : ℝ) < (1 + (5 : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 := by nlinarith
      rw [div_pow, one_pow, mul_div_assoc', mul_one, div_lt_one (sq_pos_of_pos hden_pos)]
      exact hsq_gt5
    have h5_half_alpha : alphaRenewal 5 (pTiltQ 5 (1 / 2)) < 1 := by
      rw [h5eq, div_lt_one (by linarith)]; linarith
    have h5_one_p : pTiltQ 5 1 = 1 / 2 := by unfold pTiltQ; simp; norm_num
    have h5_one_d : driftMean 1 (pTiltQ 5 1) = 2 := by rw [hd5eq]; simp; norm_num
    have h5_one_L2 : 5 * pTiltQ 5 1 ^ 2 = 5 / 4 := by rw [h5_one_p]; norm_num
    have h5_one_a : alphaRenewal 5 (pTiltQ 5 1) = 5 / 3 := by rw [h5_one_p]; unfold alphaRenewal; norm_num
    exact ⟨hiff_c, hiff_s, hord, h5_half_nyq, h5_half_L2, h5_half_alpha,
      h5_one_d, by linarith, h5_one_L2, h5_one_a⟩


/-!
## Section 5: Unified Phase 25 Pillar 1 Milestone Wave 32 Master Capstone
-/

/-- **Master Theorem (Phase 25 Pillar 1 Milestone Wave 32)**:
Unifies ALL FOUR unconditional Wall-1 theorems in one zero-`ℂ`, zero-`Collatz/`-dependency,
zero-table pure-theory capstone:
1. Exact `1`-line Bloch duality (`blochCorr3 = s21Corr3 / meanSq3`, `1 / (1 + q^2)` contraction,
   self-closing recursion) & exact `3`-line dual-walk first-split renewal identity (`[MH3A]` + `[MJ3B]`);
2. Formal Barrier `#53` (`[MH3B]`): exact `r = 0` fiber eigenvectors `d_± ∈ V_{k+1}` achieving `c = ±1`
   (`> blochCCrit p`) across ALL `k ≥ 1, p ∈ (0, 1)`, exact zero-`ℂ` `liftEP3` Fourier transfer law,
   & all-`r`, all-`p` `2^k`-Fourier resonance eigenmode `λ_low(p) ≡ 1`;
3. Formal Barrier `#54` (`[MI3A]`): exact pure-`ℝ` discrete Parseval identity & exhaustive all-weight
   Fourier no-go dichotomy on `V_L` (unbounded `θ^{-α}` & `(1+|ξ|)^{-α}` exponential blow-ups,
   capped `min(θ^{-α}, C)` `√C` blow-up, & arbitrary bounded weight `C`-equivalence);
4. Exact Fourier shell identity (`[MH1]`), universal `1`-line Nyquist-drift phase law & `3`-way blowup
   anatomy (`TRUE`, `V ≥ 2`, `SHIFT`, `5x + 1` dual crossings `γ_c < γ_*`), & exact discrete Haar
   `2√2` benchmark (`[MH3C]` + `[MI3B]`)! -/
theorem wall_one_wave32_bloch_duality_barriers_53_54_nyquist_phase_law_master :
    -- 1. Bloch duality & dual-walk renewal
    ((∀ (M : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ G : ZMod (3 ^ M) → ℝ,
        let Δ := liftEP3 1 p M G
        cov4Stratum1 M Δ = 3 * (1 - p) * s21Corr3 (M + 1) Δ ∧
        s21Corr3 (M + 1) Δ = 3 * p ^ 2 * s21Corr3 M G ∧
        (0 < meanSq3 M G →
          blochCorr3 M Δ = s21Corr3 M G / meanSq3 M G ∧
          s21Corr3 (M + 1) Δ / meanSq3 (M + 1) Δ = (1 / (1 + (1 - p) ^ 2)) * blochCorr3 M Δ)) ∧
      (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ),
        let h := hP3 v_min p N
        let F := resolventP3 (1 - p) N h
        meanSq3 (N + 1) (hP3 v_min p (N + 1)) =
          (3 * p / (2 - p)) *
            (meanSq3 N h + 2 * ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), h x * (F x - h x))) ∧
      (∀ (v_min N : ℕ),
        let h := hP3 v_min (1 / 2) N
        let F := resolventP3 (1 / 2) N h
        shellL2P3 v_min (1 / 2) N =
          (1 / 2) * ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), h x * F (t4Map3 N x))) ∧
    -- 2. Formal Barrier #53
    ((∀ (k : ℕ), 1 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 →
        let dp := resolventInv3 p (k + 1) (fiberEigPlus k)
        let dm := resolventInv3 p (k + 1) (fiberEigMinus k)
        blochCorr3 (k + 1) (stepOp3 p (k + 1) dp) = 1 ∧
        blochCorr3 (k + 1) (stepOp3 p (k + 1) dm) = -1 ∧
        blochCCrit p < blochCorr3 (k + 1) (stepOp3 p (k + 1) dp)) ∧
      (∀ (p : ℝ), 0 < p → p < 1 →
        p * (1 + (1 - p)) / (1 - (1 - p) ^ 2) = 1 ∧
        ∀ (r : ℕ), 1 ≤ r → ∀ (ε : ℝ), 0 < ε → ∃ M : ℕ, 1 ≤ M ∧
          1 - ε < (∑ k ∈ Finset.range M, walkOpIter p r (boxVec M) k ^ 2) /
            (∑ k ∈ Finset.range M, boxVec M k ^ 2))) ∧
    -- 3. Formal Barrier #54
    ((∀ (N : ℕ) (f : ZMod (3 ^ N) → ℝ),
        ∑ ξ ∈ Finset.range (3 ^ N), fMagSq N f ξ = meanSq3 N f) ∧
      (∀ (p α : ℝ), 0 < p → p < 1 → 0 < α →
        ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
          (p / 4) ^ 2 * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) ≤
            fourierL2SqW (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) /
              fourierL2SqW N (wTheta N α) (nyqSpike N) ∧
          (p / 24) * (3 : ℝ) ^ (α * ((N + 1 : ℝ) - 2)) ≤
            fourierL1W (N + 1) (wTheta (N + 1) α) (stepOp3 p N (nyqSpike N)) /
              fourierL1W N (wTheta N α) (nyqSpike N) ∧
          (p / 4) ^ 2 * (2 : ℝ) ^ (-α) * (3 : ℝ) ^ (α * ((N : ℝ) - 2)) ≤
            fourierL2SqW (N + 1) (wInt (N + 1) α) (stepOp3 p N (nyqSpike N)) /
              fourierL2SqW N (wInt N α) (nyqSpike N)) ∧
      (∀ (p α C : ℝ), 0 < p → p < 1 → 0 < α → 1 ≤ C →
        ∃ N1 : ℕ, 3 ≤ N1 ∧ ∀ N : ℕ, N1 ≤ N →
          (p / 4) ^ 2 * (9 : ℝ) ^ (-α) * C ≤
            fourierL2SqW (N + 1) (wCap (N + 1) α C) (stepOp3 p N (nyqSpike N)) /
              fourierL2SqW N (wCap N α C) (nyqSpike N))) ∧
    -- 4. Fourier Shell Identity, Nyquist-Drift Phase Law, 3-Way Blowup, & Discrete Haar 2√2
    ((∀ (v_min : ℕ) (p : ℝ) (L k : ℕ),
        fMagSq (L + 1) (hP3 v_min p (L + 1)) (2 ^ k) = fMagSq (L + 1) (deltaYP3 v_min p L) (2 ^ k)) ∧
      zeroAliasMult 3 1 (1 / 2) (1 / 2) < 1 ∧
      zeroAliasMult 3 2 (1 / 2) (1 / 2) < 7 / 10 ∧
      driftMean 0 (1 / 2) < nyquistLog 3 ∧
      (∀ α : ℝ, 0 < α → 1 < zeroAliasMult 3 0 (1 / 2) α) ∧
      1 - Real.log 2 / Real.log 5 < 1 - Real.log (nyquistLog 5 - 1) / Real.log 5 ∧
      (∀ N : ℕ, 1 ≤ N →
        2 * Real.sqrt 2 - 4 / Real.sqrt (3 ^ N) ≤ haarMeanHalf N ∧ haarMeanHalf N < 2 * Real.sqrt 2)) := by
  have h1 := exact_one_line_bloch_duality_contraction_factor_and_dual_walk_renewal_identity
  have h2 := formal_barrier_53_exact_fiber_eigenvectors_and_all_r_two_pow_k_resonance_eigenmode
  have h3 := formal_barrier_54_exhaustive_all_weight_fourier_no_go_dichotomy
  have h4 := exact_fourier_shell_identity_nyquist_drift_phase_law_haar_benchmark_and_three_way_blowup
  refine ⟨⟨fun M p hp0 hp1 G => ?_, fun v_min p hp0 hp1 N => ?_,
      fun v_min N => by dsimp only; rw [(h1.2.2.2.2 v_min N).2]; ring⟩,
    ⟨fun k hk p hp0 hp1 => ?_, fun p hp0 hp1 => ?_⟩,
    ⟨h3.1, h3.2.2.1, h3.2.2.2.1⟩,
    ⟨h4.2.1, h4.2.2.1.2.2.2.1, h4.2.2.1.2.2.2.2, h4.2.2.2.1.2.2.2.1, h4.2.2.2.1.2.2.2.2,
      h4.2.2.2.2.1.2.2.1, fun N hN => ⟨(h4.2.2.2.2.2 N hN).2.1, (h4.2.2.2.2.2 N hN).2.2⟩⟩⟩
  · have hb := h1.1 M p hp0 hp1 G
    exact ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2⟩
  · have hr := h1.2.2.2.1 v_min N p hp0 hp1 (hP3 v_min p N)
    change meanSq3 (N + 1) (liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N))) = _
    rw [hr]; ring
  · have hf := h2.1 k hk p hp0 hp1
    exact ⟨hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
  · have hr := h2.2.2 p hp0 hp1
    exact ⟨hr.1, fun r hrr ε hε => by
      rcases hr.2 r hrr ε hε with ⟨M, hM, hlb, _⟩
      exact ⟨M, hM, hlb⟩⟩

end WallOneExactBlochDualityBarriers53And54NyquistDriftPhaseLawAndThreeWayBlowup

end
