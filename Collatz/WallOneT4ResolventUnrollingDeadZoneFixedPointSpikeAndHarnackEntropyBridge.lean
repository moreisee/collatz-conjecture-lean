module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PowModTotient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 1 Wave 25: Exact `T_4`-Resolvent Wavelet Unrolling & Dead-Zone Cancellation (`[LS1]`),
# Universal Fixed-Point Spike `u_fix = (2^{v_min} - 3)⁻¹`, Unconditional `L^3` Blowup `(9/8)^N`,
# Single-Point `w_* = -1/2` Unification (`[LT1]`), Exact All-`v_min` `3`-Adic Harnack Fiber Monotonicity,
# & Telescoping Shannon-Entropy / `χ²` Master Bridge (`[LT3]`)

100% pure deep Wall-1 theory (ZERO `ℂ`, ZERO measure-theoretic imports, ZERO `Collatz/` deps, pure targeted Mathlib):
1. **Section 1 (`[LS1]` Exact All-`v_min`, All-`k ≥ 1` `T_4`-Resolvent Wavelet Unrolling & Dead-Zone Theorem)**:
   - Exact `1`-step resolvent wavelet law `deltaU v_min k z - (1/4) deltaU v_min k (t4Map (k + 1) z) = deltaY v_min k z`
     and exact `r`-step geometric unrolling (`∀ r : ℕ`);
   - Exact `[LS1]` Dead-Zone Cancellation on Stratum `2` (`x.val % 3 = 2`, `u ≡ 8 mod 9` on `TRUE`):
     `(t4Map (k + 1) x).val % 3 = 0` and `deltaY v_min k (t4Map (k + 1) x) = 0`, forcing exact lag-`2` coupling
     `deltaX v_min k x = (3/16) deltaY v_min k (T_4^2 x) + (3/64) deltaU v_min k (T_4^3 x)` (vs lag-`1` `(3/4)` on Stratum `1`!);
   - Exact collapse of `100%` of the full-space lag-`1` `T_4`-autocorrelation onto Stratum `1`, exact `T_4`-autocorrelation
     series for `waveletCrossCov v_min k`, & unconditional Cauchy-Schwarz bound `t4AutoCorr^2 ≤ ((3/2) shellL2)^2`.
2. **Section 2 (`[LT1]` Universal Fixed-Point Spike `u_fix = (2^{v_min} - 3)⁻¹`, Unconditional Exponential `L^3`
   Blowup `(9/8)^N`, & Exact `TRUE` `w_* = -1/2` Unification vs `SHIFT` / `V ≥ 2` Dead-Zone Separation)**:
   - Explicit fixed point `uFix v_min N = (2^{v_min} - 3)⁻¹ ∈ ZMod (3 ^ N)` satisfying `branchEmb3 v_min N 0 (uFix N) = uFix (N + 1)`
     (specializing to `-1/2` on `SHIFT`, `-1` on `TRUE`, `+1` on `V ≥ 2`);
   - Unconditional exponential blowup `(3/2) * h_N(uFix N) < h_{N+1}(uFix (N + 1))`, `(3/2)^N ≤ h_N(uFix N)`,
     `2 * (3/2)^(N - 1) ≤ h_N(uFix N)` (`N ≥ 1`), & **unconditional exponential `L^3` blowup** `E[h_N^3] ≥ (9/8)^N` (`∀ v_min, N`);
   - Exact `[LT1]` `TRUE` (`v_min = 1`) single-point `w_* = -1/2` identity: `T_4(-1/2) = -1 = uFix 1`,
     `h_{k+1}(-1/2) = (1/2) h_{k+1}(-1)`, `Δ_k h(-1/2) = (1/2) Δ_k h(-1)`, & `Δ_k h(T_4(-1/2)) · Δ_k h(-1/2) = (1/2) (Δ_k h(-1))^2 ≥ 0`;
   - Exact 3-model separation: `TRUE` hits the spike `T_4(2⁻¹ uFix) = uFix`, whereas `SHIFT` hits `0` (`T_4(-1/4) = 0`)
     and `V ≥ 2` hits the `3 ∣ z` dead zone (`T_4(1/2) = 3 ≡ 0 mod 3`)!
3. **Section 3 (`[LT3A]` Exact 10-Line Unconditional All-`v_min` `3`-Adic Harnack Fiber Monotonicity & Sharp Level-`2` Bounds)**:
   - Universal propagation (`∀ v_min, N ≥ 2`): ANY fiber-ratio sandwich `c_lo * h_{N-1}(π u) ≤ h_N(u) ≤ c_hi * h_{N-1}(π u)`
     propagates identically to `N + 1`, so `harnackMin` is non-decreasing and `harnackMax` is non-increasing for ALL `N ≥ 2`!
   - Exact sharp level-`2` anchors for EVERY `v_min : ℕ`:
     * Odd `v_min` (`TRUE`): `2/7 ≤ h_N(u) / h_{N-1}(π u) ≤ 11/7` (`∀ N ≥ 2`), with exact equality attained at `N = 2`;
     * Even `v_min` (`SHIFT`, `V ≥ 2`): `3/7 ≤ h_N(u) / h_{N-1}(π u) ≤ 12/7` (`∀ N ≥ 2`), with exact equality attained at `N = 2`;
   - Global pointwise exponential envelope for all `N ≥ 1` and all units `u`.
4. **Section 4 (`[LT3B]` Exact `h_L`-Cancelled `χ²` Bound, Telescoping Shannon-Entropy Master Sum, & Jensen `log E[h_N^2]` Bridge)**:
   - Exact mass conservation `E[h_N] = 1` (`∀ v_min, N`);
   - Exact nonnegativity & `h_L`-cancelled `χ²` bound (`∀ v_min, L ≥ 2`):
     `0 ≤ weightedAMGMDefect v_min L ≤ (3 ^ L)⁻¹ ∑_{3 ∤ u} (h_L(u) - h_{L-1}(π u))^2 / h_L(u)`;
   - Exact calculus bridge `∀ c ∈ (0, 1], ∀ t ≥ c, -log t + t - 1 ≤ c⁻¹ (t log t - t + 1)` yielding
     **exact telescoping Shannon-Entropy Master Sum** (`∀ v_min, N ≥ 1`):
     `∑_{j < N - 1} weightedAMGMDefect v_min (j + 2) ≤ (7/2) * (shannonH v_min N - (2/3) log 2)` (odd `v_min`, `(7/3)` even `v_min`),
     and exact Jensen bound `0 ≤ shannonH v_min N ≤ log (E[h_N^2])` (`∀ v_min, N`)!
5. **Section 5**: Unified Wave 25 Master Capstone.
-/

@[expose] public section

namespace WallOneT4ResolventUnrollingDeadZoneSpikeAndHarnackEntropy

open scoped BigOperators

/-!
## Section 0: Shared `3`-Adic Ring, Transfer Operator, Resolvent, Martingale Projections, & Core Lemmas
-/

private lemma three_pow_pos (N : ℕ) : 0 < 3 ^ N := pow_pos (by decide : 0 < 3) N

private lemma isUnit_two_zmod3 (N : ℕ) : IsUnit (2 : ZMod (3 ^ N)) := by
  simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr ((by decide : Nat.Coprime 2 3).pow_right N)

/-- Modular inverse `2⁻¹` in `ZMod (3 ^ N)`. -/
noncomputable def inv2Three (N : ℕ) : ZMod (3 ^ N) :=
  ((ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr ((by decide : Nat.Coprime 2 3).pow_right N)).unit.inv

private lemma two_mul_inv2Three (N : ℕ) : (2 : ZMod (3 ^ N)) * inv2Three N = 1 := by
  unfold inv2Three
  have hu : IsUnit (2 : ZMod (3 ^ N)) :=
    (ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr ((by decide : Nat.Coprime 2 3).pow_right N)
  have h := hu.unit.val_inv
  rwa [hu.unit_spec] at h

private lemma inv2Three_mul_two (N : ℕ) : inv2Three N * (2 : ZMod (3 ^ N)) = 1 := by
  rw [mul_comm, two_mul_inv2Three]

/-- The `3`-adic affine map `T_4(y) = 4 y + 1` on `ZMod (3 ^ N)`. -/
def t4Map3 (N : ℕ) (y : ZMod (3 ^ N)) : ZMod (3 ^ N) := 4 * y + 1

/-- Real-valued `3`-adic isometry lift `E_{v_min}` (`3/2` on branch `v_min`, `3/4` on `v_min + 1`). -/
noncomputable def liftER3 (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 / 2 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 / 4 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- Exact real resolvent `(I - (1/4) T_4)^{-1}` on `ZMod (3 ^ N)`. -/
noncomputable def resolventFR3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] x)

/-- Real-valued one-step `3`-adic Syracuse transfer operator `ℒ_{v_min} = E_{v_min} ∘ F`. -/
noncomputable def syrStepLR3 (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ (N + 1)) → ℝ :=
  liftER3 v_min N (resolventFR3 N f)

/-- Tao's real-valued `3`-adic Syracuse density `h_N^{(v_min)}` (`h_0 ≡ 1`, `h_{N+1} = ℒ_{v_min} h_N`). -/
noncomputable def syrDensR3 (v_min : ℕ) : (N : ℕ) → ZMod (3 ^ N) → ℝ
  | 0 => fun _ => 1
  | N + 1 => syrStepLR3 v_min N (syrDensR3 v_min N)

/-- `3`-adic branch embedding `x ↦ 2^{-(v_min + b)} (3 x + 1)` into `ZMod (3 ^ (N + 1))`. -/
noncomputable def branchEmbThree (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  inv2Three (N + 1) ^ (v_min + b.val) * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))

/-- Canonical ring projection `ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N)`. -/
def projMod3 (N : ℕ) : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N) :=
  ZMod.castHom (by rw [pow_succ']; exact dvd_mul_left (3 ^ N) 3) (ZMod (3 ^ N))

/-- Conditional expectation (fiber average) `P_N : (ZMod (3 ^ (N + 1)) → ℝ) → (ZMod (3 ^ N) → ℝ)`. -/
noncomputable def fiberAvgR3 (N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (1 / 3 : ℝ) *
    (g ((x.val : ℕ) : ZMod (3 ^ (N + 1))) +
      g (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
      g (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))))

/-- Exact shell `L^2` increment `shellL2R3 v_min N = E[(h_{N+1} - h_N ∘ π_N)^2]`. -/
noncomputable def shellL2R3 (v_min N : ℕ) : ℝ :=
  (3 ^ (N + 1) : ℝ)⁻¹ *
    ∑ u : ZMod (3 ^ (N + 1)), (syrDensR3 v_min (N + 1) u - syrDensR3 v_min N (projMod3 N u)) ^ 2

/-- Active branch-`0` source `(3/2) * 1_{2^{v_min} y ≡ 1 mod 3} * f((2^{v_min} y - 1)/3)`. -/
noncomputable def syrSource3 (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if (2 ^ v_min * y.val) % 3 = 1 then
    (3 / 2 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else 0

/-- Stratum `S_c(N) = {x : ZMod (3 ^ N) | x.val % 3 = c}`. -/
def stratumSet3 (N c : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 = c)

/-- Active unit set `S_act(N) = {x : ZMod (3 ^ N) | x.val % 3 ≠ 0}`. -/
def activeUnitSet3 (N : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 ≠ 0)

/-- Active branch-`0` `X`-observable `h_{N+1}(2 · branchEmbThree v_min N 0 x)`. -/
noncomputable def obsX3 (v_min N : ℕ) (x : ZMod (3 ^ N)) : ℝ :=
  syrDensR3 v_min (N + 1) (2 * branchEmbThree v_min N 0 x)

/-- `k`-th `X`-martingale increment `ΔX_k(x) = obsX_{k+1}(x) - obsX_k(π_k x)`. -/
noncomputable def deltaX3 (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  obsX3 v_min (k + 1) x - obsX3 v_min k (projMod3 k x)

/-- `k`-th `Y`-martingale increment `ΔY_k(x) = h_{k+1}(x) - h_k(π_k x)`. -/
noncomputable def deltaY3 (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  syrDensR3 v_min (k + 1) x - syrDensR3 v_min k (projMod3 k x)

/-- `k`-th resolvent martingale increment `ΔU_k(z) = F(h_{k+1})(z) - F(h_k)(π_k z)`. -/
noncomputable def deltaU3 (v_min k : ℕ) (z : ZMod (3 ^ (k + 1))) : ℝ :=
  resolventFR3 (k + 1) (syrDensR3 v_min (k + 1)) z -
    resolventFR3 k (syrDensR3 v_min k) (projMod3 k z)

/-- Stratum-`c` orthogonal wavelet cross-covariance increment `c_{k+2, c}`. -/
noncomputable def waveletCrossCovStratum3 (v_min k c : ℕ) : ℝ :=
  ((3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ stratumSet3 (k + 1) c, deltaX3 v_min k x * deltaY3 v_min k x

/-- Total active orthogonal wavelet cross-covariance increment `c_{k+2}`. -/
noncomputable def waveletCrossCov3 (v_min k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1), deltaX3 v_min k x * deltaY3 v_min k x

/-- Lag-`r` `T_4`-autocorrelation `E_{S_act}[Δ_k h(T_4^r x) · Δ_k h(x)]` (`[LS1]` / `[LT1]`). -/
noncomputable def t4AutoCorr3 (v_min k r : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x

/-- Stratum-`c` lag-`r` `T_4`-autocorrelation `E_{S_c}[Δ_k h(T_4^r x) · Δ_k h(x)]`. -/
noncomputable def t4AutoCorrStratum3 (v_min k r c : ℕ) : ℝ :=
  ((3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ stratumSet3 (k + 1) c, deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) * deltaY3 v_min k x

-- Compact 3-adic arithmetic, T_4 periodicity, resolvent, & martingale foundation:
private lemma zmod3_pow_zero_eq_zero (x : ZMod (3 ^ 0)) : x = 0 :=
  ZMod.val_injective 1 (by have := x.val_lt; rw [ZMod.val_zero]; omega)

private lemma zmod3_cases (w : ZMod (3 ^ 1)) : w = 0 ∨ w = 1 ∨ w = 2 := by
  have h : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by have := w.val_lt; omega
  rcases h with h | h | h
  · left; exact ZMod.val_injective (3 ^ 1) (by rw [h]; decide)
  · right; left; exact ZMod.val_injective (3 ^ 1) (by rw [h]; decide)
  · right; right; exact ZMod.val_injective (3 ^ 1) (by rw [h]; decide)

private lemma two_pow_mod3_cases (n : ℕ) :
    (n % 2 = 0 → 2 ^ n % 3 = 1) ∧ (n % 2 = 1 → 2 ^ n % 3 = 2) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
  | succ n ihn =>
    constructor
    · intro he; rw [pow_succ', Nat.mul_mod, ihn.2 (by omega)]
    · intro ho; rw [pow_succ', Nat.mul_mod, ihn.1 (by omega)]

private lemma two_pow_mod3_ne_zero (n : ℕ) : 2 ^ n % 3 ≠ 0 := by
  rcases two_pow_mod3_cases n with ⟨he, ho⟩
  by_cases hp : n % 2 = 0
  · rw [he hp]; decide
  · rw [ho (by omega)]; decide

private lemma val_mod3_two_pow_mul (N k : ℕ) (y : ZMod (3 ^ (N + 1))) :
    ((2 : ZMod (3 ^ (N + 1))) ^ k * y).val % 3 = (2 ^ k * y.val) % 3 := by
  have h : (2 : ZMod (3 ^ (N + 1))) ^ k * y = ((2 ^ k * y.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    push_cast; rfl
  rw [h, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]

private lemma two_pow_totient_eq_one_3 (N : ℕ) :
    (2 : ZMod (3 ^ (N + 1))) ^ Nat.totient (3 ^ (N + 1)) = 1 := by
  have h1lt : 1 < 3 ^ (N + 1) := by
    have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hcop : Nat.Coprime 2 (3 ^ (N + 1)) := (by decide : Nat.Coprime 2 3).pow_right (N + 1)
  have hmod := Nat.pow_totient_mod_eq_one h1lt hcop
  have hcast : ((2 ^ Nat.totient (3 ^ (N + 1)) : ℕ) : ZMod (3 ^ (N + 1))) =
      ((2 ^ Nat.totient (3 ^ (N + 1)) % 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 1))) :=
    (ZMod.natCast_mod _ _).symm
  rw [hmod, Nat.cast_one] at hcast
  simpa using hcast

private lemma one_sub_half_R2_nonneg (N : ℕ) (d : ZMod (3 ^ (N + 1)) → ℝ)
    (hd : ∀ y : ZMod (3 ^ (N + 1)), 0 ≤ d y - (1 / 2 : ℝ) * d (2 * y)) :
    ∀ y : ZMod (3 ^ (N + 1)), 0 ≤ d y := by
  have hiter : ∀ k : ℕ, ∀ y : ZMod (3 ^ (N + 1)),
      (1 / 2 : ℝ) ^ k * d ((2 : ZMod (3 ^ (N + 1))) ^ k * y) ≤ d y := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ihk =>
      intro y
      have h1 := ihk (2 * y)
      have h2 := hd y
      rw [pow_succ' (1 / 2 : ℝ) k, mul_assoc, pow_succ (2 : ZMod (3 ^ (N + 1))) k, mul_assoc]
      linarith
  intro y
  have hPpos : 0 < Nat.totient (3 ^ (N + 1)) := Nat.totient_pos.mpr (three_pow_pos (N + 1))
  have hper := hiter (Nat.totient (3 ^ (N + 1))) y
  rw [two_pow_totient_eq_one_3 N, one_mul] at hper
  have hlt : (1 / 2 : ℝ) ^ Nat.totient (3 ^ (N + 1)) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hPpos)
  nlinarith

private lemma one_sub_half_R2_inj (N : ℕ) (d : ZMod (3 ^ (N + 1)) → ℝ)
    (hd : ∀ y : ZMod (3 ^ (N + 1)), d y = (1 / 2 : ℝ) * d (2 * y)) :
    ∀ y : ZMod (3 ^ (N + 1)), d y = 0 := by
  intro y
  have h1 := one_sub_half_R2_nonneg N d (fun z => by linarith [hd z]) y
  have h2 := one_sub_half_R2_nonneg N (fun z => -d z) (fun z => by linarith [hd z]) y
  linarith

private lemma four_pow_three_pow_sub_one_exact (k : ℕ) :
    3 ^ (k + 1) ∣ 4 ^ (3 ^ k) - 1 ∧ ¬ (3 ^ (k + 2) ∣ 4 ^ (3 ^ k) - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih.1 with ⟨u, hu⟩
    have hu_mod : u % 3 ≠ 0 := by
      intro h0; rcases Nat.dvd_of_mod_eq_zero h0 with ⟨v, hv⟩
      apply ih.2; refine ⟨v, ?_⟩; rw [hu, hv, pow_succ (3 : ℕ) (k + 1)]; ring
    have hge : 1 ≤ 4 ^ (3 ^ k) := Nat.one_le_pow _ _ (by decide)
    have h4eq : 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * u := by omega
    have hcube : 4 ^ (3 ^ (k + 1)) - 1 = 3 ^ (k + 2) * (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) := by
      have hpow : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by rw [pow_succ (3 : ℕ) k, pow_mul]
      rw [hpow, h4eq]
      have h2k : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      have h1k : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by
        rw [pow_succ' (3 : ℕ) (k + 1)]; ring
      have hexp : (1 + 3 ^ (k + 1) * u) ^ 3 =
          1 + 3 ^ (k + 2) * (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) := by
        have hp : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
        calc (1 + 3 ^ (k + 1) * u) ^ 3
            = 1 + 3 * 3 ^ (k + 1) * u + 3 * (3 ^ (k + 1)) ^ 2 * u ^ 2 + (3 ^ (k + 1)) ^ 3 * u ^ 3 := by ring
          _ = 1 + 3 ^ (k + 2) * u + (3 ^ (k + 2) * 3 ^ (k + 1)) * u ^ 2 + (3 ^ (k + 2) * 3 ^ (2 * k + 1)) * u ^ 3 := by
                rw [← hp, ← h1k, ← h2k]
          _ = 1 + 3 ^ (k + 2) * (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) := by ring
      omega
    refine ⟨⟨_, hcube⟩, ?_⟩
    intro hdvd; rw [hcube] at hdvd
    rw [pow_succ (3 : ℕ) (k + 2)] at hdvd
    have h3dvd : 3 ∣ u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2) :=
      (Nat.mul_dvd_mul_iff_left (three_pow_pos (k + 2))).mp hdvd
    have hmod1 : (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2) % 3 = 1 := by
      have hd1 : 3 ∣ 3 ^ (k + 1) * u := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) u
      have hd2 : 3 ∣ 3 ^ (2 * k + 1) * u ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) (u ^ 2)
      rcases hd1 with ⟨a, ha⟩; rcases hd2 with ⟨b, hb⟩; rw [ha, hb]; omega
    have hmul0 : (u * (1 + 3 ^ (k + 1) * u + 3 ^ (2 * k + 1) * u ^ 2)) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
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
            rw [pow_succ ((4 ^ (3 ^ N) : ZMod (3 ^ (N + 2)))) r, ihr]
            have h4z : (4 ^ (3 ^ N) : ZMod (3 ^ (N + 2))) = 1 + ((u * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) := by
              have hcast : ((4 ^ (3 ^ N) : ℕ) : ZMod (3 ^ (N + 2))) =
                  ((1 + 3 ^ (N + 1) * u : ℕ) : ZMod (3 ^ (N + 2))) := congrArg Nat.cast h4eq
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
      have h0 : ((4 ^ (3 ^ (N - 1)) - 1 : ℕ) : ZMod (3 ^ N)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hbase
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have hge2 : 1 ≤ 4 ^ (3 ^ (N - 1) * q) := Nat.one_le_pow _ _ (by decide)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hge2, Nat.cast_pow, Nat.cast_ofNat, pow_mul, h1, one_pow, Nat.cast_one, sub_self]

private lemma t4Map3_iterate_closed (N m : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[m] y = (4 : ZMod (3 ^ N)) ^ m * y + (((4 ^ m - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]; unfold t4Map3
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

private lemma t4Map3_iterate_three_pow (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[3 ^ N] y = y := by
  rw [t4Map3_iterate_closed]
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

private lemma t4Map3_bijective (N : ℕ) : Function.Bijective (t4Map3 N) := by
  have h4u : IsUnit (4 : ZMod (3 ^ N)) := by
    simpa using (ZMod.isUnit_iff_coprime 4 (3 ^ N)).mpr ((by decide : Nat.Coprime 4 3).pow_right N)
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z => h4u.unit.inv * (z - 1), ?_, ?_⟩
  · intro y; dsimp only; unfold t4Map3
    rw [add_sub_cancel_right, ← mul_assoc, show h4u.unit.inv * 4 = 1 by
      have h := h4u.unit.inv_val; rwa [h4u.unit_spec] at h, one_mul]
  · intro z; dsimp only; unfold t4Map3
    rw [← mul_assoc, show (4 : ZMod (3 ^ N)) * h4u.unit.inv = 1 by
      have h := h4u.unit.val_inv; rwa [h4u.unit_spec] at h, one_mul, sub_add_cancel]

private lemma t4Map3_orbit_surjective (N : ℕ) (x : ZMod (3 ^ N)) :
    Function.Surjective (fun t : Fin (3 ^ N) => (t4Map3 N)^[t.val] x) := by
  have hbij0 : Function.Bijective (fun t : Fin (3 ^ N) => (t4Map3 N)^[t.val] (0 : ZMod (3 ^ N))) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, ZMod.card]⟩
    intro a b hab
    have hle_imp : ∀ i j : Fin (3 ^ N), i.val ≤ j.val →
        (t4Map3 N)^[i.val] 0 = (t4Map3 N)^[j.val] 0 → i = j := by
      intro i j hij heq
      have hdiff : (t4Map3 N)^[j.val - i.val] 0 = 0 := by
        have h1 : (t4Map3 N)^[i.val] ((t4Map3 N)^[j.val - i.val] 0) = (t4Map3 N)^[i.val] 0 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hij]; exact heq.symm
        exact ((t4Map3_bijective N).1.iterate i.val) h1
      rw [t4Map3_iterate_closed, mul_zero, zero_add] at hdiff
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
  have hper : ∀ m : ℕ, (t4Map3 N)^[m] (0 : ZMod (3 ^ N)) = (t4Map3 N)^[m % 3 ^ N] 0 := fun m => by
    have hdiv : m = m % 3 ^ N + 3 ^ N * (m / 3 ^ N) := by have := Nat.div_add_mod m (3 ^ N); linarith
    have hq : ∀ q : ℕ, (t4Map3 N)^[3 ^ N * q] (0 : ZMod (3 ^ N)) = 0 := fun q => by
      induction q with
      | zero => rfl
      | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, t4Map3_iterate_three_pow, ihq]
    conv_lhs => rw [hdiv, Function.iterate_add_apply, hq]
  rw [hper (d + tx.val)]
  have hmod : (d + tx.val) % 3 ^ N = ty.val := by
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show 3 ^ N + ty.val - tx.val + tx.val = 3 ^ N + ty.val by have := tx.isLt; omega,
      Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ty.isLt]
  rw [hmod]

private lemma resolventFR3_eq (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventFR3 N f x - (1 / 4 : ℝ) * resolventFR3 N f (t4Map3 N x) = f x := by
  unfold resolventFR3
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  have hne : 1 - (1 / 4 : ℝ) ^ (3 ^ N) ≠ 0 := by linarith
  have hshift :
      (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] x)) -
      (1 / 4 : ℝ) * (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N x))) =
      (1 - (1 / 4 : ℝ) ^ (3 ^ N)) * f x := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : ℕ,
        (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N x))) =
        (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map3 N)^[r + 1] x) := fun r => by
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
    have h1 := hsp1 (3 ^ N) (fun r => (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] x)) (three_pow_pos N)
    have h2 := hsp2 (3 ^ N) (fun r => (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] x)) (three_pow_pos N)
    simp only [pow_zero, one_mul, Function.iterate_zero_apply] at h1
    rw [h1, h2, t4Map3_iterate_three_pow]; ring
  have hfac :
      (1 - (1 / 4 : ℝ) ^ 3 ^ N)⁻¹ * (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] x)) -
      (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ 3 ^ N)⁻¹ * (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N x)))) =
      (1 - (1 / 4 : ℝ) ^ 3 ^ N)⁻¹ *
        ((∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] x)) -
         (1 / 4 : ℝ) * (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] (t4Map3 N x)))) := by ring
  rw [hfac, hshift, inv_mul_cancel_left₀ hne]

private lemma resolventFR3_unique (N : ℕ) (f u : ZMod (3 ^ N) → ℝ)
    (hu : ∀ x : ZMod (3 ^ N), u x - (1 / 4 : ℝ) * u (t4Map3 N x) = f x) :
    u = resolventFR3 N f := by
  funext x
  let d : ZMod (3 ^ N) → ℝ := fun y => u y - resolventFR3 N f y
  have hd : ∀ y : ZMod (3 ^ N), d y = (1 / 4 : ℝ) * d (t4Map3 N y) := by
    intro y; dsimp only [d]; have h1 := hu y; have h2 := resolventFR3_eq N f y; linarith
  have hiter : ∀ k : ℕ, ∀ y : ZMod (3 ^ N), d y = (1 / 4 : ℝ) ^ k * d ((t4Map3 N)^[k] y) := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ihk => intro y; rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ← ihk (t4Map3 N y), ← hd y]
  have hper := hiter (3 ^ N) x
  rw [t4Map3_iterate_three_pow] at hper
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  have hd0 : d x = 0 := by nlinarith
  exact sub_eq_zero.mp hd0

private lemma resolventFR3_nonneg (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (hf0 : ∀ z, 0 ≤ f z) (x : ZMod (3 ^ N)) :
    0 ≤ resolventFR3 N f x := by
  unfold resolventFR3
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  exact mul_nonneg (inv_nonneg.mpr (by linarith))
    (Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (hf0 _))

private lemma resolventFR3_pos (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (hf0 : ∀ z, 0 ≤ f z)
    (hpos : ∃ z, 0 < f z) (x : ZMod (3 ^ N)) : 0 < resolventFR3 N f x := by
  unfold resolventFR3
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  apply mul_pos (inv_pos.mpr (by linarith))
  rcases hpos with ⟨z, hz⟩
  rcases t4Map3_orbit_surjective N x z with ⟨t, ht⟩
  have hle := Finset.single_le_sum
    (f := fun r => (1 / 4 : ℝ) ^ r * f ((t4Map3 N)^[r] x))
    (fun r _ => mul_nonneg (by positivity) (hf0 _)) (Finset.mem_range.mpr t.isLt)
  dsimp only at ht
  rw [ht] at hle
  have htpos : 0 < (1 / 4 : ℝ) ^ t.val * f z := mul_pos (by positivity) hz
  linarith

private lemma two_pow_mul_branchEmbThree (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * branchEmbThree v_min N b x =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold branchEmbThree
  rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]

private lemma three_mul_val_add_one_lt (N : ℕ) (x : ZMod (3 ^ N)) : 3 * x.val + 1 < 3 ^ (N + 1) := by
  have := x.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N; omega

private lemma branchEmbThree_mod3_zero (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ v_min * (branchEmbThree v_min N 0 x).val) % 3 = 1 ∧ (branchEmbThree v_min N 0 x).val % 3 ≠ 0 := by
  have hm1 : (2 ^ v_min * (branchEmbThree v_min N 0 x).val) % 3 = 1 := by
    rw [← val_mod3_two_pow_mul N v_min]
    have h := two_pow_mul_branchEmbThree v_min N 0 x; simp only [Fin.val_zero, add_zero] at h
    rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (three_mul_val_add_one_lt N x)]; omega
  refine ⟨hm1, ?_⟩
  intro h0; have : (2 ^ v_min * (branchEmbThree v_min N 0 x).val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
  omega

private lemma branchEmbThree_mod3_one (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ v_min * (branchEmbThree v_min N 1 x).val) % 3 = 2 ∧ (branchEmbThree v_min N 1 x).val % 3 ≠ 0 := by
  set y := branchEmbThree v_min N 1 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmbThree v_min N 1 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (three_mul_val_add_one_lt N x)]
  have hm1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
    rw [← val_mod3_two_pow_mul N (v_min + 1) y, hval]; omega
  have hm2 : (2 ^ v_min * y.val) % 3 = 2 := by
    have : (2 ^ (v_min + 1) * y.val) % 3 = (2 * ((2 ^ v_min * y.val) % 3)) % 3 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod]
    omega
  refine ⟨hm2, ?_⟩
  intro h0; have : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
  omega

private lemma liftER3_branchEmbThree_zero (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER3 v_min N f (branchEmbThree v_min N 0 x) = (3 / 2 : ℝ) * f x := by
  set y := branchEmbThree v_min N 0 x
  rcases branchEmbThree_mod3_zero v_min N x with ⟨hm1, hne0⟩
  change (2 ^ v_min * y.val) % 3 = 1 at hm1
  change y.val % 3 ≠ 0 at hne0
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmbThree v_min N 0 x
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val = 3 * x.val := by
    rw [hmul, show ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) by
      push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := three_mul_val_add_one_lt N x; omega)]
  unfold liftER3; simp only [hne0, hm1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma liftER3_branchEmbThree_one (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER3 v_min N f (branchEmbThree v_min N 1 x) = (3 / 4 : ℝ) * f x := by
  set y := branchEmbThree v_min N 1 x
  rcases branchEmbThree_mod3_one v_min N x with ⟨hm2, hne0⟩
  change (2 ^ v_min * y.val) % 3 = 2 at hm2
  change y.val % 3 ≠ 0 at hne0
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmbThree v_min N 1 x
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val = 3 * x.val := by
    rw [hmul, show ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) by
      push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := three_mul_val_add_one_lt N x; omega)]
  unfold liftER3
  have hne1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by omega
  simp only [hne0, hne1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma two_mul_branchEmbThree_zero (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) * branchEmbThree v_min N 0 x = branchEmbThree v_min N 1 (t4Map3 N x) := by
  unfold branchEmbThree; simp only [Fin.val_zero, add_zero, Fin.val_one]
  have hval : ((3 * (t4Map3 N x).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
      4 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    have ht4 : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
      unfold t4Map3
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      push_cast; rfl
    have hmul3 : 3 * (t4Map3 N x).val = (3 * (4 * x.val + 1)) % 3 ^ (N + 1) := by
      rw [ht4, ZMod.val_natCast, pow_succ', Nat.mul_mod_mul_left]
    have hcast3 : ((3 * (t4Map3 N x).val : ℕ) : ZMod (3 ^ (N + 1))) =
        ((3 * (4 * x.val + 1) : ℕ) : ZMod (3 ^ (N + 1))) := by rw [hmul3, ZMod.natCast_mod]
    calc ((3 * (t4Map3 N x).val + 1 : ℕ) : ZMod (3 ^ (N + 1)))
        = ((3 * (t4Map3 N x).val : ℕ) : ZMod (3 ^ (N + 1))) + 1 := by push_cast; rfl
      _ = ((3 * (4 * x.val + 1) : ℕ) : ZMod (3 ^ (N + 1))) + 1 := by rw [hcast3]
      _ = 4 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
  rw [hval, pow_succ (inv2Three (N + 1)) v_min]
  have hinv := inv2Three_mul_two (N + 1)
  calc (2 : ZMod (3 ^ (N + 1))) * (inv2Three (N + 1) ^ v_min * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))
      = inv2Three (N + 1) ^ v_min * (1 * (2 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))) := by ring
    _ = inv2Three (N + 1) ^ v_min * ((inv2Three (N + 1) * 2) * (2 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))) := by
          rw [hinv]
    _ = inv2Three (N + 1) ^ v_min * inv2Three (N + 1) * (4 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) := by ring

private lemma two_mul_branchEmbThree_one (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) * branchEmbThree v_min N 1 x = branchEmbThree v_min N 0 x := by
  unfold branchEmbThree; simp only [Fin.val_zero, add_zero, Fin.val_one]
  rw [pow_succ (inv2Three (N + 1)) v_min]
  have hinv := two_mul_inv2Three (N + 1)
  calc (2 : ZMod (3 ^ (N + 1))) * (inv2Three (N + 1) ^ v_min * inv2Three (N + 1) * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))
      = inv2Three (N + 1) ^ v_min * (2 * inv2Three (N + 1)) * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by ring
    _ = inv2Three (N + 1) ^ v_min * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by rw [hinv, mul_one]

private lemma syrStepLR3_two_term_eq (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    syrStepLR3 v_min N f y - (1 / 2 : ℝ) * syrStepLR3 v_min N f (2 * y) = syrSource3 v_min N f y := by
  by_cases hy0 : y.val % 3 = 0
  · have h2y0 : (2 * y).val % 3 = 0 := by
      have h := val_mod3_two_pow_mul N 1 y; simp only [pow_one] at h; rw [h, Nat.mul_mod, hy0]
    have hnot1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by rw [Nat.mul_mod, hy0]; simp
    unfold syrStepLR3 liftER3 syrSource3
    simp only [hy0, h2y0, hnot1, ↓reduceIte]; ring
  · by_cases hm1 : (2 ^ v_min * y.val) % 3 = 1
    · set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
      have hAmod : A.val % 3 = 1 := by dsimp only [A]; rw [val_mod3_two_pow_mul N v_min y, hm1]
      have hq_lt : (A.val - 1) / 3 < 3 ^ N := by
        have hlt := A.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
        exact Nat.div_lt_of_lt_mul (by omega)
      let x : ZMod (3 ^ N) := (((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N))
      have hy_eq : branchEmbThree v_min N 0 x = y := by
        apply ((isUnit_two_zmod3 (N + 1)).pow v_min).mul_left_cancel
        have h2 := two_pow_mul_branchEmbThree v_min N 0 x; simp only [Fin.val_zero, add_zero] at h2; rw [h2]
        have hxval : x.val = (A.val - 1) / 3 := by dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
        have hdiv : 3 * ((A.val - 1) / 3) + 1 = A.val := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega : (A.val - 1) % 3 = 0)); omega
        rw [hxval, hdiv, ZMod.natCast_zmod_val]
      have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val = A.val - 1 := by
        have hA : A - 1 = ((A.val - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [Nat.cast_sub (by omega : 1 ≤ A.val), ZMod.natCast_zmod_val, Nat.cast_one]
        change (A - 1).val = A.val - 1
        rw [hA, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := A.val_lt; omega)]
      unfold syrSource3; simp only [hm1, ↓reduceIte, hsub]
      change syrStepLR3 v_min N f y - (1 / 2 : ℝ) * syrStepLR3 v_min N f (2 * y) = (3 / 2 : ℝ) * f x
      rw [← hy_eq]; unfold syrStepLR3
      rw [two_mul_branchEmbThree_zero, liftER3_branchEmbThree_zero, liftER3_branchEmbThree_one]
      have hres := resolventFR3_eq N f x; linarith
    · have hm1' : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
        have hprod : (2 ^ v_min * y.val) % 3 = 2 := by
          have h2mod : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
            have := two_pow_mod3_ne_zero v_min; omega
          have hymod : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
          rw [Nat.mul_mod] at hm1 ⊢
          rcases h2mod with h2 | h2 <;> rcases hymod with hy | hy <;> rw [h2, hy] at hm1 ⊢ <;> omega
        rw [pow_succ', mul_assoc, Nat.mul_mod, hprod]
      set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y
      have hAmod : A.val % 3 = 1 := by dsimp only [A]; rw [val_mod3_two_pow_mul N (v_min + 1) y, hm1']
      have hq_lt : (A.val - 1) / 3 < 3 ^ N := by
        have hlt := A.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
        exact Nat.div_lt_of_lt_mul (by omega)
      let x : ZMod (3 ^ N) := (((A.val - 1) / 3 : ℕ) : ZMod (3 ^ N))
      have hy_eq : branchEmbThree v_min N 1 x = y := by
        apply ((isUnit_two_zmod3 (N + 1)).pow (v_min + 1)).mul_left_cancel
        have h2 := two_pow_mul_branchEmbThree v_min N 1 x; simp only [Fin.val_one] at h2; rw [h2]
        have hxval : x.val = (A.val - 1) / 3 := by dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
        have hdiv : 3 * ((A.val - 1) / 3) + 1 = A.val := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega : (A.val - 1) % 3 = 0)); omega
        rw [hxval, hdiv, ZMod.natCast_zmod_val]
      unfold syrSource3; simp only [hm1, ↓reduceIte]
      rw [← hy_eq]; unfold syrStepLR3
      rw [two_mul_branchEmbThree_one, liftER3_branchEmbThree_one, liftER3_branchEmbThree_zero]; ring

private lemma syrDensR3_nonneg (v_min N : ℕ) (u : ZMod (3 ^ N)) : 0 ≤ syrDensR3 v_min N u := by
  induction N with
  | zero => simp [syrDensR3]
  | succ N ih =>
    unfold syrDensR3 syrStepLR3 liftER3
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (resolventFR3_nonneg N _ ih _)
    · exact mul_nonneg (by norm_num) (resolventFR3_nonneg N _ ih _)

private lemma syrDensR3_zero_on_mul3 (v_min N : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ N)) (hu : u.val % 3 = 0) :
    syrDensR3 v_min N u = 0 := by
  rcases N with _ | N
  · omega
  · simp only [syrDensR3, syrStepLR3, liftER3, hu, ↓reduceIte]

private lemma syrDensR3_pos_on_units (v_min N : ℕ) (u : ZMod (3 ^ N)) (hu : 1 ≤ N → u.val % 3 ≠ 0) :
    0 < syrDensR3 v_min N u := by
  induction N with
  | zero => simp [syrDensR3]
  | succ N ih =>
    have hpos_ex : ∃ z : ZMod (3 ^ N), 0 < syrDensR3 v_min N z := by
      rcases N with _ | N
      · exact ⟨0, by simp [syrDensR3]⟩
      · refine ⟨1, ih 1 ?_⟩
        intro _
        have h1ne : 3 ^ (N + 1) ≠ 1 := by
          have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        rw [ZMod.val_one'' h1ne]; decide
    have hres_pos := resolventFR3_pos N (syrDensR3 v_min N) (syrDensR3_nonneg v_min N) hpos_ex
    simp only [syrDensR3, syrStepLR3, liftER3]
    have hu0 : u.val % 3 ≠ 0 := hu (by omega)
    simp only [hu0, ↓reduceIte]
    split_ifs <;> exact mul_pos (by norm_num) (hres_pos _)

private lemma syrDensR3_one_eval (v_min : ℕ) :
    syrDensR3 v_min 1 0 = 0 ∧
    (v_min % 2 = 0 → syrDensR3 v_min 1 1 = 2 ∧ syrDensR3 v_min 1 2 = 1) ∧
    (v_min % 2 = 1 → syrDensR3 v_min 1 1 = 1 ∧ syrDensR3 v_min 1 2 = 2) := by
  have hres0 : ∀ a : ZMod (3 ^ 0), resolventFR3 0 (fun _ => (1 : ℝ)) a = (4 / 3 : ℝ) := fun a => by
    rw [zmod3_pow_zero_eq_zero a]; unfold resolventFR3; simp; norm_num
  have h0 : syrDensR3 v_min 1 0 = 0 := syrDensR3_zero_on_mul3 v_min 1 le_rfl 0 (by decide)
  refine ⟨h0, ?_, ?_⟩
  · intro he
    have h21 : 2 ^ v_min % 3 = 1 := (two_pow_mod3_cases v_min).1 he
    constructor
    · change liftER3 v_min 0 (resolventFR3 0 (fun _ => 1)) 1 = 2
      unfold liftER3; have h1 : (1 : ZMod (3 ^ 1)).val = 1 := by decide
      rw [h1]; simp only [mul_one, h21, show ¬ ((1 : ℕ) % 3 = 0) by decide, ↓reduceIte, hres0]; norm_num
    · change liftER3 v_min 0 (resolventFR3 0 (fun _ => 1)) 2 = 1
      unfold liftER3; have h2 : (2 : ZMod (3 ^ 1)).val = 2 := by decide
      rw [h2]; have hm2 : (2 ^ v_min * 2) % 3 = 2 := by rw [Nat.mul_mod, h21]
      simp only [show ¬ ((2 : ℕ) % 3 = 0) by decide, show ¬ ((2 ^ v_min * 2) % 3 = 1) by omega, ↓reduceIte, hres0]; norm_num
  · intro ho
    have h22 : 2 ^ v_min % 3 = 2 := (two_pow_mod3_cases v_min).2 ho
    constructor
    · change liftER3 v_min 0 (resolventFR3 0 (fun _ => 1)) 1 = 1
      unfold liftER3; have h1 : (1 : ZMod (3 ^ 1)).val = 1 := by decide
      rw [h1]; simp only [mul_one, show ¬ ((1 : ℕ) % 3 = 0) by decide, show ¬ (2 ^ v_min % 3 = 1) by omega, ↓reduceIte, hres0]; norm_num
    · change liftER3 v_min 0 (resolventFR3 0 (fun _ => 1)) 2 = 2
      unfold liftER3; have h2 : (2 : ZMod (3 ^ 1)).val = 2 := by decide
      rw [h2]; have hm1 : (2 ^ v_min * 2) % 3 = 1 := by rw [Nat.mul_mod, h22]
      simp only [show ¬ ((2 : ℕ) % 3 = 0) by decide, hm1, ↓reduceIte, hres0]; norm_num

private lemma resolventFR3_one_eval (v_min : ℕ) :
    (v_min % 2 = 0 →
      resolventFR3 1 (syrDensR3 v_min 1) 0 = 4 / 7 ∧
      resolventFR3 1 (syrDensR3 v_min 1) 1 = 16 / 7 ∧
      resolventFR3 1 (syrDensR3 v_min 1) 2 = 8 / 7) ∧
    (v_min % 2 = 1 →
      resolventFR3 1 (syrDensR3 v_min 1) 0 = 8 / 21 ∧
      resolventFR3 1 (syrDensR3 v_min 1) 1 = 32 / 21 ∧
      resolventFR3 1 (syrDensR3 v_min 1) 2 = 44 / 21) := by
  rcases syrDensR3_one_eval v_min with ⟨h0, he, ho⟩
  have ht0 : t4Map3 1 0 = 1 := by decide
  have ht1 : t4Map3 1 1 = 2 := by decide
  have ht2 : t4Map3 1 2 = 0 := by decide
  constructor
  · intro hev; rcases he hev with ⟨h1, h2⟩
    let u : ZMod (3 ^ 1) → ℝ := fun x => if x = 0 then 4 / 7 else if x = 1 then 16 / 7 else 8 / 7
    have hu : u = resolventFR3 1 (syrDensR3 v_min 1) := by
      apply resolventFR3_unique 1 (syrDensR3 v_min 1) u
      intro x; rcases zmod3_cases x with rfl | rfl | rfl
      · rw [ht0, h0]; dsimp only [u]; simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, ↓reduceIte]; norm_num
      · rw [ht1, h1]; dsimp only [u]
        simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
          show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
      · rw [ht2, h2]; dsimp only [u]
        simp only [show (2 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
    rw [← hu]; dsimp only [u]
    simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
      show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
  · intro hod; rcases ho hod with ⟨h1, h2⟩
    let u : ZMod (3 ^ 1) → ℝ := fun x => if x = 0 then 8 / 21 else if x = 1 then 32 / 21 else 44 / 21
    have hu : u = resolventFR3 1 (syrDensR3 v_min 1) := by
      apply resolventFR3_unique 1 (syrDensR3 v_min 1) u
      intro x; rcases zmod3_cases x with rfl | rfl | rfl
      · rw [ht0, h0]; dsimp only [u]; simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, ↓reduceIte]; norm_num
      · rw [ht1, h1]; dsimp only [u]
        simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
          show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
      · rw [ht2, h2]; dsimp only [u]
        simp only [show (2 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num
    rw [← hu]; dsimp only [u]
    simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
      show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]; norm_num

private lemma fiberSumR3_shift_mul (N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) (z : ZMod (3 ^ (N + 1)))
    (a : ℕ) (ha : a % 3 ≠ 0) :
    g z + g (z + ((a * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
      g (z + ((2 * a * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
    g (((projMod3 N z).val : ℕ) : ZMod (3 ^ (N + 1))) +
      g ((((projMod3 N z).val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
      g ((((projMod3 N z).val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
  set r : ℕ := z.val % 3 ^ N
  set q : ℕ := z.val / 3 ^ N
  have hproj_val : (projMod3 N z).val = r := by
    have hz : projMod3 N z = (z.val : ZMod (3 ^ N)) := by
      unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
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
    calc (((3 * (m / 3) + m % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))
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

private lemma projMod3_lift (N : ℕ) (x : ZMod (3 ^ N)) (j : ℕ) :
    projMod3 N (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := by
  unfold projMod3
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]

private lemma projMod3_t4Map3 (N : ℕ) (z : ZMod (3 ^ (N + 1))) :
    projMod3 N (t4Map3 (N + 1) z) = t4Map3 N (projMod3 N z) := by
  unfold projMod3 t4Map3; rw [map_add, map_mul, map_ofNat, map_one]

private lemma projMod3_t4Map3_iter (N r : ℕ) (z : ZMod (3 ^ (N + 1))) :
    projMod3 N ((t4Map3 (N + 1))^[r] z) = (t4Map3 N)^[r] (projMod3 N z) := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, projMod3_t4Map3]

private lemma projMod3_div3_active (v_min N : ℕ) (y : ZMod (3 ^ (N + 2))) (hm1 : (2 ^ v_min * y.val) % 3 = 1) :
    projMod3 N ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
      ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * projMod3 (N + 1) y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
  set W : ZMod (3 ^ (N + 2)) := (2 : ZMod (3 ^ (N + 2))) ^ v_min * y - 1
  set Wlo : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min * projMod3 (N + 1) y - 1
  have hy_mod : (projMod3 (N + 1) y).val % 3 = y.val % 3 := by
    have : projMod3 (N + 1) y = (y.val : ZMod (3 ^ (N + 1))) := by
      unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val y]; rw [map_natCast]
    rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
  have hW_div3 : W.val % 3 = 0 := by
    dsimp only [W]
    have hval1 : ((2 : ZMod (3 ^ (N + 2))) ^ v_min * y).val % 3 = 1 := by
      rw [val_mod3_two_pow_mul (N + 1) v_min y, hm1]
    set A : ZMod (3 ^ (N + 2)) := (2 : ZMod (3 ^ (N + 2))) ^ v_min * y
    have hsub : (A - 1).val = A.val - 1 := by
      have hA : A - 1 = ((A.val - 1 : ℕ) : ZMod (3 ^ (N + 2))) := by
        rw [Nat.cast_sub (by omega : 1 ≤ A.val), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hA, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := A.val_lt; omega)]
    rw [hsub]; omega
  have hWlo_div3 : Wlo.val % 3 = 0 := by
    dsimp only [Wlo]
    have hval1 : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * projMod3 (N + 1) y).val % 3 = 1 := by
      rw [val_mod3_two_pow_mul N v_min, Nat.mul_mod, hy_mod, ← Nat.mul_mod, hm1]
    set A : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min * projMod3 (N + 1) y
    have hsub : (A - 1).val = A.val - 1 := by
      have hA : A - 1 = ((A.val - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [Nat.cast_sub (by omega : 1 ≤ A.val), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hA, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := A.val_lt; omega)]
    rw [hsub]; omega
  have hproj_eq : projMod3 (N + 1) W = Wlo := by
    dsimp only [W, Wlo]; unfold projMod3; rw [map_sub, map_mul, map_pow, map_ofNat, map_one]
  have hmul3 : ((3 * (W.val / 3) : ℕ) : ZMod (3 ^ (N + 1))) = ((3 * (Wlo.val / 3) : ℕ) : ZMod (3 ^ (N + 1))) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hW_div3),
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hWlo_div3), ZMod.natCast_zmod_val]
    have : ((W.val : ℕ) : ZMod (3 ^ (N + 1))) = projMod3 (N + 1) W := by
      unfold projMod3; conv_rhs => rw [← ZMod.natCast_zmod_val W]; rw [map_natCast]
    rw [this, hproj_eq]
  have hZ : (((((3 * (W.val / 3) : ℕ) : ℤ) - ((3 * (Wlo.val / 3) : ℕ) : ℤ) : ℤ)) : ZMod (3 ^ (N + 1))) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact sub_eq_zero.mpr hmul3
  have hdvdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
  have hfac : ((3 * (W.val / 3) : ℕ) : ℤ) - ((3 * (Wlo.val / 3) : ℕ) : ℤ) =
      3 * ((((W.val / 3 : ℕ) : ℤ) - ((Wlo.val / 3 : ℕ) : ℤ))) := by push_cast; ring
  have hpowZ : ((3 ^ (N + 1) : ℕ) : ℤ) = 3 * ((3 ^ N : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
  rw [hpowZ, hfac] at hdvdZ
  have hdvdN := (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp hdvdZ
  have hZ0 : ((((((W.val / 3 : ℕ) : ℤ) - ((Wlo.val / 3 : ℕ) : ℤ) : ℤ)) : ZMod (3 ^ N))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdN
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hZ0
  unfold projMod3; rw [map_natCast]; exact sub_eq_zero.mp hZ0

private lemma fiberAvgR3_syrStepLR3_comm (v_min N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) :
    fiberAvgR3 (N + 1) (syrStepLR3 v_min (N + 1) f) = syrStepLR3 v_min N (fiberAvgR3 N f) := by
  funext y
  have hd : ∀ z : ZMod (3 ^ (N + 1)),
      (fiberAvgR3 (N + 1) (syrStepLR3 v_min (N + 1) f) z - syrStepLR3 v_min N (fiberAvgR3 N f) z) =
      (1 / 2 : ℝ) * (fiberAvgR3 (N + 1) (syrStepLR3 v_min (N + 1) f) (2 * z) -
        syrStepLR3 v_min N (fiberAvgR3 N f) (2 * z)) := by
    intro z
    have hstep : ∀ j : ℕ,
        syrStepLR3 v_min (N + 1) f (((z.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) -
          (1 / 2 : ℝ) * syrStepLR3 v_min (N + 1) f (2 * (((z.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))) =
        syrSource3 v_min (N + 1) f (((z.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) :=
      fun j => syrStepLR3_two_term_eq v_min (N + 1) f _
    have h2_shift : ∀ j : ℕ,
        (2 : ZMod (3 ^ (N + 2))) * (((z.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) =
        (2 : ZMod (3 ^ (N + 2))) * ((z.val : ℕ) : ZMod (3 ^ (N + 2))) +
          ((j * 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) := fun j => by push_cast; ring
    have hproj2 : projMod3 (N + 1) ((2 : ZMod (3 ^ (N + 2))) * ((z.val : ℕ) : ZMod (3 ^ (N + 2)))) = 2 * z := by
      unfold projMod3; rw [map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val]
    have hsum2 :
        syrStepLR3 v_min (N + 1) f (2 * ((z.val : ℕ) : ZMod (3 ^ (N + 2)))) +
          syrStepLR3 v_min (N + 1) f (2 * (((z.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))) +
          syrStepLR3 v_min (N + 1) f (2 * (((z.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))) =
        syrStepLR3 v_min (N + 1) f (((2 * z).val : ℕ) : ZMod (3 ^ (N + 2))) +
          syrStepLR3 v_min (N + 1) f ((((2 * z).val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) +
          syrStepLR3 v_min (N + 1) f ((((2 * z).val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) := by
      have h1 := h2_shift 1; simp only [one_mul] at h1
      have h2 := h2_shift 2; rw [h1, h2]
      have hsh := fiberSumR3_shift_mul (N + 1) (syrStepLR3 v_min (N + 1) f)
        ((2 : ZMod (3 ^ (N + 2))) * ((z.val : ℕ) : ZMod (3 ^ (N + 2)))) 2 (by decide)
      rw [hproj2] at hsh; exact hsh
    have hsrc :
        (1 / 3 : ℝ) *
          (syrSource3 v_min (N + 1) f ((z.val : ℕ) : ZMod (3 ^ (N + 2))) +
            syrSource3 v_min (N + 1) f (((z.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) +
            syrSource3 v_min (N + 1) f (((z.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))) =
        syrSource3 v_min N (fiberAvgR3 N f) z := by
      have hz_mod : ∀ j : ℕ, (((z.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))).val % 3 = z.val % 3 := by
        intro j
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)),
          Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))]; omega
      have hm_eq : ∀ j : ℕ, (2 ^ v_min * (((z.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))).val) % 3 =
          (2 ^ v_min * z.val) % 3 := fun j => by rw [Nat.mul_mod, hz_mod j, ← Nat.mul_mod]
      by_cases hm1 : (2 ^ v_min * z.val) % 3 = 1
      · unfold syrSource3
        have hm0' : (2 ^ v_min * (((z.val : ℕ) : ZMod (3 ^ (N + 2)))).val) % 3 = 1 := by
          simpa only [zero_mul, add_zero] using (hm_eq 0).trans hm1
        have hm1' : (2 ^ v_min * ((((z.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val) % 3 = 1 := by
          simpa only [one_mul] using (hm_eq 1).trans hm1
        have hm2' : (2 ^ v_min * ((((z.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val) % 3 = 1 :=
          (hm_eq 2).trans hm1
        simp only [hm0', hm1', hm2', hm1, ↓reduceIte]
        set W : ℕ → ZMod (3 ^ (N + 2)) := fun j =>
          (2 : ZMod (3 ^ (N + 2))) ^ v_min * (((z.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) - 1
        have hW_div3 : ∀ j : ℕ, (W j).val % 3 = 0 := by
          intro j; dsimp only [W]
          have hval1 : ((2 : ZMod (3 ^ (N + 2))) ^ v_min *
              (((z.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val % 3 = 1 := by
            rw [val_mod3_two_pow_mul (N + 1) v_min, hm_eq j, hm1]
          set A : ZMod (3 ^ (N + 2)) :=
            (2 : ZMod (3 ^ (N + 2))) ^ v_min * (((z.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))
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
        have hproj_W0 : projMod3 N (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
            ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * z - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
          have hp0 : projMod3 (N + 1) ((z.val : ℕ) : ZMod (3 ^ (N + 2))) = z := by
            simpa only [zero_mul, add_zero] using projMod3_lift (N + 1) z 0
          have h := projMod3_div3_active v_min N ((z.val : ℕ) : ZMod (3 ^ (N + 2))) hm0'
          rw [hp0] at h
          dsimp only [W]; simp only [zero_mul, add_zero]; exact h
        have hW0_eq : ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * ((z.val : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
            (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) := by dsimp only [W]; simp only [zero_mul, add_zero]
        have hW1_0 : ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * (((z.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
            (((W 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) := by dsimp only [W]; simp only [one_mul]
        have hW2_0 : ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * (((z.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2)))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
            (((W 2).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) := rfl
        have hsh := fiberSumR3_shift_mul N f (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) (2 ^ v_min) (two_pow_mod3_ne_zero v_min)
        rw [hproj_W0] at hsh
        have hW1 := hW_eq 1; simp only [one_mul] at hW1
        have hW2 := hW_eq 2
        unfold fiberAvgR3
        rw [hW0_eq, hW1_0, hW2_0, hW1, hW2]
        calc (1 / 3 : ℝ) *
              ((3 / 2 : ℝ) * f (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) +
               (3 / 2 : ℝ) * f ((((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) + ((2 ^ v_min * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
               (3 / 2 : ℝ) * f ((((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) + ((2 * 2 ^ v_min * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))))
            = (1 / 2 : ℝ) *
              (f (((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) +
               f ((((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) + ((2 ^ v_min * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
               f ((((W 0).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) + ((2 * 2 ^ v_min * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by ring
          _ = (1 / 2 : ℝ) *
              (f (((((2 : ZMod (3 ^ (N + 1))) ^ v_min * z - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val : ZMod (3 ^ (N + 1))) +
               f ((((((2 : ZMod (3 ^ (N + 1))) ^ v_min * z - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) +
               f ((((((2 : ZMod (3 ^ (N + 1))) ^ v_min * z - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
                rw [hsh]
          _ = (3 / 2 : ℝ) * ((1 / 3 : ℝ) *
              (f (((((2 : ZMod (3 ^ (N + 1))) ^ v_min * z - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val : ZMod (3 ^ (N + 1))) +
               f ((((((2 : ZMod (3 ^ (N + 1))) ^ v_min * z - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) +
               f ((((((2 : ZMod (3 ^ (N + 1))) ^ v_min * z - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by ring
      · unfold syrSource3
        have hm0' : (2 ^ v_min * (((z.val : ℕ) : ZMod (3 ^ (N + 2)))).val) % 3 ≠ 1 := by
          have h0 := hm_eq 0; simp only [zero_mul, add_zero] at h0; intro h; exact hm1 (h0.symm.trans h)
        have hm1' : (2 ^ v_min * ((((z.val + 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val) % 3 ≠ 1 := by
          have h1 := hm_eq 1; simp only [one_mul] at h1; intro h; exact hm1 (h1.symm.trans h)
        have hm2' : (2 ^ v_min * ((((z.val + 2 * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))))).val) % 3 ≠ 1 := by
          intro h; exact hm1 ((hm_eq 2).symm.trans h)
        simp only [hm0', hm1', hm2', hm1, ↓reduceIte]; ring
    have hlow := syrStepLR3_two_term_eq v_min N (fiberAvgR3 N f) z
    have h0 := hstep 0; simp only [zero_mul, add_zero] at h0
    have h1 := hstep 1; simp only [one_mul] at h1
    have h2 := hstep 2
    have hcomb : fiberAvgR3 (N + 1) (syrStepLR3 v_min (N + 1) f) z -
        (1 / 2 : ℝ) * fiberAvgR3 (N + 1) (syrStepLR3 v_min (N + 1) f) (2 * z) =
        syrSource3 v_min N (fiberAvgR3 N f) z := by
      rw [← hsrc]; unfold fiberAvgR3; linarith [h0, h1, h2, hsum2]
    linarith
  exact sub_eq_zero.mp (one_sub_half_R2_inj N _ hd y)

private lemma fiberAvgR3_syrDensR3 (v_min N : ℕ) :
    fiberAvgR3 N (syrDensR3 v_min (N + 1)) = syrDensR3 v_min N := by
  induction N with
  | zero =>
    funext x; rw [zmod3_pow_zero_eq_zero x]
    unfold fiberAvgR3
    simp only [ZMod.val_zero, pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rcases syrDensR3_one_eval v_min with ⟨h0, he, ho⟩
    change (1 / 3 : ℝ) * (syrDensR3 v_min 1 0 + syrDensR3 v_min 1 1 + syrDensR3 v_min 1 2) = 1
    by_cases hp : v_min % 2 = 0
    · rcases he hp with ⟨h1, h2⟩; rw [h0, h1, h2]; norm_num
    · rcases ho (by omega) with ⟨h1, h2⟩; rw [h0, h1, h2]; norm_num
  | succ N ih =>
    change fiberAvgR3 (N + 1) (syrStepLR3 v_min (N + 1) (syrDensR3 v_min (N + 1))) = syrStepLR3 v_min N (syrDensR3 v_min N)
    rw [fiberAvgR3_syrStepLR3_comm v_min N (syrDensR3 v_min (N + 1)), ih]

private lemma sum_fiber_decomp3 (N : ℕ) (g : ZMod (3 ^ (N + 1)) → ℝ) :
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

private lemma obsX3_eq_three_quarters_resolvent (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    obsX3 v_min N x = (3 / 4 : ℝ) * resolventFR3 N (syrDensR3 v_min N) (t4Map3 N x) := by
  unfold obsX3; change syrStepLR3 v_min N (syrDensR3 v_min N) (2 * branchEmbThree v_min N 0 x) = _
  unfold syrStepLR3; rw [two_mul_branchEmbThree_zero, liftER3_branchEmbThree_one]

private lemma finset_sum_mul_sq_le3 {α : Type*} (s : Finset α) (a b : α → ℝ) :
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
      have hpt : ∀ x, (t * a x - b x) ^ 2 = t ^ 2 * a x ^ 2 - 2 * t * (a x * b x) + b x ^ 2 := fun _ => by ring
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

/-!
## Section 1: `[LS1]` Exact All-`v_min`, All-`k ≥ 1` `T_4`-Resolvent Wavelet Unrolling,
## Dead-Zone Lag-`2` Cancellation on Stratum `2`, & Exact `T_4`-Autocorrelation Series
-/

private lemma deltaX3_eq_three_quarters_deltaU3 (v_min k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    deltaX3 v_min k x = (3 / 4 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) x) := by
  unfold deltaX3 deltaU3
  rw [obsX3_eq_three_quarters_resolvent, obsX3_eq_three_quarters_resolvent, projMod3_t4Map3]; ring

private lemma deltaU3_two_term_eq (v_min k : ℕ) (z : ZMod (3 ^ (k + 1))) :
    deltaU3 v_min k z - (1 / 4 : ℝ) * deltaU3 v_min k (t4Map3 (k + 1) z) = deltaY3 v_min k z := by
  unfold deltaU3 deltaY3
  rw [projMod3_t4Map3]
  have h1 := resolventFR3_eq (k + 1) (syrDensR3 v_min (k + 1)) z
  have h2 := resolventFR3_eq k (syrDensR3 v_min k) (projMod3 k z)
  linarith

private lemma deltaU3_eq_resolventFR3_deltaY3 (v_min k : ℕ) :
    deltaU3 v_min k = resolventFR3 (k + 1) (deltaY3 v_min k) :=
  resolventFR3_unique (k + 1) (deltaY3 v_min k) (deltaU3 v_min k) (deltaU3_two_term_eq v_min k)

private lemma t4Map3_mod3 (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    (t4Map3 N x).val % 3 = (x.val + 1) % 3 := by
  have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold t4Map3
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega

private lemma deltaY3_zero_on_mul3 (v_min k : ℕ) (hk : 1 ≤ k) (x : ZMod (3 ^ (k + 1))) (hx : x.val % 3 = 0) :
    deltaY3 v_min k x = 0 := by
  have hp0 : (projMod3 k x).val % 3 = 0 := by
    have : projMod3 k x = (x.val : ZMod (3 ^ k)) := by
      unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
    rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), hx]
  unfold deltaY3
  rw [syrDensR3_zero_on_mul3 v_min (k + 1) (by omega) x hx,
    syrDensR3_zero_on_mul3 v_min k hk (projMod3 k x) hp0, sub_self]

/-- **Theorem 1.1 (`[LS1]`): Exact All-`v_min`, All-`k ≥ 1` `T_4`-Resolvent Wavelet Unrolling,
Stratum-`2` Dead-Zone Lag-`2` Cancellation, & Exact `T_4`-Autocorrelation Series**:
1. **Exact `1`-Step & `r`-Step `T_4`-Resolvent Wavelet Unrolling (`∀ v_min, k, r, x`)**:
   - `deltaU3 v_min k z - (1/4) deltaU3 v_min k (t4Map3 (k + 1) z) = deltaY3 v_min k z` & `deltaU3 v_min k = resolventFR3 (k + 1) (deltaY3 v_min k)`;
   - `deltaX3 v_min k x = (3/4) * ∑_{j < r} (1/4)^j deltaY3(T_4^{j+1} x) + (3/4) (1/4)^r deltaU3(T_4^{r+1} x)`;
2. **Exact Stratum-`1` Lag-`1` vs Stratum-`2` Dead-Zone Lag-`2` Dissection (`∀ v_min, k ≥ 1`)**:
   - On Stratum `1` (`x.val % 3 = 1`): `(t4Map3 (k + 1) x).val % 3 = 2` (nonzero unit!) and
     `deltaX3 v_min k x = (3/4) deltaY3(T_4 x) + (3/16) deltaU3(T_4^2 x)`;
   - On Stratum `2` (`x.val % 3 = 2`, `u ≡ 8 mod 9` on `TRUE`): **`(t4Map3 (k + 1) x).val % 3 = 0`** (DEAD ZONE!),
     **`deltaY3 v_min k (t4Map3 (k + 1) x) = 0`** identically, forcing exact lag-`2` expansion
     **`deltaX3 v_min k x = (3/16) deltaY3(T_4^2 x) + (3/64) deltaU3(T_4^3 x)`** and **`t4AutoCorrStratum3 v_min k 1 2 = 0`**!
3. **Exact Full-Space Lag-`1` Collapse onto Stratum `1`, Exact `T_4`-Autocorrelation Series, & Cauchy-Schwarz Bound (`∀ v_min, k ≥ 1`)**:
   - `t4AutoCorr3 v_min k 1 = (1/2) * t4AutoCorrStratum3 v_min k 1 1` (100% of lag-`1` lives on Stratum `1`!);
   - `waveletCrossCov3 v_min k = (3/4) * (1 - (1/4)^(3^(k+1)))⁻¹ * ∑_{j < 3^(k+1)} (1/4)^j * t4AutoCorr3 v_min k (j + 1)`;
   - `t4AutoCorr3 v_min k r ^ 2 ≤ ((3/2) * shellL2R3 v_min k) ^ 2` for EVERY lag `r : ℕ`! -/
theorem exact_t4_resolvent_wavelet_unrolling_dead_zone_and_autocorrelation_series :
    -- (1) Exact resolvent wavelet identity & r-step geometric unrolling:
    ((∀ (v_min k : ℕ), deltaU3 v_min k = resolventFR3 (k + 1) (deltaY3 v_min k)) ∧
      (∀ (v_min k r : ℕ) (x : ZMod (3 ^ (k + 1))),
        deltaX3 v_min k x =
          (3 / 4 : ℝ) * (∑ j ∈ Finset.range r, (1 / 4 : ℝ) ^ j * deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x)) +
          (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ r * deltaU3 v_min k ((t4Map3 (k + 1))^[r + 1] x))) ∧
    -- (2) Exact Stratum-1 lag-1 vs Stratum-2 Dead-Zone lag-2 cancellation (∀ v_min, k ≥ 1):
    (∀ (v_min k : ℕ), 1 ≤ k →
      (∀ x : ZMod (3 ^ (k + 1)), x.val % 3 = 1 →
        (t4Map3 (k + 1) x).val % 3 = 2 ∧
        deltaX3 v_min k x = (3 / 4 : ℝ) * deltaY3 v_min k (t4Map3 (k + 1) x) +
          (3 / 16 : ℝ) * deltaU3 v_min k ((t4Map3 (k + 1))^[2] x)) ∧
      (∀ x : ZMod (3 ^ (k + 1)), x.val % 3 = 2 →
        (t4Map3 (k + 1) x).val % 3 = 0 ∧
        deltaY3 v_min k (t4Map3 (k + 1) x) = 0 ∧
        deltaX3 v_min k x = (3 / 16 : ℝ) * deltaY3 v_min k ((t4Map3 (k + 1))^[2] x) +
          (3 / 64 : ℝ) * deltaU3 v_min k ((t4Map3 (k + 1))^[3] x)) ∧
      t4AutoCorrStratum3 v_min k 1 2 = 0) ∧
    -- (3) Exact Stratum-1 lag-1 collapse, exact T_4-autocorrelation series, & Cauchy-Schwarz bound:
    (∀ (v_min k : ℕ), 1 ≤ k →
      t4AutoCorr3 v_min k 1 = (1 / 2 : ℝ) * t4AutoCorrStratum3 v_min k 1 1 ∧
      waveletCrossCov3 v_min k =
        (3 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
          ∑ j ∈ Finset.range (3 ^ (k + 1)), (1 / 4 : ℝ) ^ j * t4AutoCorr3 v_min k (j + 1)) ∧
      (∀ r : ℕ, t4AutoCorr3 v_min k r ^ 2 ≤ ((3 / 2 : ℝ) * shellL2R3 v_min k) ^ 2)) := by
  have hunroll_u : ∀ (v_min k r : ℕ) (z : ZMod (3 ^ (k + 1))),
      deltaU3 v_min k z =
        (∑ j ∈ Finset.range r, (1 / 4 : ℝ) ^ j * deltaY3 v_min k ((t4Map3 (k + 1))^[j] z)) +
        (1 / 4 : ℝ) ^ r * deltaU3 v_min k ((t4Map3 (k + 1))^[r] z) := by
    intro v_min k r; induction r with
    | zero => intro z; simp
    | succ r ihr =>
      intro z
      rw [Finset.sum_range_succ, ihr z]
      have hstep := deltaU3_two_term_eq v_min k ((t4Map3 (k + 1))^[r] z)
      rw [Function.iterate_succ_apply', pow_succ (1 / 4 : ℝ) r]
      linear_combination (1 / 4 : ℝ) ^ r * hstep
  have hunroll_x : ∀ (v_min k r : ℕ) (x : ZMod (3 ^ (k + 1))),
      deltaX3 v_min k x =
        (3 / 4 : ℝ) * (∑ j ∈ Finset.range r, (1 / 4 : ℝ) ^ j * deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x)) +
        (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ r * deltaU3 v_min k ((t4Map3 (k + 1))^[r + 1] x) := by
    intro v_min k r x
    rw [deltaX3_eq_three_quarters_deltaU3, hunroll_u v_min k r (t4Map3 (k + 1) x)]
    have hiter : ∀ j : ℕ, (t4Map3 (k + 1))^[j] (t4Map3 (k + 1) x) = (t4Map3 (k + 1))^[j + 1] x :=
      fun j => (Function.iterate_succ_apply (t4Map3 (k + 1)) j x).symm
    simp_rw [hiter]; ring
  have hpart2 : ∀ (v_min k : ℕ), 1 ≤ k →
      (∀ x : ZMod (3 ^ (k + 1)), x.val % 3 = 1 →
        (t4Map3 (k + 1) x).val % 3 = 2 ∧
        deltaX3 v_min k x = (3 / 4 : ℝ) * deltaY3 v_min k (t4Map3 (k + 1) x) +
          (3 / 16 : ℝ) * deltaU3 v_min k ((t4Map3 (k + 1))^[2] x)) ∧
      (∀ x : ZMod (3 ^ (k + 1)), x.val % 3 = 2 →
        (t4Map3 (k + 1) x).val % 3 = 0 ∧
        deltaY3 v_min k (t4Map3 (k + 1) x) = 0 ∧
        deltaX3 v_min k x = (3 / 16 : ℝ) * deltaY3 v_min k ((t4Map3 (k + 1))^[2] x) +
          (3 / 64 : ℝ) * deltaU3 v_min k ((t4Map3 (k + 1))^[3] x)) ∧
      t4AutoCorrStratum3 v_min k 1 2 = 0 := by
    intro v_min k hk
    have hdz : ∀ x : ZMod (3 ^ (k + 1)), x.val % 3 = 2 →
        (t4Map3 (k + 1) x).val % 3 = 0 ∧ deltaY3 v_min k (t4Map3 (k + 1) x) = 0 := by
      intro x hx2
      have h0 : (t4Map3 (k + 1) x).val % 3 = 0 := by rw [t4Map3_mod3 (k + 1) (by omega) x]; omega
      exact ⟨h0, deltaY3_zero_on_mul3 v_min k hk _ h0⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx1
      refine ⟨by rw [t4Map3_mod3 (k + 1) (by omega) x]; omega, ?_⟩
      have h := hunroll_x v_min k 1 x
      simp only [Finset.sum_range_one, pow_zero, one_mul, zero_add, Function.iterate_one, pow_one,
        Nat.reduceAdd] at h
      linarith
    · intro x hx2
      rcases hdz x hx2 with ⟨h0, hdy0⟩
      refine ⟨h0, hdy0, ?_⟩
      have h := hunroll_x v_min k 2 x
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h
      simp only [pow_zero, one_mul, Function.iterate_one, pow_one, hdy0, zero_add] at h
      linarith
    · unfold t4AutoCorrStratum3
      have hz : ∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k ((t4Map3 (k + 1))^[1] x) * deltaY3 v_min k x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [Function.iterate_one, (hdz x (Finset.mem_filter.mp hx).2).2, zero_mul]
      rw [hz, mul_zero]
  refine ⟨⟨deltaU3_eq_resolventFR3_deltaY3, hunroll_x⟩, hpart2, ?_⟩
  · intro v_min k hk
    have hunion : activeUnitSet3 (k + 1) = stratumSet3 (k + 1) 1 ∪ stratumSet3 (k + 1) 2 ∧
        Disjoint (stratumSet3 (k + 1) 1) (stratumSet3 (k + 1) 2) := by
      constructor
      · ext x; simp only [activeUnitSet3, stratumSet3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hlag1 : t4AutoCorr3 v_min k 1 = (1 / 2 : ℝ) * t4AutoCorrStratum3 v_min k 1 1 := by
      have h2zero := (hpart2 v_min k hk).2.2
      have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
      unfold t4AutoCorr3 t4AutoCorrStratum3 at h2zero ⊢
      have hsum2 : ∑ x ∈ stratumSet3 (k + 1) 2, deltaY3 v_min k ((t4Map3 (k + 1))^[1] x) * deltaY3 v_min k x = 0 := by
        have hinv_ne : (((3 ^ k : ℕ) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (three_pow_pos k).ne')
        exact (mul_eq_zero.mp h2zero).resolve_left hinv_ne
      rw [hunion.1, Finset.sum_union hunion.2, hsum2, add_zero,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h3ne]
    have hseries : waveletCrossCov3 v_min k =
        (3 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
          ∑ j ∈ Finset.range (3 ^ (k + 1)), (1 / 4 : ℝ) ^ j * t4AutoCorr3 v_min k (j + 1)) := by
      unfold waveletCrossCov3 t4AutoCorr3
      have hpt : ∀ x : ZMod (3 ^ (k + 1)),
          deltaX3 v_min k x * deltaY3 v_min k x =
            (3 / 4 : ℝ) * (1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
              ∑ j ∈ Finset.range (3 ^ (k + 1)),
                (1 / 4 : ℝ) ^ j * (deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) := by
        intro x
        rw [deltaX3_eq_three_quarters_deltaU3, deltaU3_eq_resolventFR3_deltaY3]
        unfold resolventFR3
        have hterm : ∀ j : ℕ,
            (1 / 4 : ℝ) ^ j * deltaY3 v_min k ((t4Map3 (k + 1))^[j] (t4Map3 (k + 1) x)) * deltaY3 v_min k x =
            (1 / 4 : ℝ) ^ j * (deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) := fun j => by
          rw [← Function.iterate_succ_apply]; ring
        have hmul_sum :
            ((3 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ 3 ^ (k + 1))⁻¹ *
              ∑ r ∈ Finset.range (3 ^ (k + 1)), (1 / 4 : ℝ) ^ r * deltaY3 v_min k ((t4Map3 (k + 1))^[r] (t4Map3 (k + 1) x)))) *
              deltaY3 v_min k x =
            (3 / 4 : ℝ) * (1 - (1 / 4 : ℝ) ^ 3 ^ (k + 1))⁻¹ *
              ((∑ r ∈ Finset.range (3 ^ (k + 1)), (1 / 4 : ℝ) ^ r * deltaY3 v_min k ((t4Map3 (k + 1))^[r] (t4Map3 (k + 1) x))) *
                deltaY3 v_min k x) := by ring
        rw [hmul_sum, Finset.sum_mul]
        congr 1; apply Finset.sum_congr rfl; intro j _; exact hterm j
      simp_rw [hpt, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hpull : ∀ j : ℕ,
          ∑ x ∈ activeUnitSet3 (k + 1), (1 / 4 : ℝ) ^ j * (deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) =
          (1 / 4 : ℝ) ^ j * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x :=
        fun j => (Finset.mul_sum _ _ _).symm
      simp_rw [hpull]
      have hcomm : ∑ j ∈ Finset.range (3 ^ (k + 1)),
            (1 / 4 : ℝ) ^ j * (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
              ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x) =
          ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (3 ^ (k + 1)),
            (1 / 4 : ℝ) ^ j * ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[j + 1] x) * deltaY3 v_min k x := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hcomm]; ring
    have hcs : ∀ r : ℕ, t4AutoCorr3 v_min k r ^ 2 ≤ ((3 / 2 : ℝ) * shellL2R3 v_min k) ^ 2 := by
      intro r
      have hsum_univ : ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2 =
          (3 ^ (k + 1) : ℝ) * shellL2R3 v_min k := by
        unfold shellL2R3 activeUnitSet3
        have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : ZMod (3 ^ (k + 1)) => x.val % 3 ≠ 0) (fun x => deltaY3 v_min k x ^ 2)).symm
        have hz : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => ¬ x.val % 3 ≠ 0), deltaY3 v_min k x ^ 2 = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [deltaY3_zero_on_mul3 v_min k hk x (not_not.mp (Finset.mem_filter.mp hx).2)]; norm_num
        have heq : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => x.val % 3 ≠ 0), deltaY3 v_min k x ^ 2 =
            ∑ x : ZMod (3 ^ (k + 1)), (syrDensR3 v_min (k + 1) x - syrDensR3 v_min k (projMod3 k x)) ^ 2 := by
          rw [← add_zero (∑ x ∈ _, _), ← hz, ← hsp]; rfl
        rw [heq, mul_inv_cancel_left₀ (by positivity : (3 ^ (k + 1) : ℝ) ≠ 0)]
      have hsum_rot : ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2 ≤
          (3 ^ (k + 1) : ℝ) * shellL2R3 v_min k := by
        have hbij : Function.Bijective ((t4Map3 (k + 1))^[r]) := (t4Map3_bijective (k + 1)).iterate r
        calc ∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2
            ≤ ∑ x : ZMod (3 ^ (k + 1)), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
          _ = ∑ y : ZMod (3 ^ (k + 1)), deltaY3 v_min k y ^ 2 :=
              Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
          _ = (3 ^ (k + 1) : ℝ) * shellL2R3 v_min k := by
              unfold shellL2R3; rw [mul_inv_cancel_left₀ (by positivity : (3 ^ (k + 1) : ℝ) ≠ 0)]; rfl
      unfold t4AutoCorr3
      rw [mul_pow]
      have hle1 := finset_sum_mul_sq_le3 (activeUnitSet3 (k + 1))
        (fun x => deltaY3 v_min k ((t4Map3 (k + 1))^[r] x)) (deltaY3 v_min k)
      have hprod_le : (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k ((t4Map3 (k + 1))^[r] x) ^ 2) *
            (∑ x ∈ activeUnitSet3 (k + 1), deltaY3 v_min k x ^ 2) ≤
          ((3 ^ (k + 1) : ℝ) * shellL2R3 v_min k) ^ 2 := by
        rw [hsum_univ, sq]
        exact mul_le_mul_of_nonneg_right hsum_rot (by rw [← hsum_univ]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hle1 hprod_le) (sq_nonneg (((2 * 3 ^ k : ℕ) : ℝ)⁻¹))
      have hrhs : (((2 * 3 ^ k : ℕ) : ℝ)⁻¹) ^ 2 * ((3 ^ (k + 1) : ℝ) * shellL2R3 v_min k) ^ 2 =
          ((3 / 2 : ℝ) * shellL2R3 v_min k) ^ 2 := by
        have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
        rw [pow_succ' (3 : ℝ) k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [h3ne]
      linarith
    exact ⟨hlag1, hseries, hcs⟩

/-!
## Section 2: `[LT1]` Universal All-`v_min` Fixed-Point Spike `u_fix = (2^{v_min} - 3)⁻¹`,
## Unconditional Exponential `L^3` Blowup `(9/8)^N`, & Exact `TRUE` `w_* = -1/2` Unification
## vs `SHIFT` & `V ≥ 2` Dead-Zone Separation
-/

/-- `2^{v_min} - 3` is a unit in `ZMod (3 ^ N)` for all `v_min, N`. -/
lemma isUnit_two_pow_sub_three (v_min N : ℕ) :
    IsUnit ((2 : ZMod (3 ^ N)) ^ v_min - 3) := by
  rcases N with _ | N
  · have h : (2 : ZMod (3 ^ 0)) ^ v_min - 3 = 1 := by
      rw [zmod3_pow_zero_eq_zero ((2 : ZMod (3 ^ 0)) ^ v_min - 3), zmod3_pow_zero_eq_zero 1]
    rw [h]; exact isUnit_one
  · set a : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min - 3
    have ha_mod : a.val % 3 ≠ 0 := by
      have h3 : (3 : ZMod (3 ^ (N + 1))) = ((3 : ℕ) : ZMod (3 ^ (N + 1))) := rfl
      have hadd : ((a.val + 3 : ℕ) : ZMod (3 ^ (N + 1))) = ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; dsimp only [a]; push_cast; ring
      have hv := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) hadd
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)),
        Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)),
        Nat.add_mod_right] at hv
      rw [hv]; exact two_pow_mod3_ne_zero v_min
    have hcop : Nat.Coprime a.val 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    have hu := (ZMod.isUnit_iff_coprime a.val (3 ^ (N + 1))).mpr (hcop.pow_right (N + 1))
    rwa [ZMod.natCast_zmod_val] at hu

/-- Exact active-branch fixed point `u_fix(v_min, N) = (2^{v_min} - 3)⁻¹ ∈ ZMod (3 ^ N)`
(specializing to `-1/2` for `SHIFT`, `-1` for `TRUE`, and `+1` for `V ≥ 2`). -/
noncomputable def uFix3 (v_min N : ℕ) : ZMod (3 ^ N) :=
  (isUnit_two_pow_sub_three v_min N).unit.inv

private lemma uFix3_spec (v_min N : ℕ) :
    ((2 : ZMod (3 ^ N)) ^ v_min - 3) * uFix3 v_min N = 1 := by
  unfold uFix3
  have h := (isUnit_two_pow_sub_three v_min N).unit.val_inv
  rwa [(isUnit_two_pow_sub_three v_min N).unit_spec] at h

private lemma two_pow_mul_uFix3 (v_min N : ℕ) :
    (2 : ZMod (3 ^ N)) ^ v_min * uFix3 v_min N = 3 * uFix3 v_min N + 1 := by
  have h := uFix3_spec v_min N; linear_combination h

private lemma projMod3_uFix3 (v_min N : ℕ) :
    projMod3 N (uFix3 v_min (N + 1)) = uFix3 v_min N := by
  apply (isUnit_two_pow_sub_three v_min N).mul_left_cancel
  have hl : ((2 : ZMod (3 ^ N)) ^ v_min - 3) * projMod3 N (uFix3 v_min (N + 1)) =
      projMod3 N (((2 : ZMod (3 ^ (N + 1))) ^ v_min - 3) * uFix3 v_min (N + 1)) := by
    unfold projMod3; rw [map_mul, map_sub, map_pow, map_ofNat, map_ofNat]
  rw [hl, uFix3_spec, map_one, uFix3_spec]

private lemma branchEmbThree_uFix3 (v_min N : ℕ) :
    branchEmbThree v_min N 0 (uFix3 v_min N) = uFix3 v_min (N + 1) := by
  apply ((isUnit_two_zmod3 (N + 1)).pow v_min).mul_left_cancel
  have h2 := two_pow_mul_branchEmbThree v_min N 0 (uFix3 v_min N)
  simp only [Fin.val_zero, add_zero] at h2
  rw [h2, two_pow_mul_uFix3]
  have hpx : (uFix3 v_min N).val = (uFix3 v_min (N + 1)).val % 3 ^ N := by
    rw [← projMod3_uFix3 v_min N]
    have : projMod3 N (uFix3 v_min (N + 1)) = ((uFix3 v_min (N + 1)).val : ZMod (3 ^ N)) := by
      unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val (uFix3 v_min (N + 1))]; rw [map_natCast]
    rw [this, ZMod.val_natCast]
  have hdiv : (uFix3 v_min (N + 1)).val = 3 ^ N * ((uFix3 v_min (N + 1)).val / 3 ^ N) + (uFix3 v_min N).val := by
    rw [hpx]; exact (Nat.div_add_mod _ (3 ^ N)).symm
  have h3x : 3 * (uFix3 v_min (N + 1)).val + 1 =
      ((uFix3 v_min (N + 1)).val / 3 ^ N) * 3 ^ (N + 1) + (3 * (uFix3 v_min N).val + 1) := by
    set q := (uFix3 v_min (N + 1)).val / 3 ^ N
    set r := (uFix3 v_min N).val
    set p := 3 ^ N
    have hp : 3 ^ (N + 1) = 3 * p := pow_succ' 3 N
    calc 3 * (uFix3 v_min (N + 1)).val + 1 = 3 * (p * q + r) + 1 := by rw [hdiv]
      _ = q * (3 * p) + (3 * r + 1) := by ring
      _ = q * 3 ^ (N + 1) + (3 * r + 1) := by rw [← hp]
  have hcast : ((3 * (uFix3 v_min (N + 1)).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
      ((3 * (uFix3 v_min N).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    rw [h3x, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  rw [← hcast]; push_cast; rw [ZMod.natCast_zmod_val]

private lemma uFix3_mod3_active (v_min N : ℕ) :
    (2 ^ v_min * (uFix3 v_min (N + 1)).val) % 3 = 1 ∧ (uFix3 v_min (N + 1)).val % 3 ≠ 0 := by
  rw [← branchEmbThree_uFix3 v_min N]
  exact branchEmbThree_mod3_zero v_min N (uFix3 v_min N)

/-- **Theorem 2.1 (`[LT1]`): Universal All-`v_min` Active-Branch Fixed-Point Spike `u_fix = (2^{v_min} - 3)⁻¹`,
Unconditional Exponential `L^3` Blowup `(9/8)^N`, Exact `TRUE` `w_* = -1/2` Unification, & 3-Model Dead-Zone Separation**:
1. **Universal Fixed-Point Spike & Exponential Growth (`∀ v_min, N`)**:
   - `branchEmbThree v_min N 0 (uFix3 v_min N) = uFix3 v_min (N + 1)` and `projMod3 N (uFix3 v_min (N + 1)) = uFix3 v_min N`;
   - Strict exponential step growth `(3 / 2 : ℝ) * syrDensR3 v_min N (uFix3 v_min N) < syrDensR3 v_min (N + 1) (uFix3 v_min (N + 1))`;
   - Explicit exponential floor `(3 / 2 : ℝ) ^ N ≤ syrDensR3 v_min N (uFix3 v_min N)` (`∀ N`),
     `2 * (3 / 2 : ℝ) ^ (N - 1) ≤ syrDensR3 v_min N (uFix3 v_min N)` (`∀ N ≥ 1`), AND
     **unconditional exponential `L^3` blowup** `((3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 3) ≥ (9 / 8 : ℝ) ^ N`!
2. **Exact `[LT1]` `TRUE` (`v_min = 1`) Single-Point `w_* = -1/2` Unification (`∀ k ≥ 1`)**:
   - `uFix3 1 N = -1`, `t4Map3 N (-inv2Three N) = -1 = uFix3 1 N`;
   - `syrDensR3 1 (k + 1) (-inv2Three (k + 1)) = (1 / 2 : ℝ) * syrDensR3 1 (k + 1) (-1)`;
   - **`deltaY3 1 k (-inv2Three (k + 1)) = (1 / 2 : ℝ) * deltaY3 1 k (-1)`** EXACTLY;
   - Exact single-point `T_4`-correlation at `w_*`:
     `deltaY3 1 k (t4Map3 (k + 1) (-inv2Three (k + 1))) * deltaY3 1 k (-inv2Three (k + 1)) = (1 / 2 : ℝ) * deltaY3 1 k (-1) ^ 2 ≥ 0`!
3. **Exact 3-Model Geometric Separation (`TRUE` vs `SHIFT` vs `V ≥ 2`)**:
   - `TRUE (v_min = 1)`: `uFix3 1 N = -1` and `t4Map3 N (inv2Three N * uFix3 1 N) = uFix3 1 N` (DIRECT HIT on spike!);
   - `SHIFT (v_min = 0)`: `uFix3 0 N = -inv2Three N`, `t4Map3 N (inv2Three N * uFix3 0 N) = 0` (HITS `0`!),
     `t4Map3 N (uFix3 0 N) = -1`, and `syrDensR3 0 (N + 1) (-1) = (1 / 2 : ℝ) * syrDensR3 0 (N + 1) (-2)` (INACTIVE!);
   - `V ≥ 2 (v_min = 2)`: `uFix3 2 N = 1` and `(t4Map3 (N + 1) (inv2Three (N + 1) * uFix3 2 (N + 1))).val % 3 = 0` (DEAD ZONE!). -/
theorem exact_all_vmin_fixed_point_spike_l3_blowup_and_true_wstar_unification :
    -- (1) Universal fixed-point spike, strict exponential step growth, & unconditional L^3 blowup (9/8)^N:
    (∀ (v_min N : ℕ),
      branchEmbThree v_min N 0 (uFix3 v_min N) = uFix3 v_min (N + 1) ∧
      (3 / 2 : ℝ) * syrDensR3 v_min N (uFix3 v_min N) < syrDensR3 v_min (N + 1) (uFix3 v_min (N + 1)) ∧
      (3 / 2 : ℝ) ^ N ≤ syrDensR3 v_min N (uFix3 v_min N) ∧
      (1 ≤ N → 2 * (3 / 2 : ℝ) ^ (N - 1) ≤ syrDensR3 v_min N (uFix3 v_min N)) ∧
      (9 / 8 : ℝ) ^ N ≤ (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 3) ∧
    -- (2) Exact [LT1] TRUE (v_min = 1) single-point w_* = -1/2 unification:
    ((∀ N : ℕ, uFix3 1 N = -1 ∧ t4Map3 N (-inv2Three N) = -1) ∧
      (∀ N : ℕ, syrDensR3 1 (N + 1) (-inv2Three (N + 1)) = (1 / 2 : ℝ) * syrDensR3 1 (N + 1) (-1)) ∧
      (∀ k : ℕ, 1 ≤ k →
        deltaY3 1 k (-inv2Three (k + 1)) = (1 / 2 : ℝ) * deltaY3 1 k (-1) ∧
        deltaY3 1 k (t4Map3 (k + 1) (-inv2Three (k + 1))) * deltaY3 1 k (-inv2Three (k + 1)) =
          (1 / 2 : ℝ) * deltaY3 1 k (-1) ^ 2)) ∧
    -- (3) Exact 3-model separation (TRUE direct hit vs SHIFT 0 / inactive -1 vs V ≥ 2 dead zone):
    ((∀ N : ℕ, t4Map3 N (inv2Three N * uFix3 1 N) = uFix3 1 N) ∧
      (∀ N : ℕ, uFix3 0 N = -inv2Three N ∧
        t4Map3 N (inv2Three N * uFix3 0 N) = 0 ∧
        t4Map3 N (uFix3 0 N) = -1 ∧
        syrDensR3 0 (N + 1) (-1) = (1 / 2 : ℝ) * syrDensR3 0 (N + 1) (-2)) ∧
      (∀ N : ℕ, uFix3 2 N = 1 ∧
        (t4Map3 (N + 1) (inv2Three (N + 1) * uFix3 2 (N + 1))).val % 3 = 0)) := by
  have hstep_gt : ∀ (v_min N : ℕ),
      (3 / 2 : ℝ) * syrDensR3 v_min N (uFix3 v_min N) < syrDensR3 v_min (N + 1) (uFix3 v_min (N + 1)) := by
    intro v_min N
    have heq := syrStepLR3_two_term_eq v_min N (syrDensR3 v_min N) (uFix3 v_min (N + 1))
    change syrDensR3 v_min (N + 1) (uFix3 v_min (N + 1)) -
        (1 / 2 : ℝ) * syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) =
      syrSource3 v_min N (syrDensR3 v_min N) (uFix3 v_min (N + 1)) at heq
    have hsrc : syrSource3 v_min N (syrDensR3 v_min N) (uFix3 v_min (N + 1)) =
        (3 / 2 : ℝ) * syrDensR3 v_min N (uFix3 v_min N) := by
      rw [← branchEmbThree_uFix3 v_min N]
      rcases branchEmbThree_mod3_zero v_min N (uFix3 v_min N) with ⟨hm1, _⟩
      unfold syrSource3; simp only [hm1, ↓reduceIte]
      have h2 := two_pow_mul_branchEmbThree v_min N 0 (uFix3 v_min N)
      simp only [Fin.val_zero, add_zero] at h2
      have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * branchEmbThree v_min N 0 (uFix3 v_min N) - 1).val =
          3 * (uFix3 v_min N).val := by
        rw [h2, show ((3 * (uFix3 v_min N).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 =
          ((3 * (uFix3 v_min N).val : ℕ) : ZMod (3 ^ (N + 1))) by push_cast; ring,
          ZMod.val_natCast, Nat.mod_eq_of_lt (by have := three_mul_val_add_one_lt N (uFix3 v_min N); omega)]
      rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
    have h2ne0 : (2 * uFix3 v_min (N + 1)).val % 3 ≠ 0 := by
      have h := val_mod3_two_pow_mul N 1 (uFix3 v_min (N + 1))
      simp only [pow_one] at h; rw [h]
      have hne := (uFix3_mod3_active v_min N).2; omega
    have hpos2 : 0 < syrDensR3 v_min (N + 1) (2 * uFix3 v_min (N + 1)) :=
      syrDensR3_pos_on_units v_min (N + 1) _ (fun _ => h2ne0)
    linarith
  have hfloor : ∀ (v_min N : ℕ), (3 / 2 : ℝ) ^ N ≤ syrDensR3 v_min N (uFix3 v_min N) := by
    intro v_min N; induction N with
    | zero => simp [syrDensR3]
    | succ N ih =>
      have hs := hstep_gt v_min N
      rw [pow_succ']
      linarith
  have hfloor1 : ∀ (v_min N : ℕ), 1 ≤ N → 2 * (3 / 2 : ℝ) ^ (N - 1) ≤ syrDensR3 v_min N (uFix3 v_min N) := by
    intro v_min N hN
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
    induction m with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one]
      have hact := (uFix3_mod3_active v_min 0).1
      rcases syrDensR3_one_eval v_min with ⟨_, he, ho⟩
      rcases zmod3_cases (uFix3 v_min 1) with h0 | h1 | h2
      · rw [h0] at hact; simp at hact
      · rw [h1] at hact ⊢
        have hv : (1 : ZMod (3 ^ 1)).val = 1 := by decide
        rw [hv, mul_one] at hact
        by_cases hp : v_min % 2 = 0
        · rw [(he hp).1]
        · have := (two_pow_mod3_cases v_min).2 (by omega); omega
      · rw [h2] at hact ⊢
        have hv : (2 : ZMod (3 ^ 1)).val = 2 := by decide
        rw [hv] at hact
        by_cases hp : v_min % 2 = 0
        · have := (two_pow_mod3_cases v_min).1 hp; rw [Nat.mul_mod, this] at hact; omega
        · rw [(ho (by omega)).2]
    | succ m ihm =>
      have hs := hstep_gt v_min (m + 1)
      have hih := ihm (by omega)
      rw [show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, pow_succ']
      linarith
  have hl3 : ∀ (v_min N : ℕ),
      (9 / 8 : ℝ) ^ N ≤ (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 3 := by
    intro v_min N
    have hsingle := Finset.single_le_sum (f := fun u : ZMod (3 ^ N) => syrDensR3 v_min N u ^ 3)
      (fun u _ => pow_nonneg (syrDensR3_nonneg v_min N u) 3) (Finset.mem_univ (uFix3 v_min N))
    have hpow3 : ((3 / 2 : ℝ) ^ N) ^ 3 ≤ syrDensR3 v_min N (uFix3 v_min N) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (hfloor v_min N) 3
    have hmul := mul_le_mul_of_nonneg_left (le_trans hpow3 hsingle) (by positivity : (0 : ℝ) ≤ (3 ^ N : ℝ)⁻¹)
    have hlhs : (9 / 8 : ℝ) ^ N = (3 ^ N : ℝ)⁻¹ * ((3 / 2 : ℝ) ^ N) ^ 3 := by
      rw [← pow_mul, mul_comm N 3, pow_mul, ← inv_pow, ← mul_pow]; congr 1; norm_num
    linarith
  have hu1 : ∀ N : ℕ, uFix3 1 N = -1 := by
    intro N
    have h := uFix3_spec 1 N
    simp only [pow_one] at h
    linear_combination -h
  have hu0 : ∀ N : ℕ, uFix3 0 N = -inv2Three N := by
    intro N
    have h := uFix3_spec 0 N
    simp only [pow_zero] at h
    have h2 : (2 : ZMod (3 ^ N)) * uFix3 0 N = -1 := by linear_combination -h
    have h3 : inv2Three N * ((2 : ZMod (3 ^ N)) * uFix3 0 N) = inv2Three N * (-1) := congrArg _ h2
    rw [← mul_assoc, inv2Three_mul_two, one_mul] at h3
    linear_combination h3
  have hu2 : ∀ N : ℕ, uFix3 2 N = 1 := by
    intro N
    have h := uFix3_spec 2 N
    have h43 : (2 : ZMod (3 ^ N)) ^ 2 - 3 = 1 := by ring
    rw [h43, one_mul] at h; exact h
  have ht4_wstar : ∀ N : ℕ, t4Map3 N (-inv2Three N) = -1 := by
    intro N; unfold t4Map3
    have h := two_mul_inv2Three N
    calc (4 : ZMod (3 ^ N)) * (-inv2Three N) + 1
        = -(2 * (2 * inv2Three N)) + 1 := by ring
      _ = -(2 * 1) + 1 := by rw [h]
      _ = -1 := by ring
  have htrue_half : ∀ N : ℕ,
      syrDensR3 1 (N + 1) (-inv2Three (N + 1)) = (1 / 2 : ℝ) * syrDensR3 1 (N + 1) (-1) := by
    intro N
    have heq := syrStepLR3_two_term_eq 1 N (syrDensR3 1 N) (-inv2Three (N + 1))
    change syrDensR3 1 (N + 1) (-inv2Three (N + 1)) -
        (1 / 2 : ℝ) * syrDensR3 1 (N + 1) (2 * (-inv2Three (N + 1))) =
      syrSource3 1 N (syrDensR3 1 N) (-inv2Three (N + 1)) at heq
    have h2w : (2 : ZMod (3 ^ (N + 1))) * (-inv2Three (N + 1)) = -1 := by
      have h := two_mul_inv2Three (N + 1); linear_combination -h
    have hnot1 : (2 ^ 1 * (-inv2Three (N + 1)).val) % 3 ≠ 1 := by
      rw [← val_mod3_two_pow_mul N 1 (-inv2Three (N + 1)), pow_one, h2w]
      have hm1 : (-1 : ZMod (3 ^ (N + 1))).val = 3 ^ (N + 1) - 1 := by
        have hlt : 3 ^ (N + 1) - 1 < 3 ^ (N + 1) := by have := three_pow_pos (N + 1); omega
        have hcast : (-1 : ZMod (3 ^ (N + 1))) = ((3 ^ (N + 1) - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [Nat.cast_sub (by have := three_pow_pos (N + 1); omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hm1]
      have h3d : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
      rcases h3d with ⟨q, hq⟩; have hqpos : 1 ≤ q := by have := three_pow_pos (N + 1); omega
      rw [hq]; omega
    unfold syrSource3 at heq
    simp only [hnot1, ↓reduceIte, h2w] at heq
    linarith
  have hproj_inv2 : ∀ k : ℕ, projMod3 k (-inv2Three (k + 1)) = -inv2Three k := by
    intro k
    apply (isUnit_two_zmod3 k).mul_left_cancel
    have hl : (2 : ZMod (3 ^ k)) * projMod3 k (-inv2Three (k + 1)) =
        projMod3 k ((2 : ZMod (3 ^ (k + 1))) * (-inv2Three (k + 1))) := by
      unfold projMod3; rw [map_mul, map_ofNat]
    have h1 : (2 : ZMod (3 ^ (k + 1))) * (-inv2Three (k + 1)) = -1 := by
      have h := two_mul_inv2Three (k + 1); linear_combination -h
    have h2 : (2 : ZMod (3 ^ k)) * (-inv2Three k) = -1 := by
      have h := two_mul_inv2Three k; linear_combination -h
    rw [hl, h1, h2, map_neg, map_one]
  refine ⟨fun v_min N => ⟨branchEmbThree_uFix3 v_min N, hstep_gt v_min N, hfloor v_min N, hfloor1 v_min N, hl3 v_min N⟩,
    ⟨fun N => ⟨hu1 N, ht4_wstar N⟩, htrue_half, ?_⟩, ?_⟩
  · intro k hk
    have hd_half : deltaY3 1 k (-inv2Three (k + 1)) = (1 / 2 : ℝ) * deltaY3 1 k (-1) := by
      unfold deltaY3
      rw [hproj_inv2 k, map_neg, map_one, htrue_half k]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      rw [htrue_half m]; ring
    refine ⟨hd_half, ?_⟩
    rw [ht4_wstar (k + 1), hd_half]; ring
  · refine ⟨?_, ?_, ?_⟩
    · intro N; rw [hu1 N, mul_neg, mul_one, ht4_wstar N]
    · intro N
      have hshift0 : t4Map3 N (inv2Three N * uFix3 0 N) = 0 := by
        rw [hu0 N]; unfold t4Map3
        have h := two_mul_inv2Three N
        calc (4 : ZMod (3 ^ N)) * (inv2Three N * -inv2Three N) + 1
            = -((2 * inv2Three N) * (2 * inv2Three N)) + 1 := by ring
          _ = -(1 * 1) + 1 := by rw [h]
          _ = 0 := by ring
      have hshift_inact : syrDensR3 0 (N + 1) (-1) = (1 / 2 : ℝ) * syrDensR3 0 (N + 1) (-2) := by
        have heq := syrStepLR3_two_term_eq 0 N (syrDensR3 0 N) (-1)
        change syrDensR3 0 (N + 1) (-1) - (1 / 2 : ℝ) * syrDensR3 0 (N + 1) (2 * (-1)) =
          syrSource3 0 N (syrDensR3 0 N) (-1) at heq
        have hnot1 : (2 ^ 0 * (-1 : ZMod (3 ^ (N + 1))).val) % 3 ≠ 1 := by
          have hm1 : (-1 : ZMod (3 ^ (N + 1))).val = 3 ^ (N + 1) - 1 := by
            have hlt : 3 ^ (N + 1) - 1 < 3 ^ (N + 1) := by have := three_pow_pos (N + 1); omega
            have hcast : (-1 : ZMod (3 ^ (N + 1))) = ((3 ^ (N + 1) - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
              rw [Nat.cast_sub (by have := three_pow_pos (N + 1); omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
            rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [pow_zero, one_mul, hm1]
          rcases dvd_pow_self 3 (Nat.succ_ne_zero N) with ⟨q, hq⟩
          have hqpos : 1 ≤ q := by have := three_pow_pos (N + 1); omega
          rw [hq]; omega
        unfold syrSource3 at heq
        simp only [hnot1, ↓reduceIte, show (2 : ZMod (3 ^ (N + 1))) * (-1) = -2 by ring] at heq
        linarith
      exact ⟨hu0 N, hshift0, by rw [hu0 N, ht4_wstar N], hshift_inact⟩
    · intro N
      refine ⟨hu2 N, ?_⟩
      rw [hu2 (N + 1), mul_one]
      have ht3 : t4Map3 (N + 1) (inv2Three (N + 1)) = 3 := by
        unfold t4Map3
        have h := two_mul_inv2Three (N + 1)
        calc (4 : ZMod (3 ^ (N + 1))) * inv2Three (N + 1) + 1
            = 2 * (2 * inv2Three (N + 1)) + 1 := by ring
          _ = 2 * 1 + 1 := by rw [h]
          _ = 3 := by ring
      rw [ht3]
      have hcast3 : (3 : ZMod (3 ^ (N + 1))) = ((3 : ℕ) : ZMod (3 ^ (N + 1))) := rfl
      rw [hcast3, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]


/-- `3`-point fiber around `w_* = -1/2` in `ZMod (3 ^ (k + 1))` (`[LU1]`). -/
noncomputable def wstarFiberSet3 (k : ℕ) : Finset (ZMod (3 ^ (k + 1))) :=
  Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => projMod3 k x = -inv2Three k)

/-- `w_* = -1/2` `3`-point fiber share of `t4AutoCorr3 v_min k 1` (`[LU1]`). -/
noncomputable def t4AutoCorrWstarFiber3 (v_min k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ wstarFiberSet3 k, deltaY3 v_min k (t4Map3 (k + 1) x) * deltaY3 v_min k x

/-- Complement bulk share of `t4AutoCorr3 v_min k 1` (`[LU1]`). -/
noncomputable def t4AutoCorrBulk3 (v_min k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1) \ wstarFiberSet3 k, deltaY3 v_min k (t4Map3 (k + 1) x) * deltaY3 v_min k x

/-- **Theorem 2.2 (`[LU1]`): Exact `TRUE` (`v_min = 1`) Normalized Spike Monotonicity `a_N = h_N(-1)/(3/2)^N`,
Exact `Δ_k h(-1) = (1/3) h_{k+1}(-1) + (1/3) h_{k+1}(-2) > (1/3) h_{k+1}(-1)` Identity,
Exact `(1/9)(3/4)^k` Single-Point Lower Bound, & Exact `w_*`-Fiber vs Bulk Decomposition**:
1. `a_N := syrDensR3 1 N (-1) / (3 / 2 : ℝ) ^ N` is STRICTLY INCREASING for ALL `N : ℕ` (`a_0 = 1 < a_1 = 4/3 < ...`);
2. For EVERY `k ≥ 1`:
   - `deltaY3 1 k (-1) = (1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-1) + (1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-2)`;
   - `(1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-1) < deltaY3 1 k (-1)` AND `(2 / 3 : ℝ) * (3 / 2 : ℝ) ^ k < deltaY3 1 k (-1)`;
   - Single-point `w_* = -1/2` normalized `T_4`-contribution strictly exceeds `(1 / 9 : ℝ) * (3 / 4 : ℝ) ^ k`!
3. Exact `[LU1]` `w_*`-fiber vs bulk split (`∀ v_min, k ≥ 1`):
   `wstarFiberSet3 k ⊆ activeUnitSet3 (k + 1)` AND
   `t4AutoCorr3 v_min k 1 = t4AutoCorrWstarFiber3 v_min k + t4AutoCorrBulk3 v_min k`! -/
theorem exact_true_spike_monotonicity_delta_one_third_and_wstar_fiber_bulk_split :
    -- (1) Strictly increasing normalized spike a_N = h_N(-1) / (3/2)^N:
    (∀ N : ℕ,
      syrDensR3 1 N (-1) / (3 / 2 : ℝ) ^ N < syrDensR3 1 (N + 1) (-1) / (3 / 2 : ℝ) ^ (N + 1)) ∧
    -- (2) Exact Δ_k h(-1) = (1/3) h_{k+1}(-1) + (1/3) h_{k+1}(-2) > (1/3) h_{k+1}(-1) & (1/9)(3/4)^k single-point floor:
    (∀ k : ℕ, 1 ≤ k →
      deltaY3 1 k (-1) = (1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-1) + (1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-2) ∧
      (1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-1) < deltaY3 1 k (-1) ∧
      (2 / 3 : ℝ) * (3 / 2 : ℝ) ^ k < deltaY3 1 k (-1) ∧
      (1 / 9 : ℝ) * (3 / 4 : ℝ) ^ k <
        ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
          (deltaY3 1 k (t4Map3 (k + 1) (-inv2Three (k + 1))) * deltaY3 1 k (-inv2Three (k + 1)))) ∧
    -- (3) Exact w_* = -1/2 3-point fiber vs bulk decomposition (∀ v_min, k ≥ 1):
    (∀ (v_min k : ℕ), 1 ≤ k →
      wstarFiberSet3 k ⊆ activeUnitSet3 (k + 1) ∧
      t4AutoCorr3 v_min k 1 = t4AutoCorrWstarFiber3 v_min k + t4AutoCorrBulk3 v_min k) := by
  have hu1 := fun N => (exact_all_vmin_fixed_point_spike_l3_blowup_and_true_wstar_unification.2.1.1 N).1
  have hrec_m1 : ∀ N : ℕ,
      syrDensR3 1 (N + 1) (-1) = (3 / 2 : ℝ) * syrDensR3 1 N (-1) + (1 / 2 : ℝ) * syrDensR3 1 (N + 1) (-2) := by
    intro N
    have heq := syrStepLR3_two_term_eq 1 N (syrDensR3 1 N) (-1)
    change syrDensR3 1 (N + 1) (-1) - (1 / 2 : ℝ) * syrDensR3 1 (N + 1) (2 * (-1)) =
      syrSource3 1 N (syrDensR3 1 N) (-1) at heq
    rw [show (2 : ZMod (3 ^ (N + 1))) * (-1) = -2 by ring] at heq
    have hsrc : syrSource3 1 N (syrDensR3 1 N) (-1) = (3 / 2 : ℝ) * syrDensR3 1 N (-1) := by
      rw [← hu1 (N + 1), ← branchEmbThree_uFix3 1 N]
      rcases branchEmbThree_mod3_zero 1 N (uFix3 1 N) with ⟨hm1, _⟩
      unfold syrSource3; simp only [hm1, ↓reduceIte]
      have h2 := two_pow_mul_branchEmbThree 1 N 0 (uFix3 1 N)
      simp only [Fin.val_zero, add_zero] at h2
      have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ 1 * branchEmbThree 1 N 0 (uFix3 1 N) - 1).val =
          3 * (uFix3 1 N).val := by
        rw [h2, show ((3 * (uFix3 1 N).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 =
          ((3 * (uFix3 1 N).val : ℕ) : ZMod (3 ^ (N + 1))) by push_cast; ring,
          ZMod.val_natCast, Nat.mod_eq_of_lt (by have := three_mul_val_add_one_lt N (uFix3 1 N); omega)]
      rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val, hu1 N]
    linarith
  have hm2_pos : ∀ N : ℕ, 0 < syrDensR3 1 (N + 1) (-2) := by
    intro N
    apply syrDensR3_pos_on_units 1 (N + 1) (-2)
    intro _
    have hm2 : (-2 : ZMod (3 ^ (N + 1))).val = 3 ^ (N + 1) - 2 := by
      have h3ge : 2 ≤ 3 ^ (N + 1) := by have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hcast : (-2 : ZMod (3 ^ (N + 1))) = ((3 ^ (N + 1) - 2 : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [Nat.cast_sub h3ge, ZMod.natCast_self, Nat.cast_ofNat, zero_sub]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hm2]
    rcases dvd_pow_self 3 (Nat.succ_ne_zero N) with ⟨q, hq⟩
    have hqpos : 1 ≤ q := by have := three_pow_pos (N + 1); omega
    rw [hq]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro N
    have h1 := hrec_m1 N
    have hpos := hm2_pos N
    have h32N : (0 : ℝ) < (3 / 2 : ℝ) ^ N := by positivity
    have h32_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (N + 1) := by positivity
    rw [div_lt_div_iff₀ h32N h32_pos, pow_succ']
    nlinarith
  · intro k hk
    have hrec := hrec_m1 k
    have hpos := hm2_pos k
    have hd_eq : deltaY3 1 k (-1) = (1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-1) + (1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-2) := by
      unfold deltaY3; rw [map_neg, map_one]; linarith
    have hd_gt1 : (1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-1) < deltaY3 1 k (-1) := by linarith
    have hfl := (exact_all_vmin_fixed_point_spike_l3_blowup_and_true_wstar_unification.1 1 (k + 1)).2.2.2.1 (by omega)
    rw [hu1 (k + 1), show k + 1 - 1 = k by omega] at hfl
    have hd_gt2 : (2 / 3 : ℝ) * (3 / 2 : ℝ) ^ k < deltaY3 1 k (-1) := by linarith
    have hpt := (exact_all_vmin_fixed_point_spike_l3_blowup_and_true_wstar_unification.2.1.2.2 k hk).2
    refine ⟨hd_eq, hd_gt1, hd_gt2, ?_⟩
    rw [hpt]
    have hsq_gt : ((2 / 3 : ℝ) * (3 / 2 : ℝ) ^ k) ^ 2 < deltaY3 1 k (-1) ^ 2 := by
      have hl_nn : (0 : ℝ) ≤ (2 / 3 : ℝ) * (3 / 2 : ℝ) ^ k := by positivity
      nlinarith
    have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq_gt (by norm_num : (0 : ℝ) < 1 / 2))
      (inv_pos.mpr (by exact_mod_cast (show 0 < 2 * 3 ^ k by have := three_pow_pos k; omega) : (0 : ℝ) < (2 * 3 ^ k : ℕ)))
    have hlhs : ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ((1 / 2 : ℝ) * ((2 / 3 : ℝ) * (3 / 2 : ℝ) ^ k) ^ 2) =
        (1 / 9 : ℝ) * (3 / 4 : ℝ) ^ k := by
      have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      have h34 : (3 / 4 : ℝ) ^ k = ((3 / 2 : ℝ) ^ 2) ^ k / (3 ^ k : ℝ) := by
        rw [← div_pow]; congr 1; norm_num
      rw [h34]; field_simp [h3ne]; ring
    linarith
  · intro v_min k hk
    have hsub : wstarFiberSet3 k ⊆ activeUnitSet3 (k + 1) := by
      intro x hx
      have hpx : projMod3 k x = -inv2Three k := (Finset.mem_filter.mp hx).2
      have hx_mod : x.val % 3 = (-inv2Three k).val % 3 := by
        have hp : projMod3 k x = (x.val : ZMod (3 ^ k)) := by
          unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [map_natCast]
        have hv := congrArg (fun z : ZMod (3 ^ k) => z.val % 3) (hp.symm.trans hpx)
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at hv
        exact hv
      have hne0 : (-inv2Three k).val % 3 ≠ 0 := by
        intro h0
        have h2w : (2 : ZMod (3 ^ k)) * (-inv2Three k) = -1 := by
          have h := two_mul_inv2Three k; linear_combination -h
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
        have hv := val_mod3_two_pow_mul m 1 (-inv2Three (m + 1))
        simp only [pow_one, h2w] at hv
        rw [Nat.mul_mod, h0] at hv
        have hm1 : (-1 : ZMod (3 ^ (m + 1))).val = 3 ^ (m + 1) - 1 := by
          have hcast : (-1 : ZMod (3 ^ (m + 1))) = ((3 ^ (m + 1) - 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
            rw [Nat.cast_sub (by have := three_pow_pos (m + 1); omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
          rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := three_pow_pos (m + 1); omega)]
        rw [hm1] at hv
        rcases dvd_pow_self 3 (Nat.succ_ne_zero m) with ⟨q, hq⟩
        have hqpos : 1 ≤ q := by have := three_pow_pos (m + 1); omega
        rw [hq] at hv; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_mod]; exact hne0⟩
    refine ⟨hsub, ?_⟩
    unfold t4AutoCorr3 t4AutoCorrWstarFiber3 t4AutoCorrBulk3
    simp only [Function.iterate_one]
    rw [← mul_add]; congr 1
    exact (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)

/-!
## Section 3: `[LT3A]` Exact 10-Line Unconditional All-`v_min` `3`-Adic Harnack Fiber Monotonicity
## & Sharp Level-`2` Bounds (`2/7 ≤ h_N/h_{N-1} ≤ 11/7` [Odd], `3/7 ≤ h_N/h_{N-1} ≤ 12/7` [Even])
-/

/-- Exact level-`2` Harnack lower floor (`3/7` for even `v_min`, `2/7` for odd `v_min`). -/
noncomputable def harnackLo0 (v_min : ℕ) : ℝ :=
  if v_min % 2 = 0 then 3 / 7 else 2 / 7

/-- Exact level-`2` Harnack upper ceiling (`12/7` for even `v_min`, `11/7` for odd `v_min`). -/
noncomputable def harnackHi0 (v_min : ℕ) : ℝ :=
  if v_min % 2 = 0 then 12 / 7 else 11 / 7

/-- `activeUnitSet3 N` is nonempty whenever `1 ≤ N`. -/
lemma activeUnitSet3_nonempty (N : ℕ) (hN : 1 ≤ N) : (activeUnitSet3 N).Nonempty := by
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have h1ne : 3 ^ N ≠ 1 := by
    have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN; omega
  rw [ZMod.val_one'' h1ne]; decide

/-- Minimum fiber ratio `t_min(k + 2) = min_{3 ∤ u} h_{k+2}(u) / h_{k+1}(π u)` (`[LT3A]`). -/
noncomputable def harnackMin3 (v_min k : ℕ) : ℝ :=
  (activeUnitSet3 (k + 2)).inf' (activeUnitSet3_nonempty (k + 2) (by omega))
    (fun u => syrDensR3 v_min (k + 2) u / syrDensR3 v_min (k + 1) (projMod3 (k + 1) u))

/-- Maximum fiber ratio `t_max(k + 2) = max_{3 ∤ u} h_{k+2}(u) / h_{k+1}(π u)` (`[LT3A]`). -/
noncomputable def harnackMax3 (v_min k : ℕ) : ℝ :=
  (activeUnitSet3 (k + 2)).sup' (activeUnitSet3_nonempty (k + 2) (by omega))
    (fun u => syrDensR3 v_min (k + 2) u / syrDensR3 v_min (k + 1) (projMod3 (k + 1) u))

private lemma projMod3_mod3_eq (N : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ (N + 1))) :
    (projMod3 N u).val % 3 = u.val % 3 := by
  have hp : projMod3 N u = (u.val : ZMod (3 ^ N)) := by
    unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val u]; rw [map_natCast]
  rw [hp, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma harnack_step_preserve_lo (v_min m : ℕ) (c : ℝ)
    (hprev : ∀ x : ZMod (3 ^ (m + 2)), c * syrDensR3 v_min (m + 1) (projMod3 (m + 1) x) ≤ syrDensR3 v_min (m + 2) x) :
    ∀ u : ZMod (3 ^ (m + 3)), c * syrDensR3 v_min (m + 2) (projMod3 (m + 2) u) ≤ syrDensR3 v_min (m + 3) u := by
  intro u
  let d : ZMod (3 ^ (m + 3)) → ℝ := fun y =>
    syrDensR3 v_min (m + 3) y - c * syrDensR3 v_min (m + 2) (projMod3 (m + 2) y)
  have hd : ∀ y : ZMod (3 ^ (m + 3)), 0 ≤ d y - (1 / 2 : ℝ) * d (2 * y) := by
    intro y
    have hhi : syrDensR3 v_min (m + 3) y - (1 / 2 : ℝ) * syrDensR3 v_min (m + 3) (2 * y) =
        syrSource3 v_min (m + 2) (syrDensR3 v_min (m + 2)) y :=
      syrStepLR3_two_term_eq v_min (m + 2) (syrDensR3 v_min (m + 2)) y
    have hlo : syrDensR3 v_min (m + 2) (projMod3 (m + 2) y) -
        (1 / 2 : ℝ) * syrDensR3 v_min (m + 2) (2 * projMod3 (m + 2) y) =
        syrSource3 v_min (m + 1) (syrDensR3 v_min (m + 1)) (projMod3 (m + 2) y) :=
      syrStepLR3_two_term_eq v_min (m + 1) (syrDensR3 v_min (m + 1)) (projMod3 (m + 2) y)
    have hp2 : projMod3 (m + 2) (2 * y) = 2 * projMod3 (m + 2) y := by
      unfold projMod3; rw [map_mul, map_ofNat]
    have hdiff : d y - (1 / 2 : ℝ) * d (2 * y) =
        syrSource3 v_min (m + 2) (syrDensR3 v_min (m + 2)) y -
        c * syrSource3 v_min (m + 1) (syrDensR3 v_min (m + 1)) (projMod3 (m + 2) y) := by
      dsimp only [d]; rw [hp2]; linear_combination hhi - c * hlo
    rw [hdiff]
    have hmod_eq : (2 ^ v_min * (projMod3 (m + 2) y).val) % 3 = (2 ^ v_min * y.val) % 3 := by
      rw [Nat.mul_mod, projMod3_mod3_eq (m + 2) (by omega) y, ← Nat.mul_mod]
    unfold syrSource3
    by_cases hm1 : (2 ^ v_min * y.val) % 3 = 1
    · have hm1' : (2 ^ v_min * (projMod3 (m + 2) y).val) % 3 = 1 := hmod_eq.trans hm1
      simp only [hm1, hm1', ↓reduceIte]
      have hpx := projMod3_div3_active v_min (m + 1) y hm1
      rw [← hpx]
      have hle := hprev ((((2 : ZMod (3 ^ (m + 3))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ (m + 2)))
      linarith
    · have hm1' : (2 ^ v_min * (projMod3 (m + 2) y).val) % 3 ≠ 1 := by rw [hmod_eq]; exact hm1
      simp only [hm1, hm1', ↓reduceIte]; linarith
  have hnn := one_sub_half_R2_nonneg (m + 2) d hd u
  dsimp only [d] at hnn; linarith

private lemma harnack_step_preserve_hi (v_min m : ℕ) (c : ℝ)
    (hprev : ∀ x : ZMod (3 ^ (m + 2)), syrDensR3 v_min (m + 2) x ≤ c * syrDensR3 v_min (m + 1) (projMod3 (m + 1) x)) :
    ∀ u : ZMod (3 ^ (m + 3)), syrDensR3 v_min (m + 3) u ≤ c * syrDensR3 v_min (m + 2) (projMod3 (m + 2) u) := by
  intro u
  let d : ZMod (3 ^ (m + 3)) → ℝ := fun y =>
    c * syrDensR3 v_min (m + 2) (projMod3 (m + 2) y) - syrDensR3 v_min (m + 3) y
  have hd : ∀ y : ZMod (3 ^ (m + 3)), 0 ≤ d y - (1 / 2 : ℝ) * d (2 * y) := by
    intro y
    have hhi : syrDensR3 v_min (m + 3) y - (1 / 2 : ℝ) * syrDensR3 v_min (m + 3) (2 * y) =
        syrSource3 v_min (m + 2) (syrDensR3 v_min (m + 2)) y :=
      syrStepLR3_two_term_eq v_min (m + 2) (syrDensR3 v_min (m + 2)) y
    have hlo : syrDensR3 v_min (m + 2) (projMod3 (m + 2) y) -
        (1 / 2 : ℝ) * syrDensR3 v_min (m + 2) (2 * projMod3 (m + 2) y) =
        syrSource3 v_min (m + 1) (syrDensR3 v_min (m + 1)) (projMod3 (m + 2) y) :=
      syrStepLR3_two_term_eq v_min (m + 1) (syrDensR3 v_min (m + 1)) (projMod3 (m + 2) y)
    have hp2 : projMod3 (m + 2) (2 * y) = 2 * projMod3 (m + 2) y := by
      unfold projMod3; rw [map_mul, map_ofNat]
    have hdiff : d y - (1 / 2 : ℝ) * d (2 * y) =
        c * syrSource3 v_min (m + 1) (syrDensR3 v_min (m + 1)) (projMod3 (m + 2) y) -
        syrSource3 v_min (m + 2) (syrDensR3 v_min (m + 2)) y := by
      dsimp only [d]; rw [hp2]; linear_combination c * hlo - hhi
    rw [hdiff]
    have hmod_eq : (2 ^ v_min * (projMod3 (m + 2) y).val) % 3 = (2 ^ v_min * y.val) % 3 := by
      rw [Nat.mul_mod, projMod3_mod3_eq (m + 2) (by omega) y, ← Nat.mul_mod]
    unfold syrSource3
    by_cases hm1 : (2 ^ v_min * y.val) % 3 = 1
    · have hm1' : (2 ^ v_min * (projMod3 (m + 2) y).val) % 3 = 1 := hmod_eq.trans hm1
      simp only [hm1, hm1', ↓reduceIte]
      have hpx := projMod3_div3_active v_min (m + 1) y hm1
      rw [← hpx]
      have hle := hprev ((((2 : ZMod (3 ^ (m + 3))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ (m + 2)))
      linarith
    · have hm1' : (2 ^ v_min * (projMod3 (m + 2) y).val) % 3 ≠ 1 := by rw [hmod_eq]; exact hm1
      simp only [hm1, hm1', ↓reduceIte]; linarith
  have hnn := one_sub_half_R2_nonneg (m + 2) d hd u
  dsimp only [d] at hnn; linarith

private lemma syrDensR3_one_of_mod3 (v_min : ℕ) (w : ZMod (3 ^ 1)) (hw : w.val % 3 ≠ 0) :
    ((2 ^ v_min * w.val) % 3 = 1 → syrDensR3 v_min 1 w = 2) ∧
    ((2 ^ v_min * w.val) % 3 ≠ 1 → syrDensR3 v_min 1 w = 1) := by
  rcases syrDensR3_one_eval v_min with ⟨_, he, ho⟩
  constructor <;> intro hm <;> rcases zmod3_cases w with rfl | rfl | rfl
  · exact absurd (by decide) hw
  · have hv : (1 : ZMod (3 ^ 1)).val = 1 := by decide
    rw [hv, mul_one] at hm
    by_cases hp : v_min % 2 = 0
    · exact (he hp).1
    · have := (two_pow_mod3_cases v_min).2 (by omega); omega
  · have hv : (2 : ZMod (3 ^ 1)).val = 2 := by decide
    rw [hv] at hm
    by_cases hp : v_min % 2 = 0
    · have := (two_pow_mod3_cases v_min).1 hp; rw [Nat.mul_mod, this] at hm; omega
    · exact (ho (by omega)).2
  · exact absurd (by decide) hw
  · have hv : (1 : ZMod (3 ^ 1)).val = 1 := by decide
    rw [hv, mul_one] at hm
    by_cases hp : v_min % 2 = 0
    · have := (two_pow_mod3_cases v_min).1 hp; omega
    · exact (ho (by omega)).1
  · have hv : (2 : ZMod (3 ^ 1)).val = 2 := by decide
    rw [hv] at hm
    by_cases hp : v_min % 2 = 0
    · exact (he hp).2
    · have := (two_pow_mod3_cases v_min).2 (by omega); rw [Nat.mul_mod, this] at hm; omega

private lemma harnack_level_two_exact (v_min : ℕ) :
    (∀ u : ZMod (3 ^ 2),
      harnackLo0 v_min * syrDensR3 v_min 1 (projMod3 1 u) ≤ syrDensR3 v_min 2 u ∧
      syrDensR3 v_min 2 u ≤ harnackHi0 v_min * syrDensR3 v_min 1 (projMod3 1 u)) ∧
    (∃ u_lo : ZMod (3 ^ 2), u_lo.val % 3 ≠ 0 ∧
      syrDensR3 v_min 2 u_lo = harnackLo0 v_min * syrDensR3 v_min 1 (projMod3 1 u_lo)) ∧
    (∃ u_hi : ZMod (3 ^ 2), u_hi.val % 3 ≠ 0 ∧
      syrDensR3 v_min 2 u_hi = harnackHi0 v_min * syrDensR3 v_min 1 (projMod3 1 u_hi)) := by
  have hu1_bounds : ∀ z : ZMod (3 ^ 1),
      (v_min % 2 = 0 → (4 / 7 : ℝ) ≤ resolventFR3 1 (syrDensR3 v_min 1) z ∧ resolventFR3 1 (syrDensR3 v_min 1) z ≤ 16 / 7) ∧
      (v_min % 2 = 1 → (8 / 21 : ℝ) ≤ resolventFR3 1 (syrDensR3 v_min 1) z ∧ resolventFR3 1 (syrDensR3 v_min 1) z ≤ 44 / 21) := by
    intro z; rcases resolventFR3_one_eval v_min with ⟨he, ho⟩
    constructor
    · intro hp; rcases he hp with ⟨a, b, c⟩
      rcases zmod3_cases z with rfl | rfl | rfl <;> [rw [a]; rw [b]; rw [c]] <;> norm_num
    · intro hp; rcases ho hp with ⟨a, b, c⟩
      rcases zmod3_cases z with rfl | rfl | rfl <;> [rw [a]; rw [b]; rw [c]] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro u
    by_cases hu0 : u.val % 3 = 0
    · have hp0 : (projMod3 1 u).val % 3 = 0 := by rw [projMod3_mod3_eq 1 le_rfl u, hu0]
      rw [syrDensR3_zero_on_mul3 v_min 2 (by decide) u hu0,
        syrDensR3_zero_on_mul3 v_min 1 le_rfl (projMod3 1 u) hp0]; norm_num
    · have hp_ne : (projMod3 1 u).val % 3 ≠ 0 := by rw [projMod3_mod3_eq 1 le_rfl u]; exact hu0
      have hmod_eq : (2 ^ v_min * (projMod3 1 u).val) % 3 = (2 ^ v_min * u.val) % 3 := by
        rw [Nat.mul_mod, projMod3_mod3_eq 1 le_rfl u, ← Nat.mul_mod]
      change _ ≤ liftER3 v_min 1 (resolventFR3 1 (syrDensR3 v_min 1)) u ∧
        liftER3 v_min 1 (resolventFR3 1 (syrDensR3 v_min 1)) u ≤ _
      unfold liftER3 harnackLo0 harnackHi0
      simp only [hu0, ↓reduceIte]
      by_cases hm1 : (2 ^ v_min * u.val) % 3 = 1
      · have h1v : syrDensR3 v_min 1 (projMod3 1 u) = 2 :=
          (syrDensR3_one_of_mod3 v_min (projMod3 1 u) hp_ne).1 (hmod_eq.trans hm1)
        simp only [hm1, ↓reduceIte, h1v]
        by_cases hp : v_min % 2 = 0
        · rcases (hu1_bounds ((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ) : ZMod (3 ^ 1))).1 hp with ⟨hlo, hhi⟩
          simp only [hp, ↓reduceIte]; constructor <;> linarith
        · rcases (hu1_bounds ((((2 : ZMod (3 ^ 2)) ^ v_min * u - 1).val / 3 : ℕ) : ZMod (3 ^ 1))).2 (by omega) with ⟨hlo, hhi⟩
          simp only [hp, ↓reduceIte]; constructor <;> linarith
      · have h1v : syrDensR3 v_min 1 (projMod3 1 u) = 1 :=
          (syrDensR3_one_of_mod3 v_min (projMod3 1 u) hp_ne).2 (by rw [hmod_eq]; exact hm1)
        simp only [hm1, ↓reduceIte, h1v]
        by_cases hp : v_min % 2 = 0
        · rcases (hu1_bounds ((((2 : ZMod (3 ^ 2)) ^ (v_min + 1) * u - 1).val / 3 : ℕ) : ZMod (3 ^ 1))).1 hp with ⟨hlo, hhi⟩
          simp only [hp, ↓reduceIte]; constructor <;> linarith
        · rcases (hu1_bounds ((((2 : ZMod (3 ^ 2)) ^ (v_min + 1) * u - 1).val / 3 : ℕ) : ZMod (3 ^ 1))).2 (by omega) with ⟨hlo, hhi⟩
          simp only [hp, ↓reduceIte]; constructor <;> linarith
  · refine ⟨branchEmbThree v_min 1 0 0, (branchEmbThree_mod3_zero v_min 1 0).2, ?_⟩
    set u0 := branchEmbThree v_min 1 0 0
    have hact := branchEmbThree_mod3_zero v_min 1 0
    have h1v : syrDensR3 v_min 1 (projMod3 1 u0) = 2 := by
      apply (syrDensR3_one_of_mod3 v_min (projMod3 1 u0) (by rw [projMod3_mod3_eq 1 le_rfl]; exact hact.2)).1
      rw [Nat.mul_mod, projMod3_mod3_eq 1 le_rfl, ← Nat.mul_mod]; exact hact.1
    change liftER3 v_min 1 (resolventFR3 1 (syrDensR3 v_min 1)) u0 = _
    rw [liftER3_branchEmbThree_zero, h1v]
    unfold harnackLo0; rcases resolventFR3_one_eval v_min with ⟨he, ho⟩
    by_cases hp : v_min % 2 = 0
    · simp only [hp, ↓reduceIte]; rw [(he hp).1]; norm_num
    · simp only [hp, ↓reduceIte]; rw [(ho (by omega)).1]; norm_num
  · by_cases hp : v_min % 2 = 0
    · refine ⟨branchEmbThree v_min 1 0 1, (branchEmbThree_mod3_zero v_min 1 1).2, ?_⟩
      set u1 := branchEmbThree v_min 1 0 1
      have hact := branchEmbThree_mod3_zero v_min 1 1
      have h1v : syrDensR3 v_min 1 (projMod3 1 u1) = 2 := by
        apply (syrDensR3_one_of_mod3 v_min (projMod3 1 u1) (by rw [projMod3_mod3_eq 1 le_rfl]; exact hact.2)).1
        rw [Nat.mul_mod, projMod3_mod3_eq 1 le_rfl, ← Nat.mul_mod]; exact hact.1
      change liftER3 v_min 1 (resolventFR3 1 (syrDensR3 v_min 1)) u1 = _
      rw [liftER3_branchEmbThree_zero, h1v]
      unfold harnackHi0; simp only [hp, ↓reduceIte]; rw [((resolventFR3_one_eval v_min).1 hp).2.1]; norm_num
    · refine ⟨branchEmbThree v_min 1 0 2, (branchEmbThree_mod3_zero v_min 1 2).2, ?_⟩
      set u2 := branchEmbThree v_min 1 0 2
      have hact := branchEmbThree_mod3_zero v_min 1 2
      have h1v : syrDensR3 v_min 1 (projMod3 1 u2) = 2 := by
        apply (syrDensR3_one_of_mod3 v_min (projMod3 1 u2) (by rw [projMod3_mod3_eq 1 le_rfl]; exact hact.2)).1
        rw [Nat.mul_mod, projMod3_mod3_eq 1 le_rfl, ← Nat.mul_mod]; exact hact.1
      change liftER3 v_min 1 (resolventFR3 1 (syrDensR3 v_min 1)) u2 = _
      rw [liftER3_branchEmbThree_zero, h1v]
      unfold harnackHi0; simp only [hp, ↓reduceIte]; rw [((resolventFR3_one_eval v_min).2 (by omega)).2.2]; norm_num

/-- **Theorem 3.1 (`[LT3A]`): Unconditional All-`v_min` `3`-Adic Harnack Fiber Monotonicity,
Sharp Level-`2` Bounds (`2/7 ≤ h_N/h_{N-1} ≤ 11/7` [Odd], `3/7 ≤ h_N/h_{N-1} ≤ 12/7` [Even]),
& Global Exponential Density Envelope**:
1. **Exact Level-by-Level Monotonicity (`∀ v_min, k : ℕ`)**:
   - `harnackMin3 v_min k ≤ harnackMin3 v_min (k + 1)` (monotonically non-decreasing!);
   - `harnackMax3 v_min (k + 1) ≤ harnackMax3 v_min k` (monotonically non-increasing!);
2. **Exact Sharp Level-`2` Anchors (`∀ v_min : ℕ`)**:
   - `harnackMin3 v_min 0 = harnackLo0 v_min` (`2/7` odd `v_min`, `3/7` even `v_min`);
   - `harnackMax3 v_min 0 = harnackHi0 v_min` (`11/7` odd `v_min`, `12/7` even `v_min`);
3. **Unconditional All-Level Fiber Sandwich (`∀ v_min, k : ℕ, ∀ u : ZMod (3 ^ (k + 2))`)**:
   `harnackLo0 v_min * syrDensR3 v_min (k + 1) (projMod3 (k + 1) u) ≤ syrDensR3 v_min (k + 2) u` ∧
   `syrDensR3 v_min (k + 2) u ≤ harnackHi0 v_min * syrDensR3 v_min (k + 1) (projMod3 (k + 1) u)`;
4. **Global Pointwise Exponential Envelope (`∀ v_min, N ≥ 1, ∀ u, u.val % 3 ≠ 0`)**:
   `harnackLo0 v_min ^ (N - 1) ≤ syrDensR3 v_min N u ≤ 2 * harnackHi0 v_min ^ (N - 1)`! -/
theorem exact_all_vmin_three_adic_harnack_fiber_monotonicity_and_sharp_bounds :
    -- (1) Exact level-by-level monotonicity of harnackMin3 and harnackMax3:
    (∀ (v_min k : ℕ),
      harnackMin3 v_min k ≤ harnackMin3 v_min (k + 1) ∧
      harnackMax3 v_min (k + 1) ≤ harnackMax3 v_min k) ∧
    -- (2) Exact sharp level-2 anchors (2/7, 11/7 for odd v_min; 3/7, 12/7 for even v_min):
    (∀ v_min : ℕ,
      harnackMin3 v_min 0 = harnackLo0 v_min ∧
      harnackMax3 v_min 0 = harnackHi0 v_min) ∧
    -- (3) Unconditional all-level fiber sandwich (∀ v_min, k, u):
    (∀ (v_min k : ℕ) (u : ZMod (3 ^ (k + 2))),
      harnackLo0 v_min * syrDensR3 v_min (k + 1) (projMod3 (k + 1) u) ≤ syrDensR3 v_min (k + 2) u ∧
      syrDensR3 v_min (k + 2) u ≤ harnackHi0 v_min * syrDensR3 v_min (k + 1) (projMod3 (k + 1) u)) ∧
    -- (4) Global pointwise exponential envelope on all units (∀ v_min, N ≥ 1):
    (∀ (v_min N : ℕ), 1 ≤ N → ∀ (u : ZMod (3 ^ N)), u.val % 3 ≠ 0 →
      harnackLo0 v_min ^ (N - 1) ≤ syrDensR3 v_min N u ∧
      syrDensR3 v_min N u ≤ 2 * harnackHi0 v_min ^ (N - 1)) := by
  have hmono : ∀ (v_min k : ℕ),
      harnackMin3 v_min k ≤ harnackMin3 v_min (k + 1) ∧
      harnackMax3 v_min (k + 1) ≤ harnackMax3 v_min k := by
    intro v_min k
    have hprev_lo : ∀ x : ZMod (3 ^ (k + 2)),
        harnackMin3 v_min k * syrDensR3 v_min (k + 1) (projMod3 (k + 1) x) ≤ syrDensR3 v_min (k + 2) x := by
      intro x
      by_cases hx0 : x.val % 3 = 0
      · have hp0 : (projMod3 (k + 1) x).val % 3 = 0 := by rw [projMod3_mod3_eq (k + 1) (by omega) x, hx0]
        rw [syrDensR3_zero_on_mul3 v_min (k + 2) (by omega) x hx0,
          syrDensR3_zero_on_mul3 v_min (k + 1) (by omega) _ hp0, mul_zero]
      · have hle : harnackMin3 v_min k ≤ syrDensR3 v_min (k + 2) x / syrDensR3 v_min (k + 1) (projMod3 (k + 1) x) :=
          Finset.inf'_le (f := fun u : ZMod (3 ^ (k + 2)) => syrDensR3 v_min (k + 2) u / syrDensR3 v_min (k + 1) (projMod3 (k + 1) u))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩)
        have hpos : 0 < syrDensR3 v_min (k + 1) (projMod3 (k + 1) x) :=
          syrDensR3_pos_on_units v_min (k + 1) _ (fun _ => by rw [projMod3_mod3_eq (k + 1) (by omega) x]; exact hx0)
        exact (le_div_iff₀ hpos).mp hle
    have hprev_hi : ∀ x : ZMod (3 ^ (k + 2)),
        syrDensR3 v_min (k + 2) x ≤ harnackMax3 v_min k * syrDensR3 v_min (k + 1) (projMod3 (k + 1) x) := by
      intro x
      by_cases hx0 : x.val % 3 = 0
      · have hp0 : (projMod3 (k + 1) x).val % 3 = 0 := by rw [projMod3_mod3_eq (k + 1) (by omega) x, hx0]
        rw [syrDensR3_zero_on_mul3 v_min (k + 2) (by omega) x hx0,
          syrDensR3_zero_on_mul3 v_min (k + 1) (by omega) _ hp0, mul_zero]
      · have hle : syrDensR3 v_min (k + 2) x / syrDensR3 v_min (k + 1) (projMod3 (k + 1) x) ≤ harnackMax3 v_min k :=
          Finset.le_sup' (f := fun u : ZMod (3 ^ (k + 2)) => syrDensR3 v_min (k + 2) u / syrDensR3 v_min (k + 1) (projMod3 (k + 1) u))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩)
        have hpos : 0 < syrDensR3 v_min (k + 1) (projMod3 (k + 1) x) :=
          syrDensR3_pos_on_units v_min (k + 1) _ (fun _ => by rw [projMod3_mod3_eq (k + 1) (by omega) x]; exact hx0)
        exact (div_le_iff₀ hpos).mp hle
    have hnext_lo := harnack_step_preserve_lo v_min k (harnackMin3 v_min k) hprev_lo
    have hnext_hi := harnack_step_preserve_hi v_min k (harnackMax3 v_min k) hprev_hi
    constructor
    · exact Finset.le_inf' _ _ fun u hu => by
        have hu_ne : u.val % 3 ≠ 0 := (Finset.mem_filter.mp hu).2
        have hpos : 0 < syrDensR3 v_min (k + 2) (projMod3 (k + 2) u) :=
          syrDensR3_pos_on_units v_min (k + 2) _ (fun _ => by rw [projMod3_mod3_eq (k + 2) (by omega) u]; exact hu_ne)
        exact (le_div_iff₀ hpos).mpr (hnext_lo u)
    · exact Finset.sup'_le _ _ fun u hu => by
        have hu_ne : u.val % 3 ≠ 0 := (Finset.mem_filter.mp hu).2
        have hpos : 0 < syrDensR3 v_min (k + 2) (projMod3 (k + 2) u) :=
          syrDensR3_pos_on_units v_min (k + 2) _ (fun _ => by rw [projMod3_mod3_eq (k + 2) (by omega) u]; exact hu_ne)
        exact (div_le_iff₀ hpos).mpr (hnext_hi u)
  have hbase : ∀ v_min : ℕ, harnackMin3 v_min 0 = harnackLo0 v_min ∧ harnackMax3 v_min 0 = harnackHi0 v_min := by
    intro v_min
    rcases harnack_level_two_exact v_min with ⟨hbd, ⟨u_lo, hlo_ne, hlo_eq⟩, ⟨u_hi, hhi_ne, hhi_eq⟩⟩
    constructor
    · apply le_antisymm
      · have hpos : 0 < syrDensR3 v_min 1 (projMod3 1 u_lo) :=
          syrDensR3_pos_on_units v_min 1 _ (fun _ => by rw [projMod3_mod3_eq 1 le_rfl]; exact hlo_ne)
        have h1 : harnackMin3 v_min 0 ≤ syrDensR3 v_min 2 u_lo / syrDensR3 v_min 1 (projMod3 1 u_lo) :=
          Finset.inf'_le (f := fun u : ZMod (3 ^ 2) => syrDensR3 v_min 2 u / syrDensR3 v_min 1 (projMod3 1 u))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_ne⟩)
        rw [hlo_eq, mul_div_cancel_right₀ _ (ne_of_gt hpos)] at h1; exact h1
      · exact Finset.le_inf' _ _ fun u hu => by
          have hu_ne : u.val % 3 ≠ 0 := (Finset.mem_filter.mp hu).2
          have hpos : 0 < syrDensR3 v_min 1 (projMod3 1 u) :=
            syrDensR3_pos_on_units v_min 1 _ (fun _ => by rw [projMod3_mod3_eq 1 le_rfl]; exact hu_ne)
          exact (le_div_iff₀ hpos).mpr (hbd u).1
    · apply le_antisymm
      · exact Finset.sup'_le _ _ fun u hu => by
          have hu_ne : u.val % 3 ≠ 0 := (Finset.mem_filter.mp hu).2
          have hpos : 0 < syrDensR3 v_min 1 (projMod3 1 u) :=
            syrDensR3_pos_on_units v_min 1 _ (fun _ => by rw [projMod3_mod3_eq 1 le_rfl]; exact hu_ne)
          exact (div_le_iff₀ hpos).mpr (hbd u).2
      · have hpos : 0 < syrDensR3 v_min 1 (projMod3 1 u_hi) :=
          syrDensR3_pos_on_units v_min 1 _ (fun _ => by rw [projMod3_mod3_eq 1 le_rfl]; exact hhi_ne)
        have h1 : syrDensR3 v_min 2 u_hi / syrDensR3 v_min 1 (projMod3 1 u_hi) ≤ harnackMax3 v_min 0 :=
          Finset.le_sup' (f := fun u : ZMod (3 ^ 2) => syrDensR3 v_min 2 u / syrDensR3 v_min 1 (projMod3 1 u))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi_ne⟩)
        rw [hhi_eq, mul_div_cancel_right₀ _ (ne_of_gt hpos)] at h1; exact h1
  have hsand : ∀ (v_min k : ℕ) (u : ZMod (3 ^ (k + 2))),
      harnackLo0 v_min * syrDensR3 v_min (k + 1) (projMod3 (k + 1) u) ≤ syrDensR3 v_min (k + 2) u ∧
      syrDensR3 v_min (k + 2) u ≤ harnackHi0 v_min * syrDensR3 v_min (k + 1) (projMod3 (k + 1) u) := by
    intro v_min k
    induction k with
    | zero => exact (harnack_level_two_exact v_min).1
    | succ k ih =>
      intro u
      exact ⟨harnack_step_preserve_lo v_min k (harnackLo0 v_min) (fun x => (ih x).1) u,
        harnack_step_preserve_hi v_min k (harnackHi0 v_min) (fun x => (ih x).2) u⟩
  refine ⟨hmono, hbase, hsand, ?_⟩
  · intro v_min N hN
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
    induction m with
    | zero =>
      intro u hu
      simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one]
      rcases syrDensR3_one_eval v_min with ⟨_, he, ho⟩
      rcases zmod3_cases u with rfl | rfl | rfl
      · exact absurd (by decide) hu
      · by_cases hp : v_min % 2 = 0
        · rw [(he hp).1]; norm_num
        · rw [(ho (by omega)).1]; norm_num
      · by_cases hp : v_min % 2 = 0
        · rw [(he hp).2]; norm_num
        · rw [(ho (by omega)).2]; norm_num
    | succ m ihm =>
      intro u hu
      have hp_ne : (projMod3 (m + 1) u).val % 3 ≠ 0 := by rw [projMod3_mod3_eq (m + 1) (by omega) u]; exact hu
      rcases ihm (by omega) (projMod3 (m + 1) u) hp_ne with ⟨hlo_ih, hhi_ih⟩
      rcases hsand v_min m u with ⟨hlo_s, hhi_s⟩
      have hlo_pos : 0 ≤ harnackLo0 v_min := by unfold harnackLo0; split_ifs <;> norm_num
      have hhi_pos : 0 ≤ harnackHi0 v_min := by unfold harnackHi0; split_ifs <;> norm_num
      rw [show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, pow_succ']
      constructor
      · exact le_trans (mul_le_mul_of_nonneg_left hlo_ih hlo_pos) hlo_s
      · rw [pow_succ' (harnackHi0 v_min)]
        have h1 := mul_le_mul_of_nonneg_left hhi_ih hhi_pos
        have h2 : harnackHi0 v_min * (2 * harnackHi0 v_min ^ (m + 1 - 1)) =
            2 * (harnackHi0 v_min * harnackHi0 v_min ^ (m + 1 - 1)) := by ring
        linarith

/-!
## Section 4: `[LT3B]` Exact `h_L`-Cancelled `χ²` Bound, Exact Telescoping Shannon-Entropy
## Master Sum, & Jensen `log E[h_N^2]` Bridge (`∀ v_min, N ≥ 1`)
-/

/-- Exact Shannon entropy `H(h_N) = E[h_N log h_N]` of Tao's `3`-adic Syracuse density (`0 * log 0 = 0`). -/
noncomputable def shannonH3 (v_min N : ℕ) : ℝ :=
  (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u * Real.log (syrDensR3 v_min N u)

/-- Exact `h_{k+1}`-weighted `3`-fiber AM–GM defect `E[h_{k+1} (log AM_3(h_{k+2}) - log GM_3(h_{k+2}))]` (`[LT3B]`). -/
noncomputable def weightedAMGMDefect3 (v_min k : ℕ) : ℝ :=
  (3 ^ (k + 1) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1),
      syrDensR3 v_min (k + 1) x *
        (Real.log (syrDensR3 v_min (k + 1) x) -
          fiberAvgR3 (k + 1) (fun v => Real.log (syrDensR3 v_min (k + 2) v)) x)

/-- Exact `h_{k+2}`-cancelled `χ²` shell energy `E[(Δ_{k+1} h)^2 / h_{k+2}]` (`[LT3B]`). -/
noncomputable def chiSqShell3 (v_min k : ℕ) : ℝ :=
  (3 ^ (k + 2) : ℝ)⁻¹ *
    ∑ u ∈ activeUnitSet3 (k + 2),
      (syrDensR3 v_min (k + 2) u - syrDensR3 v_min (k + 1) (projMod3 (k + 1) u)) ^ 2 /
        syrDensR3 v_min (k + 2) u

-- Exact 1-step calculus bridge: ∀ c ∈ (0, 1], ∀ t ≥ c, -log t + t - 1 ≤ c⁻¹ (t log t - t + 1)!
private lemma neg_log_add_sub_one_le_inv_mul_ent {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hct : c ≤ t) :
    -Real.log t + t - 1 ≤ c⁻¹ * (t * Real.log t - t + 1) := by
  let g : ℝ → ℝ := fun x => (x * Real.log x - x + 1) - c * (-Real.log x + x - 1)
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt g (Real.log x - c * (1 - x⁻¹)) x := by
    intro x hx
    have hlog := Real.hasDerivAt_log (ne_of_gt hx)
    have hmul : HasDerivAt (fun y => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul hlog
    have h1 : HasDerivAt (fun y => y * Real.log y - y + 1) (Real.log x) x :=
      ((hmul.sub (hasDerivAt_id x)).add_const (1 : ℝ)).congr_deriv
        (by rw [one_mul, mul_inv_cancel₀ (ne_of_gt hx)]; ring)
    have h2 : HasDerivAt (fun y => -Real.log y + y - 1) (1 - x⁻¹) x :=
      ((hlog.neg.add (hasDerivAt_id x)).sub_const (1 : ℝ)).congr_deriv (by ring)
    exact h1.sub (h2.const_mul c)
  have hg1 : g 1 = 0 := by dsimp only [g]; simp
  have hg_nn : 0 ≤ g t := by
    by_cases ht1 : 1 ≤ t
    · have hmono : MonotoneOn g (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · exact fun x hx => (hderiv x (by have : 1 ≤ x := hx; linarith)).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv x (lt_trans zero_lt_one (by simpa using hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx1 : 1 < x := by simpa using hx
          have hx0 : 0 < x := by linarith
          rw [(hderiv x hx0).deriv]
          have hlog_ge : 1 - x⁻¹ ≤ Real.log x := by
            have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
            rw [Real.log_inv] at h; linarith
          have h1m_nn : 0 ≤ 1 - x⁻¹ := by
            have : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hx1); linarith
          nlinarith
      rw [← hg1]; exact hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) ht1 ht1
    · have ht_le1 : t ≤ 1 := le_of_not_ge ht1
      have hanti : AntitoneOn g (Set.Icc c 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc c 1)
        · exact fun x hx => (hderiv x (by have : c ≤ x := hx.1; linarith)).continuousAt.continuousWithinAt
        · exact fun x hx => (hderiv x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 : 0 < x := by linarith [hx.1]
          rw [(hderiv x hx0).deriv]
          have hlog_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
          have hxm1 : x - 1 = -x * (x⁻¹ - 1) := by field_simp [ne_of_gt hx0]; ring
          have hinv_nn : 0 ≤ x⁻¹ - 1 := by
            have : 1 ≤ x⁻¹ := one_le_inv₀ hx0 |>.mpr (le_of_lt hx.2); linarith
          have hcx : c * (x⁻¹ - 1) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_right (le_of_lt hx.1) hinv_nn
          linarith
      rw [← hg1]; exact hanti ⟨hct, ht_le1⟩ ⟨hc1, le_rfl⟩ ht_le1
  have hmul := mul_nonneg (inv_nonneg.mpr (le_of_lt hc0)) hg_nn
  dsimp only [g] at hmul
  have hrew : c⁻¹ * (t * Real.log t - t + 1 - c * (-Real.log t + t - 1)) =
      c⁻¹ * (t * Real.log t - t + 1) - (-Real.log t + t - 1) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc0), one_mul]
  linarith

private lemma neg_log_add_sub_one_le_chiSq {t : ℝ} (ht : 0 < t) :
    -Real.log t + t - 1 ≤ (t - 1) ^ 2 / t := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  have hid : t + t⁻¹ - 2 = (t - 1) ^ 2 / t := by field_simp [ne_of_gt ht]; ring
  linarith

private lemma syrDensR3_mean_one (v_min N : ℕ) :
    (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u = 1 := by
  induction N with
  | zero =>
    simp only [pow_zero, inv_one, syrDensR3, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, Nat.cast_one]
  | succ N ih =>
    rw [sum_fiber_decomp3 N]
    have hfib : ∀ x : ZMod (3 ^ N),
        syrDensR3 v_min (N + 1) ((x.val : ℕ) : ZMod (3 ^ (N + 1))) +
        syrDensR3 v_min (N + 1) (((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) +
        syrDensR3 v_min (N + 1) (((x.val + 2 * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
        3 * syrDensR3 v_min N x := fun x => by
      have havg := congrFun (fiberAvgR3_syrDensR3 v_min N) x
      unfold fiberAvgR3 at havg; linarith
    simp_rw [hfib, ← Finset.mul_sum]
    have hpow : (3 ^ (N + 1) : ℝ) = 3 * (3 ^ N : ℝ) := pow_succ' 3 N
    have h3ne : (3 ^ N : ℝ) ≠ 0 := by positivity
    have hrew : (3 * (3 ^ N : ℝ))⁻¹ * (3 * ∑ x : ZMod (3 ^ N), syrDensR3 v_min N x) =
        (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), syrDensR3 v_min N x := by
      field_simp [h3ne]
    rw [hpow, hrew, ih]

private lemma shannonH3_one_eval (v_min : ℕ) :
    shannonH3 v_min 1 = (2 / 3 : ℝ) * Real.log 2 := by
  unfold shannonH3
  have hsum3 : ∑ u : ZMod (3 ^ 1), syrDensR3 v_min 1 u * Real.log (syrDensR3 v_min 1 u) =
      syrDensR3 v_min 1 0 * Real.log (syrDensR3 v_min 1 0) +
      syrDensR3 v_min 1 1 * Real.log (syrDensR3 v_min 1 1) +
      syrDensR3 v_min 1 2 * Real.log (syrDensR3 v_min 1 2) := by
    change ∑ u : Fin 3, _ = _; rw [Fin.sum_univ_three]; rfl
  rw [hsum3, pow_one]
  rcases syrDensR3_one_eval v_min with ⟨h0, he, ho⟩
  by_cases hp : v_min % 2 = 0
  · rcases he hp with ⟨h1, h2⟩; rw [h0, h1, h2]; simp; ring
  · rcases ho (by omega) with ⟨h1, h2⟩; rw [h0, h1, h2]; simp; ring

/-- **Theorem 4.1 (`[LT3B]`): Exact `h_L`-Cancelled `χ²` Bound, Exact Telescoping Shannon-Entropy
Master Sum, & Jensen `log E[h_N^2]` Bridge (`∀ v_min, N ≥ 1`)**:
1. **Exact Mass Conservation & Level-`1` Entropy Anchor (`∀ v_min, N`)**:
   - `(3 ^ N : ℝ)⁻¹ * ∑ u, syrDensR3 v_min N u = 1`;
   - `shannonH3 v_min 1 = (2 / 3 : ℝ) * Real.log 2`;
2. **Exact Nonnegativity & `h_L`-Cancelled `χ²` Bound (`∀ v_min, k : ℕ`)**:
   - `0 ≤ weightedAMGMDefect3 v_min k ∧ weightedAMGMDefect3 v_min k ≤ chiSqShell3 v_min k`;
3. **Exact Harnack-Shannon Step Bound & Monotonicity (`∀ v_min, k : ℕ`)**:
   - `0 ≤ shannonH3 v_min (k + 2) - shannonH3 v_min (k + 1)`;
   - `weightedAMGMDefect3 v_min k ≤ (harnackLo0 v_min)⁻¹ * (shannonH3 v_min (k + 2) - shannonH3 v_min (k + 1))`;
4. **Exact Telescoping Shannon-Entropy Master Sum & Jensen `log E[h_N^2]` Bridge (`∀ v_min, N ≥ 1`)**:
   - `∑ k ∈ Finset.range (N - 1), weightedAMGMDefect3 v_min k ≤ (harnackLo0 v_min)⁻¹ * (shannonH3 v_min N - (2 / 3 : ℝ) * Real.log 2)`;
   - `0 ≤ shannonH3 v_min N ∧ shannonH3 v_min N ≤ Real.log ((3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 2)`
     (and for `2 ≤ N`, the average AM–GM defect is bounded by `(harnackLo0 v_min)⁻¹ * (log E[h_N^2] - (2/3) log 2) / (N - 1)`)! -/
theorem exact_all_vmin_chi_sq_telescoping_shannon_entropy_and_jensen_l2_bridge :
    -- (1) Exact mass conservation & level-1 entropy anchor:
    ((∀ v_min N : ℕ, (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u = 1) ∧
      (∀ v_min : ℕ, shannonH3 v_min 1 = (2 / 3 : ℝ) * Real.log 2)) ∧
    -- (2) Exact nonnegativity & h_L-cancelled χ² bound (∀ v_min, k):
    (∀ (v_min k : ℕ),
      0 ≤ weightedAMGMDefect3 v_min k ∧
      weightedAMGMDefect3 v_min k ≤ chiSqShell3 v_min k) ∧
    -- (3) Exact Harnack-Shannon step bound & entropy monotonicity (∀ v_min, k):
    (∀ (v_min k : ℕ),
      0 ≤ shannonH3 v_min (k + 2) - shannonH3 v_min (k + 1) ∧
      weightedAMGMDefect3 v_min k ≤ (harnackLo0 v_min)⁻¹ * (shannonH3 v_min (k + 2) - shannonH3 v_min (k + 1))) ∧
    -- (4) Exact telescoping Shannon-Entropy Master Sum & Jensen log E[h_N^2] bridge (∀ v_min, N ≥ 1):
    (∀ (v_min N : ℕ), 1 ≤ N →
      ∑ k ∈ Finset.range (N - 1), weightedAMGMDefect3 v_min k ≤
        (harnackLo0 v_min)⁻¹ * (shannonH3 v_min N - (2 / 3 : ℝ) * Real.log 2)) ∧
    (∀ (v_min N : ℕ),
      0 ≤ shannonH3 v_min N ∧
      shannonH3 v_min N ≤ Real.log ((3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 2)) := by
  have hlift_mod : ∀ (k : ℕ) (x : ZMod (3 ^ (k + 1))) (j : ℕ),
      (((x.val + j * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))).val % 3 = x.val % 3 := by
    intro k x j
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)),
      Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))]; omega
  have hpart2 : ∀ (v_min k : ℕ),
      0 ≤ weightedAMGMDefect3 v_min k ∧ weightedAMGMDefect3 v_min k ≤ chiSqShell3 v_min k := by
    intro v_min k
    have hpt_nn : ∀ x ∈ activeUnitSet3 (k + 1),
        0 ≤ syrDensR3 v_min (k + 1) x *
          (Real.log (syrDensR3 v_min (k + 1) x) - fiberAvgR3 (k + 1) (fun v => Real.log (syrDensR3 v_min (k + 2) v)) x) := by
      intro x hx
      have hx_ne : x.val % 3 ≠ 0 := (Finset.mem_filter.mp hx).2
      have hpx_pos : 0 < syrDensR3 v_min (k + 1) x := syrDensR3_pos_on_units v_min (k + 1) x (fun _ => hx_ne)
      have hpos_j : ∀ j : ℕ, 0 < syrDensR3 v_min (k + 2) (((x.val + j * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) :=
        fun j => syrDensR3_pos_on_units v_min (k + 2) _ (fun _ => by rw [hlift_mod]; exact hx_ne)
      set a := syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2)))
      set b := syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))
      set c := syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))
      set m := syrDensR3 v_min (k + 1) x
      have ha : 0 < a := by simpa only [zero_mul, add_zero] using hpos_j 0
      have hb : 0 < b := by simpa only [one_mul] using hpos_j 1
      have hc : 0 < c := hpos_j 2
      have havg : (1 / 3 : ℝ) * (a + b + c) = m := congrFun (fiberAvgR3_syrDensR3 v_min (k + 1)) x
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha hpx_pos)
      have h2 := Real.log_le_sub_one_of_pos (div_pos hb hpx_pos)
      have h3 := Real.log_le_sub_one_of_pos (div_pos hc hpx_pos)
      rw [Real.log_div (ne_of_gt ha) (ne_of_gt hpx_pos)] at h1
      rw [Real.log_div (ne_of_gt hb) (ne_of_gt hpx_pos)] at h2
      rw [Real.log_div (ne_of_gt hc) (ne_of_gt hpx_pos)] at h3
      have hsum_div : a / m + b / m + c / m = 3 := by
        rw [← add_div, ← add_div]; field_simp [ne_of_gt hpx_pos]; linarith
      have hdef_nn : 0 ≤ Real.log m - (1 / 3 : ℝ) * (Real.log a + Real.log b + Real.log c) := by linarith
      unfold fiberAvgR3; exact mul_nonneg (le_of_lt hpx_pos) hdef_nn
    have hchi_rew : chiSqShell3 v_min k =
        (3 ^ (k + 1) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1),
          (1 / 3 : ℝ) *
            ((syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) - syrDensR3 v_min (k + 1) x) ^ 2 /
                syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) +
              (syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) - syrDensR3 v_min (k + 1) x) ^ 2 /
                syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) +
              (syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) - syrDensR3 v_min (k + 1) x) ^ 2 /
                syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))) := by
      unfold chiSqShell3 activeUnitSet3
      rw [Finset.sum_filter, sum_fiber_decomp3 (k + 1) (fun u => if u.val % 3 ≠ 0 then
        (syrDensR3 v_min (k + 2) u - syrDensR3 v_min (k + 1) (projMod3 (k + 1) u)) ^ 2 / syrDensR3 v_min (k + 2) u else 0)]
      have hterm : ∀ x : ZMod (3 ^ (k + 1)),
          (if (((x.val : ℕ) : ZMod (3 ^ (k + 2)))).val % 3 ≠ 0 then
              (syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) -
                syrDensR3 v_min (k + 1) (projMod3 (k + 1) ((x.val : ℕ) : ZMod (3 ^ (k + 2))))) ^ 2 /
                syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) else 0) +
          (if ((((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))).val % 3 ≠ 0 then
              (syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) -
                syrDensR3 v_min (k + 1) (projMod3 (k + 1) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))))) ^ 2 /
                syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) else 0) +
          (if ((((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))).val % 3 ≠ 0 then
              (syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) -
                syrDensR3 v_min (k + 1) (projMod3 (k + 1) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))))) ^ 2 /
                syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) else 0) =
          if x.val % 3 ≠ 0 then
            (syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) - syrDensR3 v_min (k + 1) x) ^ 2 /
              syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) +
            (syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) - syrDensR3 v_min (k + 1) x) ^ 2 /
              syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) +
            (syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) - syrDensR3 v_min (k + 1) x) ^ 2 /
              syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))
          else 0 := by
        intro x
        have hm0 : (((x.val : ℕ) : ZMod (3 ^ (k + 2)))).val % 3 = x.val % 3 := by simpa only [zero_mul, add_zero] using hlift_mod k x 0
        have hm1 : ((((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))).val % 3 = x.val % 3 := by simpa only [one_mul] using hlift_mod k x 1
        have hm2 := hlift_mod k x 2
        have hp0 : projMod3 (k + 1) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) = x := by simpa only [zero_mul, add_zero] using projMod3_lift (k + 1) x 0
        have hp1 : projMod3 (k + 1) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) = x := by simpa only [one_mul] using projMod3_lift (k + 1) x 1
        have hp2 := projMod3_lift (k + 1) x 2
        rw [hm0, hm1, hm2, hp0, hp1, hp2]; split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
      rw [← mul_assoc, pow_succ (3 : ℝ) (k + 1), mul_inv]; ring
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg hpt_nn), ?_⟩
    rw [hchi_rew]; unfold weightedAMGMDefect3
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro x hx
    have hx_ne : x.val % 3 ≠ 0 := (Finset.mem_filter.mp hx).2
    have hpx_pos : 0 < syrDensR3 v_min (k + 1) x := syrDensR3_pos_on_units v_min (k + 1) x (fun _ => hx_ne)
    have hpos_j : ∀ j : ℕ, 0 < syrDensR3 v_min (k + 2) (((x.val + j * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) :=
      fun j => syrDensR3_pos_on_units v_min (k + 2) _ (fun _ => by rw [hlift_mod]; exact hx_ne)
    set a := syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2)))
    set b := syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))
    set c := syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))
    set m := syrDensR3 v_min (k + 1) x
    have ha : 0 < a := by simpa only [zero_mul, add_zero] using hpos_j 0
    have hb : 0 < b := by simpa only [one_mul] using hpos_j 1
    have hc : 0 < c := hpos_j 2
    have havg : (1 / 3 : ℝ) * (a + b + c) = m := congrFun (fiberAvgR3_syrDensR3 v_min (k + 1)) x
    have h1 := neg_log_add_sub_one_le_chiSq (div_pos ha hpx_pos)
    have h2 := neg_log_add_sub_one_le_chiSq (div_pos hb hpx_pos)
    have h3 := neg_log_add_sub_one_le_chiSq (div_pos hc hpx_pos)
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hpx_pos)] at h1
    rw [Real.log_div (ne_of_gt hb) (ne_of_gt hpx_pos)] at h2
    rw [Real.log_div (ne_of_gt hc) (ne_of_gt hpx_pos)] at h3
    have hid_a : m * ((a / m - 1) ^ 2 / (a / m)) = (a - m) ^ 2 / a := by field_simp [ne_of_gt ha, ne_of_gt hpx_pos]
    have hid_b : m * ((b / m - 1) ^ 2 / (b / m)) = (b - m) ^ 2 / b := by field_simp [ne_of_gt hb, ne_of_gt hpx_pos]
    have hid_c : m * ((c / m - 1) ^ 2 / (c / m)) = (c - m) ^ 2 / c := by field_simp [ne_of_gt hc, ne_of_gt hpx_pos]
    have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpx_pos); rw [hid_a] at hm1
    have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hpx_pos); rw [hid_b] at hm2
    have hm3 := mul_le_mul_of_nonneg_left h3 (le_of_lt hpx_pos); rw [hid_c] at hm3
    have hcomb : m * (a / m) + m * (b / m) + m * (c / m) = 3 * m := by
      rw [mul_div_cancel₀ _ (ne_of_gt hpx_pos), mul_div_cancel₀ _ (ne_of_gt hpx_pos), mul_div_cancel₀ _ (ne_of_gt hpx_pos)]; linarith
    unfold fiberAvgR3; linarith
  have hpart3 : ∀ (v_min k : ℕ),
      0 ≤ shannonH3 v_min (k + 2) - shannonH3 v_min (k + 1) ∧
      weightedAMGMDefect3 v_min k ≤ (harnackLo0 v_min)⁻¹ * (shannonH3 v_min (k + 2) - shannonH3 v_min (k + 1)) := by
    intro v_min k
    have hc_pos : 0 < harnackLo0 v_min := by unfold harnackLo0; split_ifs <;> norm_num
    have hc_le1 : harnackLo0 v_min ≤ 1 := by unfold harnackLo0; split_ifs <;> norm_num
    have hsh_diff : shannonH3 v_min (k + 2) - shannonH3 v_min (k + 1) =
        (3 ^ (k + 1) : ℝ)⁻¹ * ∑ x ∈ activeUnitSet3 (k + 1),
          ((1 / 3 : ℝ) *
            (syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) *
                Real.log (syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2)))) +
              syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) *
                Real.log (syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))) +
              syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) *
                Real.log (syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))))) -
            syrDensR3 v_min (k + 1) x * Real.log (syrDensR3 v_min (k + 1) x)) := by
      unfold shannonH3
      rw [sum_fiber_decomp3 (k + 1)]
      have hpow : (3 ^ (k + 2) : ℝ)⁻¹ = (3 ^ (k + 1) : ℝ)⁻¹ * (1 / 3 : ℝ) := by
        rw [pow_succ (3 : ℝ) (k + 1), mul_inv]; ring
      rw [hpow, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod (3 ^ (k + 1)) => x.val % 3 ≠ 0)
        (fun x => (1 / 3 : ℝ) *
          (syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) *
              Real.log (syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2)))) +
            syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) *
              Real.log (syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))) +
            syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) *
              Real.log (syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))))) -
          syrDensR3 v_min (k + 1) x * Real.log (syrDensR3 v_min (k + 1) x))).symm
      have hz : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => ¬ x.val % 3 ≠ 0),
          ((1 / 3 : ℝ) *
            (syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) *
                Real.log (syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2)))) +
              syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) *
                Real.log (syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))) +
              syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) *
                Real.log (syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))))) -
            syrDensR3 v_min (k + 1) x * Real.log (syrDensR3 v_min (k + 1) x)) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx0 : x.val % 3 = 0 := not_not.mp (Finset.mem_filter.mp hx).2
          rw [syrDensR3_zero_on_mul3 v_min (k + 2) (by omega) _ (by simpa [hx0] using hlift_mod k x 0),
            syrDensR3_zero_on_mul3 v_min (k + 2) (by omega) _ (by simpa [hx0] using hlift_mod k x 1),
            syrDensR3_zero_on_mul3 v_min (k + 2) (by omega) _ (by rw [hlift_mod k x 2, hx0]),
            syrDensR3_zero_on_mul3 v_min (k + 1) (by omega) x hx0]; simp
      rw [hsp, hz, add_zero]; rfl
    have hstep_le : weightedAMGMDefect3 v_min k ≤ (harnackLo0 v_min)⁻¹ * (shannonH3 v_min (k + 2) - shannonH3 v_min (k + 1)) := by
      rw [hsh_diff]; unfold weightedAMGMDefect3
      rw [← mul_assoc, mul_comm (harnackLo0 v_min)⁻¹, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ (3 ^ (k + 1) : ℝ)⁻¹)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro x hx
      have hx_ne : x.val % 3 ≠ 0 := (Finset.mem_filter.mp hx).2
      have hpx_pos : 0 < syrDensR3 v_min (k + 1) x := syrDensR3_pos_on_units v_min (k + 1) x (fun _ => hx_ne)
      have hpos_j : ∀ j : ℕ, 0 < syrDensR3 v_min (k + 2) (((x.val + j * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) :=
        fun j => syrDensR3_pos_on_units v_min (k + 2) _ (fun _ => by rw [hlift_mod]; exact hx_ne)
      set a := syrDensR3 v_min (k + 2) ((x.val : ℕ) : ZMod (3 ^ (k + 2)))
      set b := syrDensR3 v_min (k + 2) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))
      set c := syrDensR3 v_min (k + 2) (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))
      set m := syrDensR3 v_min (k + 1) x
      have ha : 0 < a := by simpa only [zero_mul, add_zero] using hpos_j 0
      have hb : 0 < b := by simpa only [one_mul] using hpos_j 1
      have hc : 0 < c := hpos_j 2
      have havg : (1 / 3 : ℝ) * (a + b + c) = m := congrFun (fiberAvgR3_syrDensR3 v_min (k + 1)) x
      have hlo_a : harnackLo0 v_min ≤ a / m := by
        have h := (exact_all_vmin_three_adic_harnack_fiber_monotonicity_and_sharp_bounds.2.2.1 v_min k
          ((x.val : ℕ) : ZMod (3 ^ (k + 2)))).1
        have hp : projMod3 (k + 1) ((x.val : ℕ) : ZMod (3 ^ (k + 2))) = x := by
          simpa only [zero_mul, add_zero] using projMod3_lift (k + 1) x 0
        rw [hp] at h; exact (le_div_iff₀ hpx_pos).mpr h
      have hlo_b : harnackLo0 v_min ≤ b / m := by
        have h := (exact_all_vmin_three_adic_harnack_fiber_monotonicity_and_sharp_bounds.2.2.1 v_min k
          (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))).1
        have hp : projMod3 (k + 1) (((x.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) = x := by
          simpa only [one_mul] using projMod3_lift (k + 1) x 1
        rw [hp] at h; exact (le_div_iff₀ hpx_pos).mpr h
      have hlo_c : harnackLo0 v_min ≤ c / m := by
        have h := (exact_all_vmin_three_adic_harnack_fiber_monotonicity_and_sharp_bounds.2.2.1 v_min k
          (((x.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))).1
        rw [projMod3_lift (k + 1) x 2] at h; exact (le_div_iff₀ hpx_pos).mpr h
      have h1 := neg_log_add_sub_one_le_inv_mul_ent hc_pos hc_le1 hlo_a
      have h2 := neg_log_add_sub_one_le_inv_mul_ent hc_pos hc_le1 hlo_b
      have h3 := neg_log_add_sub_one_le_inv_mul_ent hc_pos hc_le1 hlo_c
      rw [Real.log_div (ne_of_gt ha) (ne_of_gt hpx_pos)] at h1
      rw [Real.log_div (ne_of_gt hb) (ne_of_gt hpx_pos)] at h2
      rw [Real.log_div (ne_of_gt hc) (ne_of_gt hpx_pos)] at h3
      have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpx_pos)
      have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hpx_pos)
      have hm3 := mul_le_mul_of_nonneg_left h3 (le_of_lt hpx_pos)
      have hmul_a : m * (a / m) = a := mul_div_cancel₀ _ (ne_of_gt hpx_pos)
      have hmul_b : m * (b / m) = b := mul_div_cancel₀ _ (ne_of_gt hpx_pos)
      have hmul_c : m * (c / m) = c := mul_div_cancel₀ _ (ne_of_gt hpx_pos)
      have hl_a : m * (-(Real.log a - Real.log m) + a / m - 1) = m * Real.log m - m * Real.log a + a - m := by
        calc _ = m * Real.log m - m * Real.log a + m * (a / m) - m := by ring
          _ = _ := by rw [hmul_a]
      have hl_b : m * (-(Real.log b - Real.log m) + b / m - 1) = m * Real.log m - m * Real.log b + b - m := by
        calc _ = m * Real.log m - m * Real.log b + m * (b / m) - m := by ring
          _ = _ := by rw [hmul_b]
      have hl_c : m * (-(Real.log c - Real.log m) + c / m - 1) = m * Real.log m - m * Real.log c + c - m := by
        calc _ = m * Real.log m - m * Real.log c + m * (c / m) - m := by ring
          _ = _ := by rw [hmul_c]
      have hr_a : m * ((harnackLo0 v_min)⁻¹ * (a / m * (Real.log a - Real.log m) - a / m + 1)) =
          (harnackLo0 v_min)⁻¹ * (a * Real.log a - a * Real.log m - a + m) := by
        calc _ = (harnackLo0 v_min)⁻¹ * ((m * (a / m)) * (Real.log a - Real.log m) - m * (a / m) + m) := by ring
          _ = _ := by rw [hmul_a]; ring
      have hr_b : m * ((harnackLo0 v_min)⁻¹ * (b / m * (Real.log b - Real.log m) - b / m + 1)) =
          (harnackLo0 v_min)⁻¹ * (b * Real.log b - b * Real.log m - b + m) := by
        calc _ = (harnackLo0 v_min)⁻¹ * ((m * (b / m)) * (Real.log b - Real.log m) - m * (b / m) + m) := by ring
          _ = _ := by rw [hmul_b]; ring
      have hr_c : m * ((harnackLo0 v_min)⁻¹ * (c / m * (Real.log c - Real.log m) - c / m + 1)) =
          (harnackLo0 v_min)⁻¹ * (c * Real.log c - c * Real.log m - c + m) := by
        calc _ = (harnackLo0 v_min)⁻¹ * ((m * (c / m)) * (Real.log c - Real.log m) - m * (c / m) + m) := by ring
          _ = _ := by rw [hmul_c]; ring
      rw [hl_a, hr_a] at hm1; rw [hl_b, hr_b] at hm2; rw [hl_c, hr_c] at hm3
      have hsum_rhs : (harnackLo0 v_min)⁻¹ * (a * Real.log a - a * Real.log m - a + m) +
          (harnackLo0 v_min)⁻¹ * (b * Real.log b - b * Real.log m - b + m) +
          (harnackLo0 v_min)⁻¹ * (c * Real.log c - c * Real.log m - c + m) =
          3 * ((harnackLo0 v_min)⁻¹ * ((1 / 3 : ℝ) * (a * Real.log a + b * Real.log b + c * Real.log c) - m * Real.log m)) := by
        have h3m : a + b + c = 3 * m := by linarith
        calc _ = (harnackLo0 v_min)⁻¹ * ((a * Real.log a + b * Real.log b + c * Real.log c) -
            (a + b + c) * Real.log m - (a + b + c) + 3 * m) := by ring
          _ = (harnackLo0 v_min)⁻¹ * ((a * Real.log a + b * Real.log b + c * Real.log c) -
            (3 * m) * Real.log m - (3 * m) + 3 * m) := by rw [h3m]
          _ = _ := by ring
      unfold fiberAvgR3; linarith
    have hdiff_nn : 0 ≤ shannonH3 v_min (k + 2) - shannonH3 v_min (k + 1) := by
      have h0 := (hpart2 v_min k).1
      have hmul := mul_nonneg (le_of_lt hc_pos) (le_trans h0 hstep_le)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul] at hmul; exact hmul
    exact ⟨hdiff_nn, hstep_le⟩
  refine ⟨⟨syrDensR3_mean_one, shannonH3_one_eval⟩, hpart2, hpart3, ?_, ?_⟩
  · -- (4a) Exact telescoping Shannon-Entropy Master Sum!
    intro v_min N hN
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega]
    induction m with
    | zero => simp [shannonH3_one_eval]
    | succ m ihm =>
      rw [Finset.sum_range_succ]
      have hstep := (hpart3 v_min m).2
      have hih := ihm (by omega)
      linarith
  · -- (4b) Exact nonnegativity & Jensen log E[h_N^2] bound (∀ v_min, N)!
    intro v_min N
    have hmean1 := syrDensR3_mean_one v_min N
    have h3Npos : (0 : ℝ) < (3 ^ N : ℝ) := by positivity
    have hsum1 : ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u = (3 ^ N : ℝ) := by
      have := congrArg ((3 ^ N : ℝ) * ·) hmean1
      rwa [mul_inv_cancel_left₀ (ne_of_gt h3Npos), mul_one] at this
    have hnn : 0 ≤ shannonH3 v_min N := by
      have hpt : ∀ u : ZMod (3 ^ N), syrDensR3 v_min N u - 1 ≤ syrDensR3 v_min N u * Real.log (syrDensR3 v_min N u) := by
        intro u
        by_cases h0 : syrDensR3 v_min N u = 0
        · rw [h0]; norm_num
        · have hpos : 0 < syrDensR3 v_min N u := lt_of_le_of_ne (syrDensR3_nonneg v_min N u) (Ne.symm h0)
          have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
          rw [Real.log_inv] at h
          have hm := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
          rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hpos), mul_one] at hm; linarith
      have hsum_le := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpt u
      rw [Finset.sum_sub_distrib, hsum1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat, sub_self] at hsum_le
      unfold shannonH3; exact mul_nonneg (by positivity) hsum_le
    refine ⟨hnn, ?_⟩
    set E2 : ℝ := (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 2
    have hE2_pos : 0 < E2 := by
      have hsum_ge : (3 ^ N : ℝ) ≤ ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 2 := by
        have hsq : ∀ u : ZMod (3 ^ N), 2 * syrDensR3 v_min N u - 1 ≤ syrDensR3 v_min N u ^ 2 :=
          fun u => by nlinarith [sq_nonneg (syrDensR3 v_min N u - 1)]
        have hs := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hsq u
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hs; linarith
      have : 1 ≤ E2 := by
        dsimp only [E2]
        have := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (3 ^ N : ℝ)⁻¹)
        rwa [inv_mul_cancel₀ (ne_of_gt h3Npos)] at this
      linarith
    have hpt_j : ∀ u : ZMod (3 ^ N),
        syrDensR3 v_min N u * Real.log (syrDensR3 v_min N u) - syrDensR3 v_min N u * Real.log E2 ≤
        syrDensR3 v_min N u ^ 2 / E2 - syrDensR3 v_min N u := by
      intro u
      by_cases h0 : syrDensR3 v_min N u = 0
      · rw [h0]; simp
      · have hpos : 0 < syrDensR3 v_min N u := lt_of_le_of_ne (syrDensR3_nonneg v_min N u) (Ne.symm h0)
        have h := Real.log_le_sub_one_of_pos (div_pos hpos hE2_pos)
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hE2_pos)] at h
        have hm := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
        have hrew : syrDensR3 v_min N u * (syrDensR3 v_min N u / E2 - 1) = syrDensR3 v_min N u ^ 2 / E2 - syrDensR3 v_min N u := by
          ring
        linarith
    have hsum_j := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hpt_j u
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum_j
    unfold shannonH3
    have hrew1 : (3 ^ N : ℝ)⁻¹ * (∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 2) / E2 = 1 := by
      dsimp only [E2]; exact div_self (ne_of_gt hE2_pos)
    have hrew2 : (3 ^ N : ℝ)⁻¹ * ((∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 2) / E2 - ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u) =
        (3 ^ N : ℝ)⁻¹ * (∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 2) / E2 - (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u := by
      ring
    have hrew3 : (3 ^ N : ℝ)⁻¹ * (∑ u : ZMod (3 ^ N), syrDensR3 v_min N u * Real.log (syrDensR3 v_min N u) -
        (∑ u : ZMod (3 ^ N), syrDensR3 v_min N u) * Real.log E2) =
        (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u * Real.log (syrDensR3 v_min N u) -
        ((3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u) * Real.log E2 := by
      ring
    have hsum_j2 := mul_le_mul_of_nonneg_left hsum_j (by positivity : (0 : ℝ) ≤ (3 ^ N : ℝ)⁻¹)
    rw [hrew3, hrew2, hrew1, hmean1, one_mul] at hsum_j2
    linarith

/-!
## Section 5: Unified Wave 25 Master Capstone
-/

/-- **Wave 25 Unified Master Capstone**:
Packages all 5 Phase 25 Pillar 1 breakthroughs (`[LS1]` + `[LT1]` + `[LU1]` + `[LT3A]` + `[LT3B]`):
1. Exact all-`v_min` `T_4`-resolvent wavelet unrolling, Stratum-`2` dead-zone lag-`2` cancellation
   (`t4AutoCorrStratum3 v_min k 1 2 = 0`), Stratum-`1` lag-`1` collapse, & exact `T_4`-autocorrelation series;
2. Universal fixed-point spike `uFix3 v_min N = (2^{v_min} - 3)⁻¹`, unconditional exponential `L^3` blowup `(9/8)^N`,
   exact `TRUE` `w_* = -1/2` unification (`Δ_k h(-1/2) = (1/2) Δ_k h(-1)` & `> (1/9)(3/4)^k`),
   strictly increasing `h_N(-1)/(3/2)^N`, `w_*`-fiber vs bulk split, & 3-model separation (`TRUE` vs `SHIFT` vs `V ≥ 2`);
3. Unconditional all-`v_min` `3`-adic Harnack fiber monotonicity (`t_min` non-decreasing from `2/7` [odd] / `3/7` [even];
   `t_max` non-increasing from `11/7` [odd] / `12/7` [even]) & global pointwise exponential envelope;
4. Exact `h_L`-cancelled `χ²` bound, exact telescoping Shannon-Entropy Master Sum, & Jensen `0 ≤ H(h_N) ≤ log E[h_N^2]` bridge! -/
theorem wall_one_t4_unrolling_dead_zone_spike_harnack_and_shannon_entropy_master :
    -- (1) Exact T_4-resolvent unrolling, Stratum-2 dead-zone cancellation, & exact T_4-autocorrelation series:
    ((∀ (v_min k : ℕ), 1 ≤ k →
        t4AutoCorrStratum3 v_min k 1 2 = 0 ∧
        t4AutoCorr3 v_min k 1 = (1 / 2 : ℝ) * t4AutoCorrStratum3 v_min k 1 1 ∧
        waveletCrossCov3 v_min k =
          (3 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ (3 ^ (k + 1)))⁻¹ *
            ∑ j ∈ Finset.range (3 ^ (k + 1)), (1 / 4 : ℝ) ^ j * t4AutoCorr3 v_min k (j + 1)))) ∧
    -- (2) Universal fixed-point spike, unconditional L^3 blowup (9/8)^N, TRUE w_* = -1/2 unification, & 3-model separation:
    ((∀ (v_min N : ℕ),
        (3 / 2 : ℝ) ^ N ≤ syrDensR3 v_min N (uFix3 v_min N) ∧
        (9 / 8 : ℝ) ^ N ≤ (3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 3) ∧
      (∀ k : ℕ, 1 ≤ k →
        deltaY3 1 k (-inv2Three (k + 1)) = (1 / 2 : ℝ) * deltaY3 1 k (-1) ∧
        (1 / 3 : ℝ) * syrDensR3 1 (k + 1) (-1) < deltaY3 1 k (-1) ∧
        t4AutoCorr3 1 k 1 = t4AutoCorrWstarFiber3 1 k + t4AutoCorrBulk3 1 k) ∧
      (∀ N : ℕ, t4Map3 N (inv2Three N * uFix3 1 N) = uFix3 1 N ∧
        t4Map3 N (inv2Three N * uFix3 0 N) = 0 ∧
        (t4Map3 (N + 1) (inv2Three (N + 1) * uFix3 2 (N + 1))).val % 3 = 0)) ∧
    -- (3) Unconditional 3-adic Harnack fiber monotonicity & sharp level-2 anchors:
    ((∀ (v_min k : ℕ), harnackMin3 v_min k ≤ harnackMin3 v_min (k + 1) ∧ harnackMax3 v_min (k + 1) ≤ harnackMax3 v_min k) ∧
      (∀ v_min : ℕ, harnackMin3 v_min 0 = harnackLo0 v_min ∧ harnackMax3 v_min 0 = harnackHi0 v_min)) ∧
    -- (4) Exact χ² bound, telescoping Shannon-Entropy Master Sum, & Jensen log E[h_N^2] bridge:
    ((∀ (v_min k : ℕ), 0 ≤ weightedAMGMDefect3 v_min k ∧ weightedAMGMDefect3 v_min k ≤ chiSqShell3 v_min k) ∧
      (∀ (v_min N : ℕ), 1 ≤ N →
        ∑ k ∈ Finset.range (N - 1), weightedAMGMDefect3 v_min k ≤
          (harnackLo0 v_min)⁻¹ * (shannonH3 v_min N - (2 / 3 : ℝ) * Real.log 2)) ∧
      (∀ (v_min N : ℕ), 0 ≤ shannonH3 v_min N ∧
        shannonH3 v_min N ≤ Real.log ((3 ^ N : ℝ)⁻¹ * ∑ u : ZMod (3 ^ N), syrDensR3 v_min N u ^ 2))) := by
  have h1 := exact_t4_resolvent_wavelet_unrolling_dead_zone_and_autocorrelation_series
  have h2 := exact_all_vmin_fixed_point_spike_l3_blowup_and_true_wstar_unification
  have h2b := exact_true_spike_monotonicity_delta_one_third_and_wstar_fiber_bulk_split
  have h3 := exact_all_vmin_three_adic_harnack_fiber_monotonicity_and_sharp_bounds
  have h4 := exact_all_vmin_chi_sq_telescoping_shannon_entropy_and_jensen_l2_bridge
  exact ⟨fun v_min k hk => ⟨(h1.2.1 v_min k hk).2.2, (h1.2.2 v_min k hk).1, (h1.2.2 v_min k hk).2.1⟩,
    ⟨fun v_min N => ⟨(h2.1 v_min N).2.2.1, (h2.1 v_min N).2.2.2.2⟩,
      fun k hk => ⟨(h2.2.1.2.2 k hk).1, (h2b.2.1 k hk).2.1, (h2b.2.2 1 k hk).2⟩,
      fun N => ⟨h2.2.2.1 N, (h2.2.2.2.1 N).2.1, (h2.2.2.2.2 N).2⟩⟩,
    ⟨h3.1, h3.2.1⟩,
    ⟨h4.2.1, h4.2.2.2.1, h4.2.2.2.2⟩⟩

end WallOneT4ResolventUnrollingDeadZoneSpikeAndHarnackEntropy

end
