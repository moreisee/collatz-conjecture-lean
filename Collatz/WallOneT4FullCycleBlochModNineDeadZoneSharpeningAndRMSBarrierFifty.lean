module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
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
# Phase 25 Pillar 1 Milestone Wave 30: Exact `T_4` Full-Cycle LTE Fiber-Shift Theorem,
# `3`-Step Bloch Signed-Cancellation Contraction Criterion, Unconditional `mod 9` Dead-Zone
# Sharpening of `(7/9, 9/7)` (`9/7 → 609/500`, `|waveletCrossCov3| ≤ 1/2`), Exact All-`k ≥ 2`
# `mod 3^k` RMS Tower `Φ_k`, & Formal Barrier `#50` (`RMS > AM` Positivity Obstruction!)

100% pure deep Wall-1 spectral & `3`-adic operator theory (ZERO `ℂ`, ZERO measure-theoretic
imports, ZERO `Collatz/` deps, ZERO finite tables, targeted non-deprecated pure Mathlib):

1. **Section 1 (Exact `T_4` Hull–Dobell / LTE Full-Cycle Theorem & Primitive-Root `2` Transitivity)**:
   - Exact pure-`ℕ` LTE expansion `4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) + 3 ^ (k + 2) * m` (`∀ k : ℕ`),
     exact closed-form iterate `t4Iter3 N n x = 4 ^ n * x + (4 ^ n - 1) / 3`,
     exact fiber-shift law **`t4Iter3 (k + 1) (3 ^ k) x = x + 3 ^ k`**,
     exact period `t4Iter3 N (3 ^ N) x = x`, and **full-cycle bijection** `n ↦ t4Iter3 N n 0` on
     `Fin (3 ^ N) → ZMod (3 ^ N)`;
   - Exact **primitive-root `2` transitivity** on `U_3(k)` (`∀ k ≥ 1`): `t ↦ 2 ^ t` is a bijection
     `Fin (2 * 3 ^ (k - 1)) → unitSet3 k`, yielding the exact **strictly positive unit-doubling
     resolvent kernel** `unitDblRes k q` (`0 ≤ g` everywhere + `∃ v ∈ U_3(k), 0 < g v` ⇒
     `∀ u ∈ U_3(k), 0 < unitDblRes k q g u`);
   - Exact **`3`-step Bloch compression** of the `T_4`-resolvent on `(S_0, S_1, S_2)` for ANY
     `f` vanishing on `S_0`: `U_0 = q^2 T_4 U_1`, `(I - q^6 T_4^3) U_1 = f_1 + q^2 T_4 f_2`,
     and `(I - q^6 T_4^3) U_2 = f_2 + q^4 T_4^2 f_1`!

2. **Section 2 (Correlation-Parameterized `3`-Step Bloch Contraction Criterion & Unconditional
   `mod 9` Dead-Zone `9`-Cycle Sharpening of Wave 27 / Wave 29)**:
   - Exact correlation-parameterized `3`-step Bloch bound (`∀ v_min` odd, `p ∈ (0, 1)`, `k ≥ 1`):
     if `⟨f_1, T_4 f_2⟩ ≤ c ‖f_1‖ ‖f_2‖` and `⟨f_2, T_4^2 f_1⟩ ≤ c ‖f_1‖ ‖f_2‖`, then
     `shellL2P3 v_min p (k + 1) ≤ (3(1-q)^2/(1-q^6)^2) ((1+q^4)(q^2 + 2 c q^3 + q^4) + (1 + 2 c q^5 + q^10)) shellL2P3 v_min p k`;
     - At `c = 1`: recovers Wave 29's `3(1 - q + q^2)/(1 + q + q^2)` identically;
     - At `c ≤ 0` (nonpositive `1`-step correlation): collapses to
       **`shellL2P3 v_min p (k + 1) ≤ (3(1 - q)/(1 + q)) * ((1 + q^6)/(1 - q^6)) * shellL2P3 v_min p k`**,
       proving **strict geometric contraction `< 1`** and `sup_N E[hP3 N^2] < ∞` for ALL `p ∈ (0, 48/100]`!
   - **UNCONDITIONAL `mod 9` Dead-Zone `9`-Cycle Sharpening (`∀ v_min, ∀ p ∈ (0, 1), ∀ k ≥ 2`)**:
     Using ONLY the exact `9`-step unrolling `(I - q^{18} T_4^9) U = ∑_{j<9} q^{2j} f ∘ T_4^j` and
     the `S_0` `q^4` dead zone (`k ≥ 2`), proves the universal all-`v_min`, all-`p` `9 × 9` Gram bound
     and **STRICTLY BEATS Wave 27's `9/7 = 1.28571` AT `γ = 1` (`p = q = 1/2`) FOR EVERY `v_min` AND `k ≥ 2`**:
     - **TRUE Collatz (`v_min % 3 = 1`, `∀ k ≥ 2`)**:
       `shellL2P3 v_min (1/2) (k + 1) ≤ (609 / 500) * shellL2P3 v_min (1/2) k` (`1.218`, slashing `23.7%`
       of the excess above `1`!), `waveletCrossCovP3 v_min (1/2) k ≤ (981 / 2000) * shellL2P3 v_min (1/2) k`,
       **`|waveletCrossCovP3 v_min (1/2) k| ≤ (1 / 2) * shellL2P3 v_min (1/2) k`**, and
       **`|unitActCrossCovP3 (1/2) k| ≤ (1 / 3) * unitShellL2P3 (1/2) k`** (`327 / 1000 < 1/3`)!
     - **SHIFT (`v_min % 3 = 2`, `∀ k ≥ 2`)**: `≤ (251 / 200) * shellL2P3 v_min (1/2) k` (`1.255 < 9/7`);
     - **UNIVERSAL ALL `v_min : ℕ` (`∀ k ≥ 2`)**: `≤ (158 / 125) * shellL2P3 v_min (1/2) k` (`1.264 < 9/7`)!

3. **Section 3 (`[MC1]` Exact Unconditional All-`k ≥ 2` `mod 3^k` RMS Coarse-Profile Tower `Φ_k`)**:
   - Exact order-monotone `1`-homogeneous operator `phiRMS k p` on `U_3(k)` (`∀ k ≥ 2, p ∈ (0, 1)`);
   - Exact unconditional fiber-RMS dominance (`∀ k ≥ 2, L ≥ k, p ∈ (0, 1)`):
     `rmsProfile k (L + 1) p u ≤ phiRMS k p (rmsProfile k L p) u` and exact `L^2` conservation
     `((2 * 3^(k-1))⁻¹) ∑_{U_3(k)} rmsProfile^2 = (3/2) shellL2P3 1 p (L - 1)`;
   - Exact closed-form `k = 2` (`mod 9`) Perron eigenvector `Y_2(q)` satisfying
     `phiRMS 2 p Y_2 = √(3(1 - q + q^2)/(1 + q + q^2)) • Y_2` identically for ALL `p ∈ (0, 1)`!

4. **Section 4 (FORMAL BARRIER `#50` — Unconditional All-`k ≥ 2`, All-`p ∈ (0, 1)` `RMS > AM` Obstruction)**:
   - Unconditional strict positivity `0 < perronZP3 p k u` (`∀ k ≥ 1, p ∈ (0, 1), u ∈ U_3(k)`) and
     unconditional non-vanishing `0 < shellL2P3 1 p (k - 1)` (`∀ k ≥ 2, p ∈ (0, 1)`);
   - Exact `AM`-vs-`RMS` strict pointwise expansion `∀ u ∈ U_3(k), perronZP3 p k u < phiRMS k p (perronZP3 p k) u`
     and uniform margin `∃ ε > 0, (1 + ε) * perronZP3 p k u ≤ phiRMS k p (perronZP3 p k) u`;
   - **Universal Collatz–Wielandt No-Go**: For EVERY `k ≥ 2` and EVERY `p ∈ (0, 1)` (EVERY `γ : ℝ`!),
     ANY positive sub-eigenpair `(v > 0, phiRMS k p v ≤ λ v)` MUST satisfy **`1 + ε ≤ λ` (`1 < λ` strictly)**,
     `‖(phiRMS k p)^[n] (perronZP3 p k)‖_2` grows exponentially as `(1 + ε)^n`, and NO `L^2`-norm bound
     `‖phiRMS k p‖_2 ≤ 1` can hold — proving ANY `< 1` contraction bound MUST exploit genuine signed cancellation!

5. **Section 5 (Unified Milestone Wave 30 Master Capstone)**.
-/

@[expose] public section

namespace WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty

open scoped BigOperators

/-!
## Section 0: Self-Contained `3`-Adic `T_4`-Resolvent, `hP3`, `deltaYP3`, & `perronZP3` Core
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

/-- Exact `3`-adic unit set `U_3(L) = {u ∈ ZMod (3 ^ L) | u.val % 3 ≠ 0}`. -/
def unitSet3 (L : ℕ) : Finset (ZMod (3 ^ L)) :=
  Finset.univ.filter (fun u : ZMod (3 ^ L) => u.val % 3 ≠ 0)

/-- Exact `mod 3` stratum `{x ∈ ZMod (3 ^ N) | x.val % 3 = r}`. -/
def stratumSet3 (N r : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 = r)

/-- Exact `mod 9` stratum `{x ∈ ZMod (3 ^ N) | x.val % 9 = r}`. -/
def mod9Set3 (N r : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 9 = r)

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

/-- Exact `p`-deformed `3`-adic Syracuse density tower `hP3 v_min p N` on `ZMod (3 ^ N)`. -/
noncomputable def hP3 (v_min : ℕ) (p : ℝ) : (N : ℕ) → ZMod (3 ^ N) → ℝ
  | 0, _ => 1
  | N + 1, y => liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N)) y

/-- Exact `[MA1]` Pillar-3 Perron eigenvector `perronZP3 p L u = (2/3) hP3 1 p L u` on `ZMod (3 ^ L)`. -/
noncomputable def perronZP3 (p : ℝ) (L : ℕ) (u : ZMod (3 ^ L)) : ℝ :=
  (2 / 3 : ℝ) * hP3 1 p L u

/-- Exact `3`-fiber arithmetic average `avgFiber3 N f x`. -/
noncomputable def avgFiber3 (N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3, f (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))

/-- Exact level-`k` wavelet increment `deltaYP3 v_min p k = hP3 (k + 1) - hP3 k ∘ projMod3 k`. -/
noncomputable def deltaYP3 (v_min : ℕ) (p : ℝ) (k : ℕ) (y : ZMod (3 ^ (k + 1))) : ℝ :=
  hP3 v_min p (k + 1) y - hP3 v_min p k (projMod3 k y)

/-- Exact level-`k` wavelet `T_4`-resolvent `deltaUP3 v_min p k = (I - (1 - p)^2 T_4)^{-1} (deltaYP3 k)`. -/
noncomputable def deltaUP3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ZMod (3 ^ (k + 1)) → ℝ :=
  resolventP3 (1 - p) (k + 1) (deltaYP3 v_min p k)

/-- Exact level-`k` `p`-deformed shell `L^2` energy `shellL2P3 v_min p k`. -/
noncomputable def shellL2P3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k x ^ 2

/-- Exact level-`k` resolvent `L^2` energy `resolventEnergyP3 v_min p k`. -/
noncomputable def resolventEnergyP3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), deltaUP3 v_min p k x ^ 2

/-- Exact level-`k` wavelet doubling shift `deltaXP3 v_min p k x = deltaYP3 (k + 1) (2 e_0(x))`. -/
noncomputable def deltaXP3 (v_min : ℕ) (p : ℝ) (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  deltaYP3 v_min p (k + 1) (2 * branchEmbThree v_min (k + 1) x)

/-- Exact level-`k` wavelet cross-covariance `waveletCrossCovP3 v_min p k` normalized over `U_3(k + 1)`. -/
noncomputable def waveletCrossCovP3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ unitSet3 (k + 1), deltaXP3 v_min p k x * deltaYP3 v_min p k x

/-- Exact Pillar-3 `U_3`-normalized shell `L^2` energy `unitShellL2P3 p k`. -/
noncomputable def unitShellL2P3 (p : ℝ) (k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ u ∈ unitSet3 (k + 1), (perronZP3 p (k + 1) u - perronZP3 p k (projMod3 k u)) ^ 2

/-- Exact Pillar-3 `U_3`-normalized active cross-covariance `unitActCrossCovP3 p k`. -/
noncomputable def unitActCrossCovP3 (p : ℝ) (k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ unitSet3 (k + 1),
      (perronZP3 p (k + 2) (2 * branchEmbThree 1 (k + 1) x) -
        perronZP3 p (k + 1) (projMod3 (k + 1) (2 * branchEmbThree 1 (k + 1) x))) *
      (perronZP3 p (k + 1) x - perronZP3 p k (projMod3 k x))

/-- Exact unit-doubling resolvent `(I - q S_2)^{-1} g` on `U_3(k)` (`k ≥ 1`). -/
noncomputable def unitDblRes (k : ℕ) (q : ℝ) (g : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) : ℝ :=
  (1 - q ^ (2 * 3 ^ (k - 1)))⁻¹ *
    ∑ t ∈ Finset.range (2 * 3 ^ (k - 1)), q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u)

/-! ### Core Arithmetic, LTE, & Full-Cycle Lemmas -/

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

/-- **Exact Pure-`ℕ` LTE Identity**: `4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) + 3 ^ (k + 2) * m` (`∀ k : ℕ`). -/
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
    dsimp only [d]
    rw [pow_succ 3 k, pow_mul, ha]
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
    rw [Function.iterate_succ_apply', ih]
    unfold t4Map3
    have h4mod := four_pow_mod3 n
    have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    have hdiv : 4 * ((4 ^ n - 1) / 3) + 1 = (4 ^ (n + 1) - 1) / 3 := by
      have h3 : 3 * ((4 ^ n - 1) / 3) = 4 ^ n - 1 := by omega
      have h3' : 3 * (4 * ((4 ^ n - 1) / 3) + 1) = 4 ^ (n + 1) - 1 := by
        rw [pow_succ' 4 n]; omega
      omega
    calc 4 * ((4 : ZMod (3 ^ N)) ^ n * x + (((4 ^ n - 1) / 3 : ℕ) : ZMod (3 ^ N))) + 1
        = (4 : ZMod (3 ^ N)) ^ (n + 1) * x + ((4 * ((4 ^ n - 1) / 3) + 1 : ℕ) : ZMod (3 ^ N)) := by
            rw [pow_succ' (4 : ZMod (3 ^ N)) n]; push_cast; ring
      _ = (4 : ZMod (3 ^ N)) ^ (n + 1) * x + (((4 ^ (n + 1) - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
            rw [hdiv]

private lemma t4Iter3_three_pow_eq_fiber_shift (k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    t4Iter3 (k + 1) (3 ^ k) x = x + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
  rw [t4Iter3_closed_form]
  rcases four_pow_three_pow_lte k with ⟨m, hm⟩
  have h4z : (4 : ZMod (3 ^ (k + 1))) ^ (3 ^ k) = 1 := by
    have hz : ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) = 0 := ZMod.natCast_self (3 ^ (k + 1))
    have hnat : ((4 ^ (3 ^ k) : ℕ) : ZMod (3 ^ (k + 1))) = 1 := by
      rw [hm, pow_succ 3 (k + 1), Nat.cast_add, Nat.cast_add, Nat.cast_one,
        Nat.cast_mul, Nat.cast_mul, hz]
      ring
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat
  have hdiv : (4 ^ (3 ^ k) - 1) / 3 = 3 ^ k + 3 ^ (k + 1) * m := by
    have h3mul : 3 * (3 ^ k + 3 ^ (k + 1) * m) = 4 ^ (3 ^ k) - 1 := by
      rw [hm, pow_succ' 3 k, pow_succ' 3 (k + 1)]; ring_nf; omega
    exact Nat.div_eq_of_eq_mul_right (by decide) h3mul.symm
  rw [h4z, one_mul, hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
  ring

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

private lemma t4Iter3_period (N : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N (3 ^ N) x = x := by
  cases N with
  | zero =>
    exact ZMod.val_injective 1 (by have h1 := (t4Iter3 0 (3 ^ 0) x).val_lt; have h2 := x.val_lt; omega)
  | succ k =>
    have h := t4Iter3_mul_three_pow k 3 x
    rw [← pow_succ' 3 k, ZMod.natCast_self, add_zero] at h
    exact h

private lemma t4Iter3_mod_period (N n : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N n x = t4Iter3 N (n % 3 ^ N) x := by
  have hdm : n = (n / 3 ^ N) * 3 ^ N + n % 3 ^ N := by
    have := Nat.div_add_mod n (3 ^ N); linarith
  conv_lhs => rw [hdm]
  rw [t4Iter3_add]
  have hmul : ∀ q : ℕ, ∀ y : ZMod (3 ^ N), t4Iter3 N (q * 3 ^ N) y = y := by
    intro q; induction q with
    | zero => intro y; simp [t4Iter3]
    | succ q ih =>
      intro y; rw [Nat.succ_mul, add_comm, t4Iter3_add, ih, t4Iter3_period]
  exact hmul (n / 3 ^ N) _

private lemma projMod3_t4Map3 (N : ℕ) (x : ZMod (3 ^ (N + 1))) :
    projMod3 N (t4Map3 (N + 1) x) = t4Map3 N (projMod3 N x) := by
  unfold t4Map3; rw [map_add, map_mul, map_ofNat, map_one]

private lemma projMod3_t4Iter3 (N n : ℕ) (x : ZMod (3 ^ (N + 1))) :
    projMod3 N (t4Iter3 (N + 1) n x) = t4Iter3 N n (projMod3 N x) := by
  induction n with
  | zero => simp [t4Iter3]
  | succ n ih =>
    unfold t4Iter3 at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', projMod3_t4Map3, ih]

private lemma t4Iter3_zero_bijective (N : ℕ) :
    Function.Bijective (fun n : Fin (3 ^ N) => t4Iter3 N n.val 0) := by
  have hinj : Function.Injective (fun n : Fin (3 ^ N) => t4Iter3 N n.val 0) := by
    induction N with
    | zero => intro a b _; exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    | succ k ih =>
      intro a b hab
      dsimp only at hab
      have hproj := congrArg (projMod3 k) hab
      rw [projMod3_t4Iter3, projMod3_t4Iter3, map_zero,
        t4Iter3_mod_period k a.val 0, t4Iter3_mod_period k b.val 0] at hproj
      have hmod : a.val % 3 ^ k = b.val % 3 ^ k := by
        have hpos : 0 < 3 ^ k := pow_pos (by decide) k
        have hfin : (⟨a.val % 3 ^ k, Nat.mod_lt _ hpos⟩ : Fin (3 ^ k)) =
            ⟨b.val % 3 ^ k, Nat.mod_lt _ hpos⟩ := ih hproj
        exact congrArg Fin.val hfin
      have ha_eq : a.val = (a.val / 3 ^ k) * 3 ^ k + a.val % 3 ^ k := by
        have := Nat.div_add_mod a.val (3 ^ k); linarith
      have hb_eq : b.val = (b.val / 3 ^ k) * 3 ^ k + b.val % 3 ^ k := by
        have := Nat.div_add_mod b.val (3 ^ k); linarith
      rw [ha_eq, hb_eq, hmod, t4Iter3_add, t4Iter3_add,
        t4Iter3_mul_three_pow, t4Iter3_mul_three_pow] at hab
      have hcancel : ((a.val / 3 ^ k * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
          ((b.val / 3 ^ k * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := add_left_cancel hab
      have ha_lt : a.val / 3 ^ k * 3 ^ k < 3 ^ (k + 1) := by
        have := a.isLt; have := Nat.div_mul_le_self a.val (3 ^ k); omega
      have hb_lt : b.val / 3 ^ k * 3 ^ k < 3 ^ (k + 1) := by
        have := b.isLt; have := Nat.div_mul_le_self b.val (3 ^ k); omega
      have hv := congrArg ZMod.val hcancel
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hv
      apply Fin.ext; omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩

private lemma t4Map3_bijective (N : ℕ) : Function.Bijective (t4Map3 N) := by
  have hu4 : IsUnit (4 : ZMod (3 ^ N)) := by
    have h2 := isUnit_two_zmod3 N
    simpa only [show (2 : ZMod (3 ^ N)) * 2 = 4 by norm_num] using h2.mul h2
  have hinj : Function.Injective (t4Map3 N) := by
    intro a b hab
    unfold t4Map3 at hab
    exact hu4.mul_left_cancel (add_right_cancel hab)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩

private lemma t4Iter3_bijective (N n : ℕ) : Function.Bijective (t4Iter3 N n) := by
  induction n with
  | zero => exact Function.bijective_id
  | succ n ih =>
    unfold t4Iter3 at ih ⊢
    rw [Function.iterate_succ']
    exact (t4Map3_bijective N).comp ih

/-! ### Primitive-Root `2` Transitivity on `U_3(k)` & Unit-Doubling Resolvent -/

private lemma val_mod3_mul_two (N : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ N)) :
    ((2 : ZMod (3 ^ N)) * u).val % 3 = (2 * u.val) % 3 := by
  have heq : (2 : ZMod (3 ^ N)) * u = ((2 * u.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma val_mod3_two_pow_mul (N e : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ N)) :
    ((2 : ZMod (3 ^ N)) ^ e * u).val % 3 = (2 ^ e * u.val) % 3 := by
  have heq : (2 : ZMod (3 ^ N)) ^ e * u = ((2 ^ e * u.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma mem_unitSet3_iff (L : ℕ) (u : ZMod (3 ^ L)) :
    u ∈ unitSet3 L ↔ u.val % 3 ≠ 0 := by
  unfold unitSet3; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma two_pow_mem_unitSet3 (k t : ℕ) (hk : 1 ≤ k) :
    ((2 : ZMod (3 ^ k)) ^ t) ∈ unitSet3 k := by
  rw [mem_unitSet3_iff]
  have h := val_mod3_two_pow_mul k t hk 1
  rw [mul_one] at h
  have h1 : (1 : ZMod (3 ^ k)).val = 1 := by
    have hgt : 1 < 3 ^ k := by
      calc 1 < 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hgt]
  rw [h, h1, mul_one]
  exact two_pow_mod3_ne_zero t

private lemma projMod3_mod3_eq (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ (N + 1))) :
    (projMod3 N x).val % 3 = x.val % 3 := by
  have heq : projMod3 N x = (x.val : ZMod (3 ^ N)) := by
    unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma two_pow_two_mul_three_pow_lte (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℕ, 2 ^ (2 * 3 ^ (k - 1)) = 1 + 3 ^ k + 3 ^ (k + 1) * m := by
  have hpow : 2 ^ (2 * 3 ^ (k - 1)) = 4 ^ (3 ^ (k - 1)) := by
    rw [pow_mul]; norm_num
  rw [hpow]
  rcases four_pow_three_pow_lte (k - 1) with ⟨m, hm⟩
  have hk1 : k - 1 + 1 = k := by omega
  have hk2 : k - 1 + 2 = k + 1 := by omega
  rw [hk1, hk2] at hm
  exact ⟨m, hm⟩

private lemma two_pow_period_zmod3 (k : ℕ) (hk : 1 ≤ k) :
    (2 : ZMod (3 ^ k)) ^ (2 * 3 ^ (k - 1)) = 1 := by
  rcases two_pow_two_mul_three_pow_lte k hk with ⟨m, hm⟩
  have hz : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self (3 ^ k)
  have hnat : ((2 ^ (2 * 3 ^ (k - 1)) : ℕ) : ZMod (3 ^ k)) = 1 := by
    rw [hm, pow_succ 3 k, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, hz]
    ring
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat

private lemma two_pow_unit_injective (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (fun t : Fin (2 * 3 ^ (k - 1)) => (2 : ZMod (3 ^ k)) ^ t.val) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)
    | succ m' =>
      set k := m' + 1
      have hk1 : 1 ≤ k := by omega
      intro a b hab
      dsimp only at hab
      have hproj := congrArg (projMod3 k) hab
      rw [map_pow, map_pow, map_ofNat] at hproj
      have hmod_pow : ∀ n : ℕ, (2 : ZMod (3 ^ k)) ^ n =
          (2 : ZMod (3 ^ k)) ^ (n % (2 * 3 ^ (k - 1))) := by
        intro n
        have hdm : n = (2 * 3 ^ (k - 1)) * (n / (2 * 3 ^ (k - 1))) + n % (2 * 3 ^ (k - 1)) :=
          (Nat.div_add_mod n (2 * 3 ^ (k - 1))).symm
        calc (2 : ZMod (3 ^ k)) ^ n
            = (2 : ZMod (3 ^ k)) ^ ((2 * 3 ^ (k - 1)) * (n / (2 * 3 ^ (k - 1))) + n % (2 * 3 ^ (k - 1))) := by
                rw [← hdm]
          _ = ((2 : ZMod (3 ^ k)) ^ (2 * 3 ^ (k - 1))) ^ (n / (2 * 3 ^ (k - 1))) *
                (2 : ZMod (3 ^ k)) ^ (n % (2 * 3 ^ (k - 1))) := by
                rw [pow_add (2 : ZMod (3 ^ k)), pow_mul (2 : ZMod (3 ^ k)) (2 * 3 ^ (k - 1))]
          _ = (2 : ZMod (3 ^ k)) ^ (n % (2 * 3 ^ (k - 1))) := by
                rw [two_pow_period_zmod3 k hk1, one_pow, one_mul]
      rw [hmod_pow a.val, hmod_pow b.val] at hproj
      have hpos : 0 < 2 * 3 ^ (k - 1) := by positivity
      have hfin : (⟨a.val % (2 * 3 ^ (k - 1)), Nat.mod_lt _ hpos⟩ : Fin (2 * 3 ^ (k - 1))) =
          ⟨b.val % (2 * 3 ^ (k - 1)), Nat.mod_lt _ hpos⟩ := ih hk1 hproj
      have hrem : a.val % (2 * 3 ^ (k - 1)) = b.val % (2 * 3 ^ (k - 1)) := congrArg Fin.val hfin
      set P := 2 * 3 ^ (k - 1)
      have hP3 : 3 * P = 2 * 3 ^ k := by
        dsimp only [P]
        have hk3 : 3 ^ k = 3 * 3 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ' 3 (k - 1)]
        rw [hk3]; ring
      have ha_eq : a.val = a.val % P + P * (a.val / P) := by
        have := Nat.div_add_mod a.val P; linarith
      have hb_eq : b.val = b.val % P + P * (b.val / P) := by
        have := Nat.div_add_mod b.val P; linarith
      rw [ha_eq, hb_eq, hrem] at hab
      rw [pow_add (2 : ZMod (3 ^ (k + 1))), pow_add (2 : ZMod (3 ^ (k + 1)))] at hab
      have hcancel : (2 : ZMod (3 ^ (k + 1))) ^ (P * (a.val / P)) =
          (2 : ZMod (3 ^ (k + 1))) ^ (P * (b.val / P)) :=
        ((isUnit_two_zmod3 (k + 1)).pow _).mul_left_cancel hab
      rw [pow_mul (2 : ZMod (3 ^ (k + 1))) P (a.val / P),
        pow_mul (2 : ZMod (3 ^ (k + 1))) P (b.val / P)] at hcancel
      rcases two_pow_two_mul_three_pow_lte k hk1 with ⟨t, ht⟩
      have hbase : (2 : ZMod (3 ^ (k + 1))) ^ P = 1 + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
        have hnat : ((2 ^ P : ℕ) : ZMod (3 ^ (k + 1))) = 1 + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
          rw [ht, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self]; ring
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat
      have hsq0 : ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) ^ 2 = 0 := by
        have hdiv : 3 ^ (k + 1) ∣ (3 ^ k) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_dvd_pow 3 (by omega)
        rcases hdiv with ⟨c, hc⟩
        have hnat : (((3 ^ k) ^ 2 : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
          rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        simpa only [Nat.cast_pow] using hnat
      have hpow_lin : ∀ q : ℕ, (1 + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ^ q =
          1 + ((q * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
        intro q; induction q with
        | zero => simp
        | succ q ihq =>
          rw [pow_succ (1 + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) q, ihq]
          have hzero : ((q * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) * ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
            push_cast
            calc (q : ZMod (3 ^ (k + 1))) * (3 : ZMod (3 ^ (k + 1))) ^ k * (3 : ZMod (3 ^ (k + 1))) ^ k
                = (q : ZMod (3 ^ (k + 1))) * (((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) ^ 2) := by
                    push_cast; ring
              _ = 0 := by rw [hsq0, mul_zero]
          calc (1 + ((q * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) * (1 + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))
              = 1 + ((q * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) +
                  ((q * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) * ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by ring
            _ = 1 + (((q + 1) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by rw [hzero, add_zero]; push_cast; ring
      rw [hbase, hpow_lin, hpow_lin] at hcancel
      have hmul_eq : ((a.val / P * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
          ((b.val / P * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := add_left_cancel hcancel
      have ha_qlt : a.val / P < 3 := by
        have h1 : a.val < 3 * P := by rw [hP3]; exact a.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hb_qlt : b.val / P < 3 := by
        have h1 : b.val < 3 * P := by rw [hP3]; exact b.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)
      have ha_lt : a.val / P * 3 ^ k < 3 ^ (k + 1) := by
        rw [pow_succ' 3 k]; exact Nat.mul_lt_mul_of_pos_right ha_qlt (pow_pos (by decide) k)
      have hb_lt : b.val / P * 3 ^ k < 3 ^ (k + 1) := by
        rw [pow_succ' 3 k]; exact Nat.mul_lt_mul_of_pos_right hb_qlt (pow_pos (by decide) k)
      have hv := congrArg ZMod.val hmul_eq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hv
      have hq_eq : a.val / P = b.val / P := Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) k) hv
      apply Fin.ext; rw [ha_eq, hb_eq, hrem, hq_eq]

private lemma card_unitSet3 (k : ℕ) (hk : 1 ≤ k) :
    (unitSet3 k).card = 2 * 3 ^ (k - 1) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ' 3 (k - 1)]
  have hmul3 : (Finset.univ.filter (fun u : ZMod (3 ^ k) => u.val % 3 = 0)).card = 3 ^ (k - 1) := by
    have him : Finset.univ.image (fun x : ZMod (3 ^ (k - 1)) => ((3 * x.val : ℕ) : ZMod (3 ^ k))) =
        Finset.univ.filter (fun u : ZMod (3 ^ k) => u.val % 3 = 0) := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        have hlt : 3 * x.val < 3 ^ k := by have := x.val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
      · intro hu0
        have hq : u.val / 3 < 3 ^ (k - 1) := by have := u.val_lt; omega
        refine ⟨((u.val / 3 : ℕ) : ZMod (3 ^ (k - 1))), ?_⟩
        apply ZMod.val_injective (3 ^ k)
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hq,
          Nat.mod_eq_of_lt (by have := u.val_lt; omega)]
        omega
    rw [← him, Finset.card_image_of_injective]
    · rw [Finset.card_univ, ZMod.card]
    · intro a b hab
      have ha : 3 * a.val < 3 ^ k := by have := a.val_lt; omega
      have hb : 3 * b.val < 3 ^ k := by have := b.val_lt; omega
      have hv := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
      exact ZMod.val_injective (3 ^ (k - 1)) (by omega)
  have hpart : (Finset.univ : Finset (ZMod (3 ^ k))) =
      Finset.univ.filter (fun u : ZMod (3 ^ k) => u.val % 3 = 0) ∪ unitSet3 k := by
    ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, unitSet3, true_and]
    constructor
    · intro _; by_cases h : u.val % 3 = 0 <;> [exact Or.inl h; exact Or.inr h]
    · intro _; trivial
  have hdisj : Disjoint (Finset.univ.filter (fun u : ZMod (3 ^ k) => u.val % 3 = 0)) (unitSet3 k) := by
    rw [Finset.disjoint_left]; intro u h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, unitSet3, true_and] at h0 h1; exact h1 h0
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_univ, ZMod.card, Finset.card_union_of_disjoint hdisj, hmul3] at hcard
  omega

private lemma two_pow_image_eq_unitSet3 (k : ℕ) (hk : 1 ≤ k) :
    Finset.univ.image (fun t : Fin (2 * 3 ^ (k - 1)) => (2 : ZMod (3 ^ k)) ^ t.val) = unitSet3 k := by
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
    exact two_pow_mem_unitSet3 k t.val hk
  · rw [Finset.card_image_of_injective _ (two_pow_unit_injective k hk), Finset.card_univ,
      Fintype.card_fin, card_unitSet3 k hk]

private lemma exists_two_pow_mul_eq (k : ℕ) (hk : 1 ≤ k)
    (u v : ZMod (3 ^ k)) (hu : u ∈ unitSet3 k) (hv : v ∈ unitSet3 k) :
    ∃ t : ℕ, t < 2 * 3 ^ (k - 1) ∧ (2 : ZMod (3 ^ k)) ^ t * u = v := by
  rw [← two_pow_image_eq_unitSet3 k hk] at hu hv
  set P := 2 * 3 ^ (k - 1)
  rcases Finset.mem_image.mp hu with ⟨tu, _, htu⟩
  rcases Finset.mem_image.mp hv with ⟨tv, _, htv⟩
  set t := (tv.val + P - tu.val) % P
  refine ⟨t, Nat.mod_lt _ (by positivity), ?_⟩
  rw [← htu, ← htv, ← pow_add]
  have hmod : (t + tu.val) % P = tv.val % P := by
    have h1 : t + tu.val ≡ (tv.val + P - tu.val) + tu.val [MOD P] :=
      Nat.ModEq.add_right tu.val (Nat.mod_modEq _ P)
    have h2 : (tv.val + P - tu.val) + tu.val = tv.val + P := by
      have := tu.isLt; omega
    rw [h2] at h1
    change (t + tu.val) % P = (tv.val + P) % P at h1
    rw [h1, Nat.add_mod_right]
  have hpow_mod : ∀ n : ℕ, (2 : ZMod (3 ^ k)) ^ n = (2 : ZMod (3 ^ k)) ^ (n % P) := by
    intro n
    have hdm : n = P * (n / P) + n % P := (Nat.div_add_mod n P).symm
    calc (2 : ZMod (3 ^ k)) ^ n
        = (2 : ZMod (3 ^ k)) ^ (P * (n / P) + n % P) := by rw [← hdm]
      _ = ((2 : ZMod (3 ^ k)) ^ P) ^ (n / P) * (2 : ZMod (3 ^ k)) ^ (n % P) := by rw [pow_add, pow_mul]
      _ = (2 : ZMod (3 ^ k)) ^ (n % P) := by rw [two_pow_period_zmod3 k hk, one_pow, one_mul]
  rw [hpow_mod (t + tu.val), hmod, ← hpow_mod tv.val]

private lemma unitDblRes_eq (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (g : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) :
    unitDblRes k q g u - q * unitDblRes k q g (2 * u) = g u := by
  set P := 2 * 3 ^ (k - 1)
  have hP_pos : 0 < P := by positivity
  have hqP_lt : q ^ P < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hden_ne : 1 - q ^ P ≠ 0 := by linarith
  unfold unitDblRes
  have hshift : q * ∑ t ∈ Finset.range P, q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * (2 * u)) =
      ∑ t ∈ Finset.range P, q ^ (t + 1) * g ((2 : ZMod (3 ^ k)) ^ (t + 1) * u) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => ?_)
    have hpow2 : (2 : ZMod (3 ^ k)) ^ t * (2 * u) = (2 : ZMod (3 ^ k)) ^ (t + 1) * u := by
      rw [pow_succ (2 : ZMod (3 ^ k)) t]; ring
    rw [hpow2, pow_succ' q t]; ring
  have htele : ∑ t ∈ Finset.range P, q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u) -
      ∑ t ∈ Finset.range P, q ^ (t + 1) * g ((2 : ZMod (3 ^ k)) ^ (t + 1) * u) =
      (1 - q ^ P) * g u := by
    have h1 := Finset.sum_range_succ' (fun t => q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u)) P
    have h2 := Finset.sum_range_succ (fun t => q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u)) P
    rw [pow_zero, pow_zero, one_mul, one_mul] at h1
    rw [two_pow_period_zmod3 k hk, one_mul] at h2
    linarith
  have hcalc : (1 - q ^ P)⁻¹ * ∑ t ∈ Finset.range P, q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u) -
      q * ((1 - q ^ P)⁻¹ * ∑ t ∈ Finset.range P, q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * (2 * u))) =
      (1 - q ^ P)⁻¹ * ((1 - q ^ P) * g u) := by
    rw [← htele, ← hshift]; ring
  rw [hcalc, inv_mul_cancel_left₀ hden_ne]

private lemma unitDblRes_unique (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (g Y : ZMod (3 ^ k) → ℝ)
    (hY : ∀ u ∈ unitSet3 k, Y u - q * Y (2 * u) = g u) :
    ∀ u ∈ unitSet3 k, Y u = unitDblRes k q g u := by
  set P := 2 * 3 ^ (k - 1)
  have hP_pos : 0 < P := by positivity
  have hqP_lt : q ^ P < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hden_ne : 1 - q ^ P ≠ 0 := by linarith
  have hmem_mul2 : ∀ u ∈ unitSet3 k, (2 : ZMod (3 ^ k)) * u ∈ unitSet3 k := by
    intro u hu
    rw [mem_unitSet3_iff] at hu ⊢
    rw [val_mod3_mul_two k hk u]; omega
  have hmem_pow : ∀ (t : ℕ) (u : ZMod (3 ^ k)), u ∈ unitSet3 k →
      (2 : ZMod (3 ^ k)) ^ t * u ∈ unitSet3 k := by
    intro t; induction t with
    | zero => intro u hu; simpa only [pow_zero, one_mul] using hu
    | succ t ih =>
      intro u hu; rw [pow_succ', mul_assoc]; exact hmem_mul2 _ (ih u hu)
  intro u hu
  have htele : ∀ n : ℕ, Y u - q ^ n * Y ((2 : ZMod (3 ^ k)) ^ n * u) =
      ∑ t ∈ Finset.range n, q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hstep := hY ((2 : ZMod (3 ^ k)) ^ n * u) (hmem_pow n u hu)
      have h2n : (2 : ZMod (3 ^ k)) * ((2 : ZMod (3 ^ k)) ^ n * u) =
          (2 : ZMod (3 ^ k)) ^ (n + 1) * u := by rw [pow_succ', mul_assoc]
      rw [h2n] at hstep
      rw [pow_succ q n]
      linear_combination q ^ n * hstep
  have hP := htele P
  rw [two_pow_period_zmod3 k hk, one_mul] at hP
  unfold unitDblRes
  have h1 : (1 - q ^ P) * Y u = ∑ t ∈ Finset.range P, q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u) := by
    linarith
  rw [← h1, inv_mul_cancel_left₀ hden_ne]

private lemma unitDblRes_mono (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (g₁ g₂ : ZMod (3 ^ k) → ℝ) (hle : ∀ u ∈ unitSet3 k, g₁ u ≤ g₂ u) :
    ∀ u ∈ unitSet3 k, unitDblRes k q g₁ u ≤ unitDblRes k q g₂ u := by
  set P := 2 * 3 ^ (k - 1)
  have hqP_lt : q ^ P < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by positivity)
  have hinv_nn : 0 ≤ (1 - q ^ P)⁻¹ := le_of_lt (inv_pos.mpr (by linarith))
  have hmem_pow : ∀ (t : ℕ) (u : ZMod (3 ^ k)), u ∈ unitSet3 k →
      (2 : ZMod (3 ^ k)) ^ t * u ∈ unitSet3 k := by
    intro t u hu; rw [mem_unitSet3_iff] at hu ⊢
    rw [val_mod3_two_pow_mul k t hk u]
    have h2 := two_pow_mod3_ne_zero t
    intro h0
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h0) with hd | hd
    · exact h2 (Nat.mod_eq_zero_of_dvd hd)
    · exact hu (Nat.mod_eq_zero_of_dvd hd)
  intro u hu
  unfold unitDblRes
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => ?_)) hinv_nn
  exact mul_le_mul_of_nonneg_left (hle _ (hmem_pow t u hu)) (pow_nonneg (le_of_lt hq0) t)

private lemma unitDblRes_strict_pos (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (g : ZMod (3 ^ k) → ℝ)
    (hnn : ∀ u ∈ unitSet3 k, 0 ≤ g u)
    (hpos : ∃ v ∈ unitSet3 k, 0 < g v) :
    ∀ u ∈ unitSet3 k, 0 < unitDblRes k q g u := by
  set P := 2 * 3 ^ (k - 1)
  have hqP_lt : q ^ P < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by positivity)
  have hinv_pos : 0 < (1 - q ^ P)⁻¹ := inv_pos.mpr (by linarith)
  have hmem_pow : ∀ (t : ℕ) (u : ZMod (3 ^ k)), u ∈ unitSet3 k →
      (2 : ZMod (3 ^ k)) ^ t * u ∈ unitSet3 k := by
    intro t u hu; rw [mem_unitSet3_iff] at hu ⊢
    rw [val_mod3_two_pow_mul k t hk u]
    have h2 := two_pow_mod3_ne_zero t
    intro h0
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h0) with hd | hd
    · exact h2 (Nat.mod_eq_zero_of_dvd hd)
    · exact hu (Nat.mod_eq_zero_of_dvd hd)
  rcases hpos with ⟨v, hv_mem, hv_pos⟩
  intro u hu
  rcases exists_two_pow_mul_eq k hk u v hu hv_mem with ⟨t0, ht0_lt, ht0_eq⟩
  unfold unitDblRes
  refine mul_pos hinv_pos ?_
  have hterm_pos : 0 < q ^ t0 * g ((2 : ZMod (3 ^ k)) ^ t0 * u) := by
    rw [ht0_eq]; exact mul_pos (pow_pos hq0 t0) hv_pos
  have hle : q ^ t0 * g ((2 : ZMod (3 ^ k)) ^ t0 * u) ≤
      ∑ t ∈ Finset.range P, q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u) :=
    Finset.single_le_sum (fun t _ => mul_nonneg (pow_nonneg (le_of_lt hq0) t) (hnn _ (hmem_pow t u hu)))
      (Finset.mem_range.mpr ht0_lt)
  linarith

private lemma unitDblRes_sub (k : ℕ) (q : ℝ) (g₁ g₂ : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) :
    unitDblRes k q (fun v => g₁ v - g₂ v) u = unitDblRes k q g₁ u - unitDblRes k q g₂ u := by
  unfold unitDblRes
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl (fun t _ => by ring)

private lemma unitDblRes_smul (k : ℕ) (q c : ℝ) (g : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) :
    unitDblRes k q (fun v => c * g v) u = c * unitDblRes k q g u := by
  unfold unitDblRes
  have h : ∑ t ∈ Finset.range (2 * 3 ^ (k - 1)), q ^ t * (c * g ((2 : ZMod (3 ^ k)) ^ t * u)) =
      c * ∑ t ∈ Finset.range (2 * 3 ^ (k - 1)), q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
  rw [h]; ring

/-! ### `T_4`-Resolvent Core Equations & `3`-Step Bloch Compression -/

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

private lemma resolventP3_unroll (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (m : ℕ) (x : ZMod (3 ^ N)) :
    resolventP3 q N f x - (q ^ 2) ^ m * resolventP3 q N f (t4Iter3 N m x) =
      ∑ j ∈ Finset.range m, (q ^ 2) ^ j * f (t4Iter3 N j x) := by
  induction m with
  | zero => simp [t4Iter3]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep := resolventP3_eq q hq0 hq1 N f (t4Iter3 N m x)
    have hnext : t4Map3 N (t4Iter3 N m x) = t4Iter3 N (m + 1) x := by
      unfold t4Iter3; rw [Function.iterate_succ_apply']
    rw [hnext] at hstep
    rw [pow_succ (q ^ 2) m]
    linear_combination (q ^ 2) ^ m * hstep

private lemma t4Map3_mod3 (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    (t4Map3 N x).val % 3 = (x.val + 1) % 3 := by
  have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
  omega

private lemma resolventP3_sub (q : ℝ) (N : ℕ) (f g : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventP3 q N (fun z => f z - g z) x = resolventP3 q N f x - resolventP3 q N g x := by
  unfold resolventP3
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl (fun r _ => by ring)

private lemma projMod3_resolventP3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ (N + 1))) :
    resolventP3 q (N + 1) (fun y => f (projMod3 N y)) x = resolventP3 q N f (projMod3 N x) := by
  have h1 := resolventP3_unroll q hq0 hq1 (N + 1) (fun y => f (projMod3 N y)) (3 ^ N) x
  have h2 := resolventP3_unroll q hq0 hq1 (N + 1) (fun y => f (projMod3 N y)) (3 ^ (N + 1)) x
  have hsum_eq : ∀ b : ℕ,
      ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (projMod3 N (t4Iter3 (N + 1) (j + b * 3 ^ N) x)) =
      ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (t4Iter3 N j (projMod3 N x)) := by
    intro b; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [projMod3_t4Iter3, t4Iter3_mod_period N (j + b * 3 ^ N), Nat.add_mul_mod_self_right,
      ← t4Iter3_mod_period N j]
  have hsplit : ∑ r ∈ Finset.range (3 ^ (N + 1)), (q ^ 2) ^ r * f (projMod3 N (t4Iter3 (N + 1) r x)) =
      (1 + (q ^ 2) ^ (3 ^ N) + ((q ^ 2) ^ (3 ^ N)) ^ 2) *
        ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (t4Iter3 N j (projMod3 N x)) := by
    have h3 : 3 ^ (N + 1) = 3 ^ N + 3 ^ N + 3 ^ N := by rw [pow_succ' 3 N]; ring
    have hrange : Finset.range (3 ^ (N + 1)) = Finset.range (3 ^ N + 3 ^ N + 3 ^ N) :=
      congrArg Finset.range h3
    rw [hrange, Finset.sum_range_add, Finset.sum_range_add]
    have hA : ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (projMod3 N (t4Iter3 (N + 1) j x)) =
        ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (t4Iter3 N j (projMod3 N x)) := by
      simpa only [zero_mul, add_zero] using hsum_eq 0
    have hB : ∑ j ∈ Finset.range (3 ^ N),
          (q ^ 2) ^ (3 ^ N + j) * f (projMod3 N (t4Iter3 (N + 1) (3 ^ N + j) x)) =
        (q ^ 2) ^ (3 ^ N) * ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (t4Iter3 N j (projMod3 N x)) := by
      rw [← hsum_eq 1, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_add, one_mul, add_comm (3 ^ N) j]; ring
    have hC : ∑ j ∈ Finset.range (3 ^ N),
          (q ^ 2) ^ (3 ^ N + 3 ^ N + j) * f (projMod3 N (t4Iter3 (N + 1) (3 ^ N + 3 ^ N + j) x)) =
        ((q ^ 2) ^ (3 ^ N)) ^ 2 *
          ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (t4Iter3 N j (projMod3 N x)) := by
      rw [← hsum_eq 2, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show 3 ^ N + 3 ^ N + j = j + 2 * 3 ^ N by omega, pow_add, pow_mul]; ring
    rw [hA, hB, hC]; ring
  unfold resolventP3
  rw [hsplit]
  set r := (q ^ 2) ^ (3 ^ N)
  have hr_lt : r < 1 := pow_lt_one₀ (sq_nonneg q) (by nlinarith) (by positivity)
  have h1r_ne : 1 - r ≠ 0 := by linarith
  have hpow3 : (q ^ 2) ^ (3 ^ (N + 1)) = r ^ 3 := by
    dsimp only [r]; rw [pow_succ 3 N, pow_mul]
  have h1r3_ne : 1 - r ^ 3 ≠ 0 := by
    have : r ^ 3 < 1 := pow_lt_one₀ (pow_nonneg (sq_nonneg q) _) hr_lt (by decide)
    linarith
  rw [hpow3]
  have hfac : (1 - r ^ 3)⁻¹ * (1 + r + r ^ 2) = (1 - r)⁻¹ := by
    have h3 : 1 - r ^ 3 = (1 - r) * (1 + r + r ^ 2) := by ring
    field_simp [h1r_ne, h1r3_ne]; linarith
  calc (1 - r ^ 3)⁻¹ * ((1 + r + r ^ 2) *
          ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (t4Iter3 N j (projMod3 N x)))
      = ((1 - r ^ 3)⁻¹ * (1 + r + r ^ 2)) *
          ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (t4Iter3 N j (projMod3 N x)) := by ring
    _ = (1 - r)⁻¹ *
          ∑ j ∈ Finset.range (3 ^ N), (q ^ 2) ^ j * f (t4Iter3 N j (projMod3 N x)) := by rw [hfac]

/-- **Theorem 1.1 (`T_4` Full-Cycle Hull–Dobell / LTE Theorem, `3`-Step Bloch Compression,
& Primitive-Root `2` Transitivity on `U_3(k)`)**:
1. **Exact LTE & `T_4` Full-Cycle Theorem (`∀ N, k, n, x`)**:
   - `t4Iter3 N n x = 4 ^ n * x + (4 ^ n - 1) / 3`,
   - `t4Iter3 (k + 1) (3 ^ k) x = x + 3 ^ k` (the `3`-fiber shift IS `T_4^[3^k]`!),
   - `t4Iter3 N (3 ^ N) x = x` and `n ↦ t4Iter3 N n 0` is a bijection `Fin (3 ^ N) → ZMod (3 ^ N)`;
2. **Exact Wavelet `3`-Fold Fiber-Shift Zero-Sum & `3`-Step Bloch Compression**:
   - For ANY `f : ZMod (3 ^ (k + 1)) → ℝ` vanishing on `S_0` (`x.val % 3 = 0`) and `q ∈ (0, 1)`:
     * `∀ x ∈ S_0, U x = q ^ 2 * U (t4Map3 (k + 1) x)`,
     * `∀ x ∈ S_1, U x - q ^ 6 * U (t4Iter3 (k + 1) 3 x) = f x + q ^ 2 * f (t4Map3 (k + 1) x)`,
     * `∀ x ∈ S_2, U x - q ^ 6 * U (t4Iter3 (k + 1) 3 x) = f x + q ^ 4 * f (t4Iter3 (k + 1) 2 x)`;
   - And if `∀ x, f x + f (t4Iter3 (k + 1) (3 ^ k) x) + f (t4Iter3 (k + 1) (2 * 3 ^ k) x) = 0`,
     then `∀ x, U x + U (t4Iter3 (k + 1) (3 ^ k) x) + U (t4Iter3 (k + 1) (2 * 3 ^ k) x) = 0`;
3. **Exact Primitive-Root `2` Transitivity & Strictly Positive Unit-Doubling Resolvent Kernel (`∀ k ≥ 1`)**:
   - `t ↦ (2 : ZMod (3 ^ k)) ^ t` is injective on `Fin (2 * 3 ^ (k - 1))` with image `unitSet3 k`
     (`(unitSet3 k).card = 2 * 3 ^ (k - 1)`), and `∀ u, v ∈ unitSet3 k, ∃ t < 2 * 3 ^ (k - 1), 2^t * u = v`;
   - For ANY `q ∈ (0, 1)` and `g : ZMod (3 ^ k) → ℝ` with `∀ u ∈ U_3(k), 0 ≤ g u` and `∃ v ∈ U_3(k), 0 < g v`,
     the unique solution `unitDblRes k q g` to `Y u - q Y (2 u) = g u` is **STRICTLY POSITIVE EVERYWHERE**
     (`∀ u ∈ U_3(k), 0 < unitDblRes k q g u`)! -/
theorem exact_t4_full_cycle_lte_fiber_shift_and_unit_doubling_transitivity :
    (∀ (N n : ℕ) (x : ZMod (3 ^ N)),
      t4Iter3 N n x = (4 : ZMod (3 ^ N)) ^ n * x + (((4 ^ n - 1) / 3 : ℕ) : ZMod (3 ^ N))) ∧
    (∀ (k : ℕ) (x : ZMod (3 ^ (k + 1))),
      t4Iter3 (k + 1) (3 ^ k) x = x + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ∧
    (∀ N : ℕ, (∀ x : ZMod (3 ^ N), t4Iter3 N (3 ^ N) x = x) ∧
      Function.Bijective (fun n : Fin (3 ^ N) => t4Iter3 N n.val 0)) ∧
    (∀ (q : ℝ), 0 < q → q < 1 → ∀ (k : ℕ) (f : ZMod (3 ^ (k + 1)) → ℝ),
      let U := resolventP3 q (k + 1) f
      ((∀ x : ZMod (3 ^ (k + 1)), x.val % 3 = 0 → f x = 0) →
        (∀ x ∈ stratumSet3 (k + 1) 0, U x = q ^ 2 * U (t4Map3 (k + 1) x)) ∧
        (∀ x ∈ stratumSet3 (k + 1) 1,
          U x - q ^ 6 * U (t4Iter3 (k + 1) 3 x) = f x + q ^ 2 * f (t4Map3 (k + 1) x)) ∧
        (∀ x ∈ stratumSet3 (k + 1) 2,
          U x - q ^ 6 * U (t4Iter3 (k + 1) 3 x) = f x + q ^ 4 * f (t4Iter3 (k + 1) 2 x))) ∧
      ((∀ x : ZMod (3 ^ (k + 1)),
          f x + f (t4Iter3 (k + 1) (3 ^ k) x) + f (t4Iter3 (k + 1) (2 * 3 ^ k) x) = 0) →
        ∀ x : ZMod (3 ^ (k + 1)),
          U x + U (t4Iter3 (k + 1) (3 ^ k) x) + U (t4Iter3 (k + 1) (2 * 3 ^ k) x) = 0)) ∧
    (∀ (k : ℕ), 1 ≤ k →
      Function.Injective (fun t : Fin (2 * 3 ^ (k - 1)) => (2 : ZMod (3 ^ k)) ^ t.val) ∧
      Finset.univ.image (fun t : Fin (2 * 3 ^ (k - 1)) => (2 : ZMod (3 ^ k)) ^ t.val) = unitSet3 k ∧
      (∀ u ∈ unitSet3 k, ∀ v ∈ unitSet3 k, ∃ t : ℕ, t < 2 * 3 ^ (k - 1) ∧ (2 : ZMod (3 ^ k)) ^ t * u = v) ∧
      (∀ (q : ℝ), 0 < q → q < 1 → ∀ (g : ZMod (3 ^ k) → ℝ),
        (∀ u ∈ unitSet3 k, 0 ≤ g u) → (∃ v ∈ unitSet3 k, 0 < g v) →
        ∀ u ∈ unitSet3 k, 0 < unitDblRes k q g u)) := by
  refine ⟨t4Iter3_closed_form, t4Iter3_three_pow_eq_fiber_shift,
    fun N => ⟨t4Iter3_period N, t4Iter3_zero_bijective N⟩, ?_, ?_⟩
  · intro q hq0 hq1 k f
    dsimp only
    constructor
    · intro hf0
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hx0 : x.val % 3 = 0 := (Finset.mem_filter.mp hx).2
        have hr := resolventP3_eq q hq0 hq1 (k + 1) f x
        rw [hf0 x hx0] at hr; linarith
      · intro x hx
        have hx1 : x.val % 3 = 1 := (Finset.mem_filter.mp hx).2
        have h3 := resolventP3_unroll q hq0 hq1 (k + 1) f 3 x
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add] at h3
        have ht2_mod : (t4Iter3 (k + 1) 2 x).val % 3 = 0 := by
          change (t4Map3 (k + 1) (t4Map3 (k + 1) x)).val % 3 = 0
          rw [t4Map3_mod3 (k + 1) (by omega), Nat.add_mod, t4Map3_mod3 (k + 1) (by omega),
            Nat.add_mod x.val 1 3, hx1]
        rw [hf0 _ ht2_mod, mul_zero, add_zero] at h3
        have ht0 : t4Iter3 (k + 1) 0 x = x := rfl
        have ht1 : t4Iter3 (k + 1) 1 x = t4Map3 (k + 1) x := rfl
        rw [ht0, ht1] at h3
        linear_combination h3
      · intro x hx
        have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
        have h3 := resolventP3_unroll q hq0 hq1 (k + 1) f 3 x
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add] at h3
        have ht1_mod : (t4Iter3 (k + 1) 1 x).val % 3 = 0 := by
          change (t4Map3 (k + 1) x).val % 3 = 0
          rw [t4Map3_mod3 (k + 1) (by omega), Nat.add_mod, hx2]
        rw [hf0 _ ht1_mod, mul_zero, add_zero] at h3
        have ht0 : t4Iter3 (k + 1) 0 x = x := rfl
        rw [ht0] at h3
        linear_combination h3
    · intro hzero x
      unfold resolventP3
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hsum0 : ∑ r ∈ Finset.range (3 ^ (k + 1)),
          ((q ^ 2) ^ r * f (t4Iter3 (k + 1) r x) +
            (q ^ 2) ^ r * f (t4Iter3 (k + 1) r (t4Iter3 (k + 1) (3 ^ k) x)) +
            (q ^ 2) ^ r * f (t4Iter3 (k + 1) r (t4Iter3 (k + 1) (2 * 3 ^ k) x))) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        have hc1 : t4Iter3 (k + 1) r (t4Iter3 (k + 1) (3 ^ k) x) =
            t4Iter3 (k + 1) (3 ^ k) (t4Iter3 (k + 1) r x) := by
          rw [← t4Iter3_add, add_comm r (3 ^ k), t4Iter3_add]
        have hc2 : t4Iter3 (k + 1) r (t4Iter3 (k + 1) (2 * 3 ^ k) x) =
            t4Iter3 (k + 1) (2 * 3 ^ k) (t4Iter3 (k + 1) r x) := by
          rw [← t4Iter3_add, add_comm r (2 * 3 ^ k), t4Iter3_add]
        rw [hc1, hc2]
        have hz := hzero (t4Iter3 (k + 1) r x)
        linear_combination (q ^ 2) ^ r * hz
      rw [hsum0, mul_zero]
  · intro k hk
    exact ⟨two_pow_unit_injective k hk, two_pow_image_eq_unitSet3 k hk,
      fun u hu v hv => exists_two_pow_mul_eq k hk u v hu hv,
      fun q hq0 hq1 g hnn hpos => unitDblRes_strict_pos k hk q hq0 hq1 g hnn hpos⟩

/-!
## Section 2: `3`-Step Bloch Correlation-Parameterized Contraction Criterion & Unconditional
## `mod 9` Dead-Zone `9`-Cycle Sharpening (`9/7 → 609/500`, `|waveletCrossCov3| ≤ 1/2`)
-/

/-! ### Self-Contained `liftEP3`, `hP3`, `deltaYP3`, & Stratum-Energy Helpers -/

private lemma branchEmbThree_inj (v_min N : ℕ) :
    Function.Injective (branchEmbThree v_min N) := by
  intro a b hab
  unfold branchEmbThree at hab
  have hu1 : IsUnit (inv2Three (N + 1)) :=
    ⟨⟨inv2Three (N + 1), 2, by rw [mul_comm]; exact two_mul_inv2Three (N + 1),
      two_mul_inv2Three (N + 1)⟩, rfl⟩
  have hu : IsUnit ((inv2Three (N + 1)) ^ v_min) := hu1.pow v_min
  have h1 := hu.mul_left_cancel hab
  have ha : 3 * a.val + 1 < 3 ^ (N + 1) := by have := a.val_lt; rw [pow_succ']; omega
  have hb : 3 * b.val + 1 < 3 ^ (N + 1) := by have := b.val_lt; rw [pow_succ']; omega
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact ZMod.val_injective (3 ^ N) (by omega)

private lemma branchEmbThree_image_eq_act (v_min N : ℕ) :
    Finset.univ.image (branchEmbThree v_min N) =
      Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => (2 ^ v_min * y.val) % 3 = 1) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    unfold branchEmbThree
    have hpow : (2 : ZMod (3 ^ (N + 1))) ^ v_min *
        ((inv2Three (N + 1)) ^ v_min * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
        ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
    have hlt : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
    rw [← val_mod3_two_pow_mul (N + 1) v_min (by omega), hpow, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt]
    omega
  · intro hy
    have hpos : 0 < ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val := by
      have hm := val_mod3_two_pow_mul (N + 1) v_min (by omega) y
      rw [hy] at hm; omega
    have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val =
        ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val - 1 := by
      set z := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
      have heq : z - 1 = ((z.val - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [Nat.cast_sub (by omega : 1 ≤ z.val), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := z.val_lt; omega)]
    have hdiv3 : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val % 3 = 0 := by
      rw [hsub]; have hm := val_mod3_two_pow_mul (N + 1) v_min (by omega) y; omega
    have hq : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 < 3 ^ N := by
      have hlt := ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val_lt
      have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
      omega
    refine ⟨((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩
    unfold branchEmbThree
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    have h3q : 3 * (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3) + 1 =
        ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val := by omega
    rw [h3q, ZMod.natCast_zmod_val, ← mul_assoc, ← mul_pow,
      mul_comm (inv2Three (N + 1)) 2, two_mul_inv2Three, one_pow, one_mul]

private lemma liftEP3_branchEmbThree_a0 (v_min N : ℕ) (p : ℝ) (U : ZMod (3 ^ N) → ℝ)
    (x : ZMod (3 ^ N)) :
    liftEP3 v_min p N U (branchEmbThree v_min N x) = (3 * p) * U x := by
  set y := branchEmbThree v_min N x
  have hpow : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    dsimp only [y]; unfold branchEmbThree
    rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
  have hlt : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
  have hact : (2 ^ v_min * y.val) % 3 = 1 := by
    rw [← val_mod3_two_pow_mul (N + 1) v_min (by omega) y, hpow, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt]; omega
  have hyne0 : y.val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0] at hact; omega
  have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
    have heq : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [hpow, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide),
      ZMod.natCast_zmod_val]
  unfold liftEP3; simp only [hyne0, hact, ↓reduceIte, hpre]

private lemma liftEP3_branchEmbThree_a1 (v_min N : ℕ) (p : ℝ) (U : ZMod (3 ^ N) → ℝ)
    (x : ZMod (3 ^ N)) :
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
  have hyne0 : y.val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0] at hact1; omega
  have hnot0 : (2 ^ v_min * y.val) % 3 ≠ 1 := by
    intro h1
    rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
      Nat.mul_mod, h1] at hact1
    omega
  have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
    have heq : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1 =
        ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [hpow, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide),
      ZMod.natCast_zmod_val]
  unfold liftEP3; simp only [hyne0, hnot0, ↓reduceIte, hpre]

private lemma liftEP3_sub (v_min : ℕ) (p : ℝ) (N : ℕ) (U V : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) :
    liftEP3 v_min p N (fun x => U x - V x) y = liftEP3 v_min p N U y - liftEP3 v_min p N V y := by
  unfold liftEP3; split_ifs <;> ring

private lemma hP3_zero_on_mul3 (v_min : ℕ) (p : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (y : ZMod (3 ^ N)) (hy : y.val % 3 = 0) : hP3 v_min p N y = 0 := by
  cases N with
  | zero => omega
  | succ m =>
    change liftEP3 v_min p m (resolventP3 (1 - p) m (hP3 v_min p m)) y = 0
    unfold liftEP3; simp only [hy, ↓reduceIte]

private lemma deltaYP3_zero_on_mul3 (v_min : ℕ) (p : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (y : ZMod (3 ^ (k + 1))) (hy : y.val % 3 = 0) : deltaYP3 v_min p k y = 0 := by
  unfold deltaYP3
  have hpy : (projMod3 k y).val % 3 = 0 := by rw [projMod3_mod3_eq k hk y, hy]
  rw [hP3_zero_on_mul3 v_min p (k + 1) (by omega) y hy,
    hP3_zero_on_mul3 v_min p k hk (projMod3 k y) hpy, sub_zero]

private lemma projMod3_liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (U : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 2))) :
    liftEP3 v_min p (N + 1) (fun z => U (projMod3 N z)) y =
      liftEP3 v_min p N U (projMod3 (N + 1) y) := by
  have hpy_mod : (projMod3 (N + 1) y).val % 3 = y.val % 3 := projMod3_mod3_eq (N + 1) (by omega) y
  have hpre : ∀ e : ℕ, (2 ^ e * y.val) % 3 = 1 →
      projMod3 N ((((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
        ((((2 : ZMod (3 ^ (N + 1))) ^ e * projMod3 (N + 1) y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
    intro e hact
    have hpy_eq : projMod3 (N + 1) y = (y.val : ZMod (3 ^ (N + 1))) := by
      unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [map_natCast]
    have h1 : (2 : ZMod (3 ^ (N + 2))) ^ e * y - 1 =
        ((2 ^ e * y.val - 1 : ℕ) : ZMod (3 ^ (N + 2))) := by
      have hpos : 1 ≤ 2 ^ e * y.val := by omega
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [Nat.cast_sub hpos]; push_cast; rfl
    have h2 : (2 : ZMod (3 ^ (N + 1))) ^ e * projMod3 (N + 1) y - 1 =
        ((2 ^ e * y.val - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
      have hpos : 1 ≤ 2 ^ e * y.val := by omega
      rw [hpy_eq, Nat.cast_sub hpos]; push_cast; rfl
    rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
    unfold projMod3; rw [map_natCast]
    apply ZMod.val_injective (3 ^ N)
    rw [ZMod.val_natCast, ZMod.val_natCast]
    set m := 2 ^ e * y.val - 1
    have h3m : m % 3 = 0 := by dsimp only [m]; omega
    have hdiv_mod : ∀ K : ℕ, (m % 3 ^ (K + 1)) / 3 = (m / 3) % 3 ^ K := by
      intro K
      have hdvd : 3 ∣ 3 ^ (K + 1) := dvd_pow_self 3 (by omega)
      have h1' : m = 3 * (m / 3) := by omega
      have h2' : m % (3 * 3 ^ K) = 3 * ((m / 3) % 3 ^ K) := by
        conv_lhs => rw [h1']
        exact Nat.mul_mod_mul_left 3 (m / 3) (3 ^ K)
      rw [pow_succ' 3 K, h2', Nat.mul_div_right _ (by decide)]
    rw [hdiv_mod (N + 1), hdiv_mod N, Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ N)),
      Nat.mod_mod]
  unfold liftEP3
  by_cases hy0 : y.val % 3 = 0
  · have hp0 : (projMod3 (N + 1) y).val % 3 = 0 := by rw [hpy_mod, hy0]
    simp only [hy0, hp0, ↓reduceIte]
  · have hpne0 : (projMod3 (N + 1) y).val % 3 ≠ 0 := by rw [hpy_mod]; exact hy0
    by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · have hpact : (2 ^ v_min * (projMod3 (N + 1) y).val) % 3 = 1 := by
        rw [Nat.mul_mod, hpy_mod, ← Nat.mul_mod, hact]
      simp only [hy0, hpne0, hact, hpact, ↓reduceIte]
      rw [hpre v_min hact]
    · have hpnot : (2 ^ v_min * (projMod3 (N + 1) y).val) % 3 ≠ 1 := by
        rw [Nat.mul_mod, hpy_mod, ← Nat.mul_mod]; exact hact
      have hact2 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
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
      simp only [hy0, hpne0, hact, hpnot, ↓reduceIte]
      rw [hpre (v_min + 1) hact2]

private lemma deltaYP3_eq_liftEP3_deltaUP3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ (k + 2))) :
    deltaYP3 v_min p (k + 1) y = liftEP3 v_min p (k + 1) (deltaUP3 v_min p k) y := by
  unfold deltaYP3 deltaUP3
  have h1 : hP3 v_min p (k + 2) y =
      liftEP3 v_min p (k + 1) (resolventP3 (1 - p) (k + 1) (hP3 v_min p (k + 1))) y := rfl
  have h2 : hP3 v_min p (k + 1) (projMod3 (k + 1) y) =
      liftEP3 v_min p (k + 1) (resolventP3 (1 - p) (k + 1) (fun z => hP3 v_min p k (projMod3 k z))) y := by
    change liftEP3 v_min p k (resolventP3 (1 - p) k (hP3 v_min p k)) (projMod3 (k + 1) y) = _
    rw [← projMod3_liftEP3 v_min p k hk _ y]
    congr 1; funext z
    exact (projMod3_resolventP3 (1 - p) (by linarith) (by linarith) k (hP3 v_min p k) z).symm
  rw [h1, h2, ← liftEP3_sub]
  congr 1; funext z
  exact (resolventP3_sub (1 - p) (k + 1) (hP3 v_min p (k + 1)) (fun w => hP3 v_min p k (projMod3 k w)) z).symm

private lemma liftEP3_two_term_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    liftEP3 v_min p N (resolventP3 (1 - p) N f) y -
      (1 - p) * liftEP3 v_min p N (resolventP3 (1 - p) N f) (2 * y) =
    if (2 ^ v_min * y.val) % 3 = 1 then
      (3 * p) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
    else 0 := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  set U := resolventP3 q N f
  have h2y_mod : ((2 : ZMod (3 ^ (N + 1))) * y).val % 3 = (2 * y.val) % 3 :=
    val_mod3_mul_two (N + 1) (by omega) y
  unfold liftEP3
  by_cases hy0 : y.val % 3 = 0
  · have h2y0 : ((2 : ZMod (3 ^ (N + 1))) * y).val % 3 = 0 := by rw [h2y_mod]; omega
    have hnot : (2 ^ v_min * y.val) % 3 ≠ 1 := by rw [Nat.mul_mod, hy0]; omega
    simp only [hy0, h2y0, hnot, ↓reduceIte]; ring
  · have h2y_ne : ((2 : ZMod (3 ^ (N + 1))) * y).val % 3 ≠ 0 := by rw [h2y_mod]; omega
    by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · have h2_not : (2 ^ v_min * ((2 : ZMod (3 ^ (N + 1))) * y).val) % 3 ≠ 1 := by
        have hmul_eq : 2 ^ v_min * (2 * y.val) = (2 ^ v_min * y.val) * 2 := by ring
        rw [Nat.mul_mod, h2y_mod, ← Nat.mul_mod, hmul_eq, Nat.mul_mod, hact]; decide
      have h2_arg : ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1).val / 3 : ℕ) : ZMod (3 ^ N)) =
          t4Map3 N ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
        set z := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
        have hz_mod : z.val % 3 = 1 := by
          dsimp only [z]; rw [val_mod3_two_pow_mul (N + 1) v_min (by omega) y, hact]
        have hzm1 : (z - 1).val = z.val - 1 := by
          have heq : z - 1 = ((z.val - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
            rw [Nat.cast_sub (by omega : 1 ≤ z.val), ZMod.natCast_zmod_val, Nat.cast_one]
          rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := z.val_lt; omega)]
        set w := (z - 1).val / 3
        have hz_eq : z = ((3 * w + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          have h3w : 3 * w + 1 = z.val := by dsimp only [w]; omega
          rw [h3w, ZMod.natCast_zmod_val]
        have h4z : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1 =
            ((3 * (4 * w + 1) : ℕ) : ZMod (3 ^ (N + 1))) := by
          have hpow : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) = 4 * z := by
            dsimp only [z]; rw [pow_succ (2 : ZMod (3 ^ (N + 1))) v_min]; ring
          rw [hpow, hz_eq]; push_cast; ring
        rw [h4z, ZMod.val_natCast]
        have hdiv : ((3 * (4 * w + 1)) % 3 ^ (N + 1)) / 3 = (4 * w + 1) % 3 ^ N := by
          rw [pow_succ' 3 N, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
        rw [hdiv]
        unfold t4Map3
        apply ZMod.val_injective (3 ^ N)
        have heqR : 4 * (w : ZMod (3 ^ N)) + 1 = ((4 * w + 1 : ℕ) : ZMod (3 ^ N)) := by
          push_cast; rfl
        rw [heqR, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]
      simp only [hy0, h2y_ne, hact, h2_not, ↓reduceIte]
      rw [h2_arg]
      have hres := resolventP3_eq q hq0 hq1 N f
        ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
      change U _ - q ^ 2 * U (t4Map3 N _) = f _ at hres
      dsimp only [q] at hres ⊢
      linear_combination (3 * p) * hres
    · have h2_arg : (2 : ZMod (3 ^ (N + 1))) ^ v_min * (2 * y) =
          (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y := by
        rw [pow_succ (2 : ZMod (3 ^ (N + 1))) v_min]; ring
      have h2_act : (2 ^ v_min * ((2 : ZMod (3 ^ (N + 1))) * y).val) % 3 = 1 := by
        have h2v_ne := two_pow_mod3_ne_zero v_min
        have h1 : (2 ^ v_min * y.val) % 3 = 2 := by
          have hnz : (2 ^ v_min * y.val) % 3 ≠ 0 := by
            intro h0
            have h3 : 3 ∣ 2 ^ v_min * y.val := Nat.dvd_of_mod_eq_zero h0
            rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with hd | hd
            · exact h2v_ne (Nat.mod_eq_zero_of_dvd hd)
            · exact hy0 (Nat.mod_eq_zero_of_dvd hd)
          omega
        have hmul_eq : 2 ^ v_min * (2 * y.val) = (2 ^ v_min * y.val) * 2 := by ring
        rw [Nat.mul_mod, h2y_mod, ← Nat.mul_mod, hmul_eq, Nat.mul_mod, h1]
      simp only [hy0, h2y_ne, hact, h2_act, ↓reduceIte]
      rw [h2_arg]; ring

private lemma deltaYP3_two_term_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ (k + 2))) :
    deltaYP3 v_min p (k + 1) y - (1 - p) * deltaYP3 v_min p (k + 1) (2 * y) =
      if (2 ^ v_min * y.val) % 3 = 1 then
        (3 * p) * deltaYP3 v_min p k
          ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
      else 0 := by
  rw [deltaYP3_eq_liftEP3_deltaUP3 v_min p hp0 hp1 k hk y,
    deltaYP3_eq_liftEP3_deltaUP3 v_min p hp0 hp1 k hk (2 * y)]
  exact liftEP3_two_term_eq v_min p hp0 hp1 (k + 1) (deltaYP3 v_min p k) y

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
      Nat.mul_mod, ha0] at ha1
    omega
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
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [liftEP3_branchEmbThree_a0]; ring
  have hA1 : ∑ y ∈ A1, liftEP3 v_min p N U y ^ 2 =
      (3 * p * (1 - p)) ^ 2 * ∑ x : ZMod (3 ^ N), U x ^ 2 := by
    dsimp only [A1]
    rw [← branchEmbThree_image_eq_act (v_min + 1) N,
      Finset.sum_image (fun a _ b _ h => branchEmbThree_inj (v_min + 1) N h), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [liftEP3_branchEmbThree_a1]; ring
  rw [hA0, hA1]; ring

private lemma shellL2P3_eq_resolventEnergyP3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    shellL2P3 v_min p (k + 1) =
      3 * p ^ 2 * (1 + (1 - p) ^ 2) * resolventEnergyP3 v_min p k := by
  unfold shellL2P3 resolventEnergyP3
  rw [Finset.sum_congr rfl (fun y _ => by rw [deltaYP3_eq_liftEP3_deltaUP3 v_min p hp0 hp1 k hk y]),
    sum_liftEP3_sq, pow_succ' (3 : ℝ) (k + 1)]
  have h3ne : (3 ^ (k + 1) : ℝ) ≠ 0 := by positivity
  field_simp [h3ne]; ring

private lemma shellL2P3_wavelet_recurrence (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    shellL2P3 v_min p (k + 1) =
      (3 * p / (2 - p)) * shellL2P3 v_min p k +
      (4 * (1 - p) / (3 * (2 - p))) * waveletCrossCovP3 v_min p k := by
  set f := deltaYP3 v_min p k
  set g := deltaYP3 v_min p (k + 1)
  have hfeq := deltaYP3_two_term_eq v_min p hp0 hp1 k hk
  have hbij2 : Function.Bijective (fun y : ZMod (3 ^ (k + 2)) => (2 : ZMod (3 ^ (k + 2))) * y) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => (isUnit_two_zmod3 (k + 2)).mul_left_cancel h, rfl⟩
  have hsum_dbl : ∑ y : ZMod (3 ^ (k + 2)), g (2 * y) ^ 2 = ∑ y : ZMod (3 ^ (k + 2)), g y ^ 2 :=
    Fintype.sum_bijective (fun y : ZMod (3 ^ (k + 2)) => (2 : ZMod (3 ^ (k + 2))) * y)
      hbij2 _ _ (fun _ => rfl)
  set src : ZMod (3 ^ (k + 2)) → ℝ := fun y =>
    if (2 ^ v_min * y.val) % 3 = 1 then
      (3 * p) * f ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
    else 0
  have hsq : ∀ y : ZMod (3 ^ (k + 2)),
      g y ^ 2 = (1 - p) ^ 2 * g (2 * y) ^ 2 + 2 * (1 - p) * g (2 * y) * src y + src y ^ 2 := by
    intro y
    have h : g y = (1 - p) * g (2 * y) + src y := by have := hfeq y; dsimp only [f, g, src]; linarith
    rw [h]; ring
  have hsum_sq : ∑ y : ZMod (3 ^ (k + 2)), g y ^ 2 =
      (1 - p) ^ 2 * ∑ y : ZMod (3 ^ (k + 2)), g y ^ 2 +
      2 * (1 - p) * ∑ y : ZMod (3 ^ (k + 2)), g (2 * y) * src y +
      ∑ y : ZMod (3 ^ (k + 2)), src y ^ 2 := by
    conv_lhs => rw [Finset.sum_congr rfl (fun y _ => hsq y)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dbl]
    have hmid : ∑ y : ZMod (3 ^ (k + 2)), 2 * (1 - p) * g (2 * y) * src y =
        2 * (1 - p) * ∑ y : ZMod (3 ^ (k + 2)), g (2 * y) * src y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hmid]
  set A := Finset.univ.filter (fun y : ZMod (3 ^ (k + 2)) => (2 ^ v_min * y.val) % 3 = 1)
  have hsrc_emb : ∀ x : ZMod (3 ^ (k + 1)), src (branchEmbThree v_min (k + 1) x) = (3 * p) * f x := by
    intro x
    set y := branchEmbThree v_min (k + 1) x
    have hpow : (2 : ZMod (3 ^ (k + 2))) ^ v_min * y =
        ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
      dsimp only [y]; unfold branchEmbThree
      rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
    have hlt : 3 * x.val + 1 < 3 ^ (k + 2) := by
      have := x.val_lt; have hp : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1); omega
    have hact : (2 ^ v_min * y.val) % 3 = 1 := by
      rw [← val_mod3_two_pow_mul (k + 2) v_min (by omega) y, hpow, ZMod.val_natCast,
        Nat.mod_eq_of_lt hlt]; omega
    have hpre : ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) = x := by
      have heq : (2 : ZMod (3 ^ (k + 2))) ^ v_min * y - 1 =
          ((3 * x.val : ℕ) : ZMod (3 ^ (k + 2))) := by
        rw [hpow, Nat.cast_add, Nat.cast_one]; ring
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide),
        ZMod.natCast_zmod_val]
    dsimp only [src]; simp only [hact, ↓reduceIte, hpre]
  have hsrc0 : ∀ y : ZMod (3 ^ (k + 2)), y ∉ A → src y = 0 := by
    intro y hy
    have hnot : (2 ^ v_min * y.val) % 3 ≠ 1 := fun h1 =>
      hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    dsimp only [src]; simp only [hnot, ↓reduceIte]
  have hS2 : ∑ y : ZMod (3 ^ (k + 2)), src y ^ 2 =
      (3 * p) ^ 2 * ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2 := by
    have hfilt : ∑ y : ZMod (3 ^ (k + 2)), src y ^ 2 = ∑ y ∈ A, src y ^ 2 := by
      symm; apply Finset.sum_subset (Finset.subset_univ A)
      intro y _ hy; rw [hsrc0 y hy]; ring
    rw [hfilt]; dsimp only [A]
    rw [← branchEmbThree_image_eq_act v_min (k + 1),
      Finset.sum_image (fun a _ b _ h => branchEmbThree_inj v_min (k + 1) h), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [hsrc_emb]; ring
  have hgS : ∑ y : ZMod (3 ^ (k + 2)), g (2 * y) * src y =
      (3 * p) * ∑ x ∈ unitSet3 (k + 1), deltaXP3 v_min p k x * f x := by
    have hfilt : ∑ y : ZMod (3 ^ (k + 2)), g (2 * y) * src y = ∑ y ∈ A, g (2 * y) * src y := by
      symm; apply Finset.sum_subset (Finset.subset_univ A)
      intro y _ hy; rw [hsrc0 y hy, mul_zero]
    rw [hfilt]; dsimp only [A]
    rw [← branchEmbThree_image_eq_act v_min (k + 1),
      Finset.sum_image (fun a _ b _ h => branchEmbThree_inj v_min (k + 1) h), Finset.mul_sum]
    have hsub : ∑ x : ZMod (3 ^ (k + 1)), g (2 * branchEmbThree v_min (k + 1) x) *
          src (branchEmbThree v_min (k + 1) x) =
        ∑ x ∈ unitSet3 (k + 1), (3 * p) * (deltaXP3 v_min p k x * f x) := by
      symm
      calc ∑ x ∈ unitSet3 (k + 1), (3 * p) * (deltaXP3 v_min p k x * f x)
          = ∑ x : ZMod (3 ^ (k + 1)), (3 * p) * (deltaXP3 v_min p k x * f x) := by
              apply Finset.sum_subset (Finset.subset_univ _)
              intro x _ hx
              have hx0 : x.val % 3 = 0 := by
                by_contra hne; exact hx ((mem_unitSet3_iff (k + 1) x).mpr hne)
              have hfx : f x = 0 := deltaYP3_zero_on_mul3 v_min p k hk x hx0
              rw [hfx, mul_zero, mul_zero]
        _ = ∑ x : ZMod (3 ^ (k + 1)),
              g (2 * branchEmbThree v_min (k + 1) x) * src (branchEmbThree v_min (k + 1) x) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [hsrc_emb]; dsimp only [g, deltaXP3]; ring
    rw [hsub]
  rw [hS2, hgS] at hsum_sq
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h2p_ne : 2 - p ≠ 0 := by linarith
  have h3k_ne : (3 ^ k : ℝ) ≠ 0 := by positivity
  have hkey : p * ((2 - p) * ∑ y : ZMod (3 ^ (k + 2)), g y ^ 2) =
      p * (9 * p * ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2 +
        6 * (1 - p) * ∑ x ∈ unitSet3 (k + 1), deltaXP3 v_min p k x * f x) := by
    linear_combination hsum_sq
  have hlin := mul_left_cancel₀ hp_ne hkey
  have hlin' : ∑ y : ZMod (3 ^ (k + 2)), g y ^ 2 =
      (9 * p / (2 - p)) * ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2 +
      (6 * (1 - p) / (2 - p)) * ∑ x ∈ unitSet3 (k + 1), deltaXP3 v_min p k x * f x := by
    field_simp [h2p_ne]; linarith
  unfold shellL2P3 waveletCrossCovP3
  change ((3 : ℝ) ^ (k + 2))⁻¹ * ∑ y : ZMod (3 ^ (k + 2)), g y ^ 2 =
    (3 * p / (2 - p)) * (((3 : ℝ) ^ (k + 1))⁻¹ * ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2) +
    (4 * (1 - p) / (3 * (2 - p))) *
      (((2 * 3 ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ unitSet3 (k + 1), deltaXP3 v_min p k x * f x)
  rw [hlin']
  push_cast
  rw [pow_succ' (3 : ℝ) (k + 1), pow_succ' (3 : ℝ) k]
  field_simp [h3k_ne, h2p_ne]; ring

private lemma stratum_norm_laws_p3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    (v_min % 2 = 1 →
      ∑ x ∈ stratumSet3 (k + 1) 1, deltaYP3 v_min p k x ^ 2 =
        (1 - p) ^ 2 * ∑ x ∈ stratumSet3 (k + 1) 2, deltaYP3 v_min p k x ^ 2) ∧
    (v_min % 2 = 0 →
      ∑ x ∈ stratumSet3 (k + 1) 2, deltaYP3 v_min p k x ^ 2 =
        (1 - p) ^ 2 * ∑ x ∈ stratumSet3 (k + 1) 1, deltaYP3 v_min p k x ^ 2) ∧
    ∑ x ∈ stratumSet3 (k + 1) 0, deltaUP3 v_min p k x ^ 2 =
      (1 - p) ^ 4 * ∑ x ∈ stratumSet3 (k + 1) 1, deltaUP3 v_min p k x ^ 2 := by
  have h2pow_mod3 : ∀ m : ℕ, (m % 2 = 1 → 2 ^ m % 3 = 2) ∧ (m % 2 = 0 → 2 ^ m % 3 = 1) := by
    intro m; induction m with
    | zero => exact ⟨fun h => by omega, fun _ => by decide⟩
    | succ m ih =>
      constructor
      · intro ho; rw [pow_succ, Nat.mul_mod, ih.2 (by omega)]
      · intro he; rw [pow_succ, Nat.mul_mod, ih.1 (by omega)]
  have hS0 : ∑ x ∈ stratumSet3 (k + 1) 0, deltaUP3 v_min p k x ^ 2 =
      (1 - p) ^ 4 * ∑ x ∈ stratumSet3 (k + 1) 1, deltaUP3 v_min p k x ^ 2 := by
    have him01 : (stratumSet3 (k + 1) 0).image (t4Map3 (k + 1)) = stratumSet3 (k + 1) 1 := by
      ext y; simp only [stratumSet3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx0, rfl⟩; rw [t4Map3_mod3 (k + 1) (by omega) x, Nat.add_mod, hx0]
      · intro hy1
        rcases (t4Map3_bijective (k + 1)).2 y with ⟨x, hx⟩
        refine ⟨x, ?_, hx⟩
        have hm := t4Map3_mod3 (k + 1) (by omega) x; rw [hx, hy1] at hm; omega
    have hpt : ∀ x ∈ stratumSet3 (k + 1) 0,
        deltaUP3 v_min p k x = (1 - p) ^ 2 * deltaUP3 v_min p k (t4Map3 (k + 1) x) := by
      intro x hx
      have hx0 : x.val % 3 = 0 := (Finset.mem_filter.mp hx).2
      have hr := resolventP3_eq (1 - p) (by linarith) (by linarith) (k + 1) (deltaYP3 v_min p k) x
      rw [deltaYP3_zero_on_mul3 v_min p k hk x hx0] at hr
      change deltaUP3 v_min p k x - (1 - p) ^ 2 * deltaUP3 v_min p k (t4Map3 (k + 1) x) = 0 at hr
      linarith
    rw [Finset.sum_congr rfl (fun x hx => by rw [hpt x hx, mul_pow]), ← Finset.mul_sum,
      ← him01, Finset.sum_image (fun a _ b _ h => (t4Map3_bijective (k + 1)).1 h)]
    ring
  have hmul2_im : ∀ r s : ℕ, (2 * r) % 3 = s → r < 3 → s < 3 →
      (stratumSet3 (k + 1) r).image (fun x : ZMod (3 ^ (k + 1)) => (2 : ZMod (3 ^ (k + 1))) * x) =
        stratumSet3 (k + 1) s := by
    intro r s hrs hr hs
    ext y; simp only [stratumSet3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxr, rfl⟩
      rw [val_mod3_mul_two (k + 1) (by omega) x, Nat.mul_mod, hxr]; omega
    · intro hys
      refine ⟨inv2Three (k + 1) * y, ?_, by rw [← mul_assoc, two_mul_inv2Three, one_mul]⟩
      have h2 := val_mod3_mul_two (k + 1) (by omega) (inv2Three (k + 1) * y)
      rw [← mul_assoc, two_mul_inv2Three, one_mul, hys] at h2
      omega
  have hrel : ∀ (a b : ℕ), a < 3 → b < 3 → (2 * a) % 3 = b →
      (∀ x ∈ stratumSet3 (k + 1) a, (2 ^ v_min * x.val) % 3 ≠ 1) →
      ∑ x ∈ stratumSet3 (k + 1) a, deltaYP3 v_min p k x ^ 2 =
        (1 - p) ^ 2 * ∑ y ∈ stratumSet3 (k + 1) b, deltaYP3 v_min p k y ^ 2 := by
    intro a b ha hb hab hnot
    have hpt : ∀ x ∈ stratumSet3 (k + 1) a,
        deltaYP3 v_min p k x = (1 - p) * deltaYP3 v_min p k (2 * x) := by
      intro x hx
      cases k with
      | zero => omega
      | succ m =>
        cases m with
        | zero =>
          -- k = 1: deltaYP3 v_min p 1 y = hP3 2 y - hP3 1 (projMod3 1 y)
          have h1 := liftEP3_two_term_eq v_min p hp0 hp1 1 (hP3 v_min p 1) x
          have h0 := liftEP3_two_term_eq v_min p hp0 hp1 0 (hP3 v_min p 0) (projMod3 1 x)
          have hn1 : (2 ^ v_min * x.val) % 3 ≠ 1 := hnot x hx
          have hn0 : (2 ^ v_min * (projMod3 1 x).val) % 3 ≠ 1 := by
            rw [Nat.mul_mod, projMod3_mod3_eq 1 (by decide) x, ← Nat.mul_mod]; exact hn1
          simp only [hn1, ↓reduceIte] at h1
          simp only [hn0, ↓reduceIte] at h0
          have h2proj : projMod3 1 ((2 : ZMod (3 ^ 2)) * x) = 2 * projMod3 1 x := by
            rw [map_mul, map_ofNat]
          unfold deltaYP3
          change hP3 v_min p 2 x - hP3 v_min p 1 (projMod3 1 x) =
            (1 - p) * (hP3 v_min p 2 (2 * x) - hP3 v_min p 1 (projMod3 1 (2 * x)))
          rw [h2proj]
          change liftEP3 v_min p 1 (resolventP3 (1 - p) 1 (hP3 v_min p 1)) x -
            liftEP3 v_min p 0 (resolventP3 (1 - p) 0 (hP3 v_min p 0)) (projMod3 1 x) =
            (1 - p) * (liftEP3 v_min p 1 (resolventP3 (1 - p) 1 (hP3 v_min p 1)) (2 * x) -
              liftEP3 v_min p 0 (resolventP3 (1 - p) 0 (hP3 v_min p 0)) (2 * projMod3 1 x))
          linarith
        | succ m' =>
          have h2 := deltaYP3_two_term_eq v_min p hp0 hp1 (m' + 1) (by omega) x
          simp only [hnot x hx, ↓reduceIte] at h2
          linarith
    rw [Finset.sum_congr rfl (fun x hx => by rw [hpt x hx, mul_pow]), ← Finset.mul_sum,
      ← hmul2_im a b hab ha hb,
      Finset.sum_image (fun u _ v _ h => (isUnit_two_zmod3 (k + 1)).mul_left_cancel h)]
  refine ⟨?_, ?_, hS0⟩
  · intro hodd
    apply hrel 1 2 (by decide) (by decide) (by decide)
    intro x hx
    have hx1 : x.val % 3 = 1 := (Finset.mem_filter.mp hx).2
    rw [Nat.mul_mod, (h2pow_mod3 v_min).1 hodd, hx1]; decide
  · intro heven
    apply hrel 2 1 (by decide) (by decide) (by decide)
    intro x hx
    have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
    rw [Nat.mul_mod, (h2pow_mod3 v_min).2 heven, hx2]; decide

/-! ### Pure-`ℝ` `L^2` Triangle Inequality & `2 × 2` Gram Discriminant Helpers -/

private lemma finset_cauchy_schwarz {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ x ∈ s, a x * b x) ^ 2 ≤ (∑ x ∈ s, a x ^ 2) * (∑ x ∈ s, b x ^ 2) := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (a x * b y - a y * b x) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (a x * b y - a y * b x) ^ 2 =
      2 * ((∑ x ∈ s, a x ^ 2) * (∑ x ∈ s, b x ^ 2) - (∑ x ∈ s, a x * b x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (a x * b y - a y * b x) ^ 2 =
        a x ^ 2 * (∑ y ∈ s, b y ^ 2) - 2 * (a x * b x) * (∑ y ∈ s, a y * b y) +
          b x ^ 2 * (∑ y ∈ s, a y ^ 2) := by
      intro x _
      have hpt : ∀ y ∈ s, (a x * b y - a y * b x) ^ 2 =
          a x ^ 2 * b y ^ 2 - 2 * (a x * b x) * (a y * b y) + b x ^ 2 * a y ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : ∑ x ∈ s, 2 * (a x * b x) = 2 * ∑ x ∈ s, a x * b x := by rw [← Finset.mul_sum]
    rw [h2]; ring
  linarith

private lemma l2_norm_add_le {α : Type*} (s : Finset α) (u v : α → ℝ) :
    Real.sqrt (∑ x ∈ s, (u x + v x) ^ 2) ≤
      Real.sqrt (∑ x ∈ s, u x ^ 2) + Real.sqrt (∑ x ∈ s, v x ^ 2) := by
  have hu : 0 ≤ ∑ x ∈ s, u x ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hv : 0 ≤ ∑ x ∈ s, v x ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := finset_cauchy_schwarz s u v
  have hcs_rt : ∑ x ∈ s, u x * v x ≤
      Real.sqrt (∑ x ∈ s, u x ^ 2) * Real.sqrt (∑ x ∈ s, v x ^ 2) := by
    rw [← Real.sqrt_mul hu]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  have hsq : ∑ x ∈ s, (u x + v x) ^ 2 ≤
      (Real.sqrt (∑ x ∈ s, u x ^ 2) + Real.sqrt (∑ x ∈ s, v x ^ 2)) ^ 2 := by
    have hexp : ∑ x ∈ s, (u x + v x) ^ 2 =
        ∑ x ∈ s, u x ^ 2 + 2 * ∑ x ∈ s, u x * v x + ∑ x ∈ s, v x ^ 2 := by
      have hpt : ∀ x ∈ s, (u x + v x) ^ 2 = u x ^ 2 + 2 * (u x * v x) + v x ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    have hsqR : (Real.sqrt (∑ x ∈ s, u x ^ 2) + Real.sqrt (∑ x ∈ s, v x ^ 2)) ^ 2 =
        ∑ x ∈ s, u x ^ 2 + 2 * (Real.sqrt (∑ x ∈ s, u x ^ 2) * Real.sqrt (∑ x ∈ s, v x ^ 2)) +
          ∑ x ∈ s, v x ^ 2 := by
      ring_nf; rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  have hnn : 0 ≤ Real.sqrt (∑ x ∈ s, u x ^ 2) + Real.sqrt (∑ x ∈ s, v x ^ 2) := by positivity
  rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsq

private lemma l2_norm_sub_ge {α : Type*} (s : Finset α) (u v : α → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (∑ x ∈ s, u x ^ 2) - c * Real.sqrt (∑ x ∈ s, v x ^ 2) ≤
      Real.sqrt (∑ x ∈ s, (u x - c * v x) ^ 2) := by
  have htri := l2_norm_add_le s (fun x => u x - c * v x) (fun x => c * v x)
  have h1 : ∀ x ∈ s, (u x - c * v x + c * v x) ^ 2 = u x ^ 2 := fun _ _ => by ring
  have h2 : ∑ x ∈ s, (c * v x) ^ 2 = c ^ 2 * ∑ x ∈ s, v x ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Finset.sum_congr rfl h1, h2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at htri
  linarith

private lemma l2_norm_sum_le {α ι : Type*} (s : Finset α) (I : Finset ι) (g : ι → α → ℝ) :
    Real.sqrt (∑ x ∈ s, (∑ i ∈ I, g i x) ^ 2) ≤
      ∑ i ∈ I, Real.sqrt (∑ x ∈ s, g i x ^ 2) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.sum_insert ha]
    have hpt : ∀ x ∈ s, (∑ i ∈ insert a I, g i x) ^ 2 = (g a x + ∑ i ∈ I, g i x) ^ 2 := fun x _ => by
      rw [Finset.sum_insert ha]
    rw [Finset.sum_congr rfl hpt]
    exact le_trans (l2_norm_add_le s (g a) (fun x => ∑ i ∈ I, g i x)) (add_le_add le_rfl ih)

private lemma quad_form_two_by_two_le (A B C L w X Y : ℝ)
    (h1 : A < L * w) (hdisc : C ^ 2 ≤ (L * w - A) * (L - B)) :
    A * X ^ 2 + 2 * C * X * Y + B * Y ^ 2 ≤ L * (w * X ^ 2 + Y ^ 2) := by
  set d := L * w - A
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hid : L * (w * X ^ 2 + Y ^ 2) - (A * X ^ 2 + 2 * C * X * Y + B * Y ^ 2) =
      d * (X - C / d * Y) ^ 2 + (d * (L - B) - C ^ 2) / d * Y ^ 2 := by
    dsimp only [d]; field_simp [hd_ne]; ring
  have hterm1 : 0 ≤ d * (X - C / d * Y) ^ 2 := mul_nonneg (le_of_lt hd_pos) (sq_nonneg _)
  have hterm2 : 0 ≤ (d * (L - B) - C ^ 2) / d * Y ^ 2 :=
    mul_nonneg (div_nonneg (by dsimp only [d]; linarith) (le_of_lt hd_pos)) (sq_nonneg Y)
  linarith

/-! ### Exact `mod 9` `9`-Cycle Definitions & Preimage Stratum Laws -/

/-- Exact `T_4`-cycle order modulo `9`: `0 → 1 → 5 → 3 → 4 → 8 → 6 → 7 → 2 → 0`. -/
def cyc9Val (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 3
  | 4 => 4
  | 5 => 8
  | 6 => 6
  | 7 => 7
  | _ => 2

/-- Exact `mod 9` `X`-weight (`S_1` + `q^2 S_0` dead-zone) on `cyc9Val i` for any `v_min : ℕ`. -/
noncomputable def mod9A (v_min : ℕ) (q : ℝ) (i : Fin 9) : ℝ :=
  let r := cyc9Val i
  if r % 3 = 0 then 0
  else
    let e := if (2 ^ (v_min % 6) * r) % 3 = 1 then v_min % 6 else v_min % 6 + 1
    let wt : ℝ := if (2 ^ (v_min % 6) * r) % 3 = 1 then 1 else q
    let s := ((2 ^ e * r) % 9 - 1) / 3
    if s = 1 then wt else if s = 0 then wt * q ^ 2 else 0

/-- Exact `mod 9` `Y`-weight (`S_2` stratum) on `cyc9Val i` for any `v_min : ℕ`. -/
noncomputable def mod9B (v_min : ℕ) (q : ℝ) (i : Fin 9) : ℝ :=
  let r := cyc9Val i
  if r % 3 = 0 then 0
  else
    let e := if (2 ^ (v_min % 6) * r) % 3 = 1 then v_min % 6 else v_min % 6 + 1
    let wt : ℝ := if (2 ^ (v_min % 6) * r) % 3 = 1 then 1 else q
    let s := ((2 ^ e * r) % 9 - 1) / 3
    if s = 2 then wt else 0

/-- Exact `9`-cycle resolvent response `mod9UA` (`(I - q^2 C_9)^{-1} mod9A`). -/
noncomputable def mod9UA (v_min : ℕ) (q : ℝ) (i : Fin 9) : ℝ :=
  (1 - q ^ 18)⁻¹ * ∑ j : Fin 9, (q ^ 2) ^ ((j.val + 9 - i.val) % 9) * mod9A v_min q j

/-- Exact `9`-cycle resolvent response `mod9UB` (`(I - q^2 C_9)^{-1} mod9B`). -/
noncomputable def mod9UB (v_min : ℕ) (q : ℝ) (i : Fin 9) : ℝ :=
  (1 - q ^ 18)⁻¹ * ∑ j : Fin 9, (q ^ 2) ^ ((j.val + 9 - i.val) % 9) * mod9B v_min q j

private lemma two_pow_mod9_period (n : ℕ) : 2 ^ n % 9 = 2 ^ (n % 6) % 9 := by
  have h6 : ∀ m : ℕ, 2 ^ (6 * m) % 9 = 1 := by
    intro m; induction m with
    | zero => decide
    | succ m ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; decide
  have hdm : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
  conv_lhs => rw [hdm]
  rw [pow_add, Nat.mul_mod, h6 (n / 6), one_mul, Nat.mod_mod]

private lemma two_pow_mod3_eq_mod6 (n : ℕ) : 2 ^ n % 3 = 2 ^ (n % 6) % 3 := by
  have h := two_pow_mod9_period n
  have h1 : 2 ^ n % 3 = (2 ^ n % 9) % 3 := (Nat.mod_mod_of_dvd (2 ^ n) (by decide)).symm
  have h2 : 2 ^ (n % 6) % 3 = (2 ^ (n % 6) % 9) % 3 :=
    (Nat.mod_mod_of_dvd (2 ^ (n % 6)) (by decide)).symm
  rw [h1, h, ← h2]

private lemma cyc9Val_step (i : Fin 9) :
    (4 * cyc9Val i + 1) % 9 = cyc9Val ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases i <;> decide

private lemma cyc9Val_lt9 (i : Fin 9) : cyc9Val i < 9 := by fin_cases i <;> decide

private lemma cyc9Val_iter (i : Fin 9) (j : ℕ) :
    ∀ (N : ℕ), 2 ≤ N → ∀ (x : ZMod (3 ^ N)), x.val % 9 = cyc9Val i →
      (t4Iter3 N j x).val % 9 = cyc9Val ⟨(i.val + j) % 9, Nat.mod_lt _ (by decide)⟩ := by
  induction j with
  | zero =>
    intro N _ x hx
    simp only [t4Iter3, Function.iterate_zero_apply, add_zero, Nat.mod_eq_of_lt i.isLt]
    exact hx
  | succ j ih =>
    intro N hN x hx
    unfold t4Iter3; rw [Function.iterate_succ_apply']
    have hprev := ih N hN x hx
    unfold t4Iter3 at hprev
    have hstep : ∀ y : ZMod (3 ^ N), (t4Map3 N y).val % 9 = (4 * y.val + 1) % 9 := by
      intro y
      have heq : t4Map3 N y = ((4 * y.val + 1 : ℕ) : ZMod (3 ^ N)) := by
        unfold t4Map3
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        push_cast; rfl
      have h9dvd : 9 ∣ 3 ^ N := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 hN
      rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h9dvd]
    rw [hstep, Nat.add_mod, Nat.mul_mod, hprev, ← Nat.mod_eq_of_lt (cyc9Val_lt9 _),
      ← Nat.mul_mod, ← Nat.add_mod, cyc9Val_step]
    congr 1; apply Fin.ext; dsimp only; omega

private lemma cyc9Val_inj : Function.Injective cyc9Val := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)

private lemma cyc9Val_surj (r : ℕ) (hr : r < 9) : ∃ i : Fin 9, cyc9Val i = r := by
  interval_cases r
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩
  · exact ⟨⟨8, by decide⟩, rfl⟩
  · exact ⟨⟨3, by decide⟩, rfl⟩
  · exact ⟨⟨4, by decide⟩, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl⟩
  · exact ⟨⟨6, by decide⟩, rfl⟩
  · exact ⟨⟨7, by decide⟩, rfl⟩
  · exact ⟨⟨5, by decide⟩, rfl⟩

private lemma sum_zmod_eq_sum_mod9 (N : ℕ) (g : ZMod (3 ^ N) → ℝ) :
    ∑ x : ZMod (3 ^ N), g x = ∑ i : Fin 9, ∑ x ∈ mod9Set3 N (cyc9Val i), g x := by
  have hbij : Finset.univ.biUnion (fun i : Fin 9 => mod9Set3 N (cyc9Val i)) =
      (Finset.univ : Finset (ZMod (3 ^ N))) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mod9Set3, Finset.mem_filter]
    constructor
    · intro _; trivial
    · intro _; rcases cyc9Val_surj (x.val % 9) (Nat.mod_lt _ (by decide)) with ⟨i, hi⟩
      exact ⟨i, hi.symm⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 9)))
      (fun i => mod9Set3 N (cyc9Val i)) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro x ha hb
    have h1 : x.val % 9 = cyc9Val a := (Finset.mem_filter.mp ha).2
    have h2 : x.val % 9 = cyc9Val b := (Finset.mem_filter.mp hb).2
    exact hab (cyc9Val_inj (by omega))
  rw [← hbij, Finset.sum_biUnion hdisj]

private lemma mod9_t4Iter3_image (N : ℕ) (hN : 2 ≤ N) (i : Fin 9) (j : ℕ) :
    (mod9Set3 N (cyc9Val i)).image (t4Iter3 N j) =
      mod9Set3 N (cyc9Val ⟨(i.val + j) % 9, Nat.mod_lt _ (by decide)⟩) := by
  ext y; simp only [mod9Set3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact cyc9Val_iter i j N hN x hx
  · intro hy
    rcases (t4Iter3_bijective N j).2 y with ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    rcases cyc9Val_surj (x.val % 9) (Nat.mod_lt _ (by decide)) with ⟨ix, hix⟩
    have h1 := cyc9Val_iter ix j N hN x hix.symm
    rw [hx, hy] at h1
    have hfin := cyc9Val_inj h1
    have hval : (ix.val + j) % 9 = (i.val + j) % 9 := congrArg Fin.val hfin.symm
    have hix_eq : ix = i := Fin.ext (by have := ix.isLt; have := i.isLt; omega)
    rw [← hix, hix_eq]

private lemma mod9_stratum_norm_of_liftEP3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (hm : 1 ≤ m) (i : Fin 9) :
    let q := 1 - p
    Real.sqrt (∑ y ∈ mod9Set3 (m + 2) (cyc9Val i), deltaYP3 v_min p (m + 1) y ^ 2) =
      (3 * p) * (mod9A v_min q i * Real.sqrt (∑ x ∈ stratumSet3 (m + 1) 1, deltaUP3 v_min p m x ^ 2) +
        mod9B v_min q i * Real.sqrt (∑ x ∈ stratumSet3 (m + 1) 2, deltaUP3 v_min p m x ^ 2)) := by
  dsimp only
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  set U := deltaUP3 v_min p m
  set X := Real.sqrt (∑ x ∈ stratumSet3 (m + 1) 1, U x ^ 2)
  set Y := Real.sqrt (∑ x ∈ stratumSet3 (m + 1) 2, U x ^ 2)
  have hU_eq : ∀ y : ZMod (3 ^ (m + 2)), deltaYP3 v_min p (m + 1) y = liftEP3 v_min p (m + 1) U y :=
    deltaYP3_eq_liftEP3_deltaUP3 v_min p hp0 hp1 m hm
  have hS0_U : ∑ x ∈ stratumSet3 (m + 1) 0, U x ^ 2 = q ^ 4 * ∑ x ∈ stratumSet3 (m + 1) 1, U x ^ 2 :=
    (stratum_norm_laws_p3 v_min p hp0 hp1 m hm).2.2
  set r := cyc9Val i
  have hr_lt : r < 9 := cyc9Val_lt9 i
  by_cases hr0 : r % 3 = 0
  · have hsum0 : ∑ y ∈ mod9Set3 (m + 2) r, deltaYP3 v_min p (m + 1) y ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro y hy
      have hy9 : y.val % 9 = r := (Finset.mem_filter.mp hy).2
      have hy3 : y.val % 3 = 0 := by omega
      rw [deltaYP3_zero_on_mul3 v_min p (m + 1) (by omega) y hy3]; ring
    rw [hsum0, Real.sqrt_zero]
    unfold mod9A mod9B; dsimp only [r] at hr0 ⊢
    simp only [hr0, ↓reduceIte, zero_mul, add_zero, mul_zero]
  · set e_small := if (2 ^ (v_min % 6) * r) % 3 = 1 then v_min % 6 else v_min % 6 + 1
    set e_full := if (2 ^ (v_min % 6) * r) % 3 = 1 then v_min else v_min + 1
    set wt : ℝ := if (2 ^ (v_min % 6) * r) % 3 = 1 then 1 else q
    set s := ((2 ^ e_small * r) % 9 - 1) / 3
    have he_mod9 : (2 ^ e_full * r) % 9 = (2 ^ e_small * r) % 9 := by
      dsimp only [e_full, e_small]
      split_ifs
      · rw [Nat.mul_mod, two_pow_mod9_period v_min, ← Nat.mul_mod]
      · rw [pow_succ 2 v_min, pow_succ 2 (v_min % 6), Nat.mul_mod (2 ^ v_min * 2) r 9,
          Nat.mul_mod (2 ^ v_min) 2 9, two_pow_mod9_period v_min, ← Nat.mul_mod (2 ^ (v_min % 6)) 2 9,
          ← Nat.mul_mod]
    have he_act : (2 ^ e_full * r) % 3 = 1 := by
      dsimp only [e_full]
      split_ifs with h1
      · rw [Nat.mul_mod, two_pow_mod3_eq_mod6 v_min, ← Nat.mul_mod]; exact h1
      · have h2ne := two_pow_mod3_ne_zero (v_min % 6)
        have h2 : (2 ^ (v_min % 6) * r) % 3 = 2 := by
          have hnz : (2 ^ (v_min % 6) * r) % 3 ≠ 0 := by
            intro h0
            rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h0) with hd | hd
            · exact h2ne (Nat.mod_eq_zero_of_dvd hd)
            · exact hr0 (Nat.mod_eq_zero_of_dvd hd)
          omega
        have h2eq : (2 ^ v_min * r) % 3 = 2 := by
          rw [Nat.mul_mod, two_pow_mod3_eq_mod6 v_min, ← Nat.mul_mod, h2]
        rw [pow_succ 2 v_min, show 2 ^ v_min * 2 * r = (2 ^ v_min * r) * 2 by ring,
          Nat.mul_mod, h2eq]
    have he_small_act : (2 ^ e_small * r) % 3 = 1 := by
      have h1 : (2 ^ e_small * r) % 3 = ((2 ^ e_small * r) % 9) % 3 :=
        (Nat.mod_mod_of_dvd _ (by decide)).symm
      have h2 : (2 ^ e_full * r) % 3 = ((2 ^ e_full * r) % 9) % 3 :=
        (Nat.mod_mod_of_dvd _ (by decide)).symm
      rw [h1, ← he_mod9, ← h2, he_act]
    have hs_lt : s < 3 := by dsimp only [s]; omega
    have him_emb : (stratumSet3 (m + 1) s).image (branchEmbThree e_full (m + 1)) = mod9Set3 (m + 2) r := by
      have h9dvd : 9 ∣ 3 ^ (m + 2) := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
      ext y; simp only [stratumSet3, mod9Set3, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hxs, rfl⟩
        set y' := branchEmbThree e_full (m + 1) x
        have hpow : (2 : ZMod (3 ^ (m + 2))) ^ e_full * y' =
            ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 2))) := by
          dsimp only [y']; unfold branchEmbThree
          rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
        have hlt : 3 * x.val + 1 < 3 ^ (m + 2) := by
          have := x.val_lt; have hp : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1); omega
        have hLHS : ((2 : ZMod (3 ^ (m + 2))) ^ e_full * y').val % 9 = (2 ^ e_full * y'.val) % 9 := by
          have heq : (2 : ZMod (3 ^ (m + 2))) ^ e_full * y' =
              ((2 ^ e_full * y'.val : ℕ) : ZMod (3 ^ (m + 2))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val y']
            push_cast; rfl
          rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h9dvd]
        have hRHS : ((2 : ZMod (3 ^ (m + 2))) ^ e_full * y').val % 9 = (3 * s + 1) % 9 := by
          rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          omega
        have h3s1 : (3 * s + 1) % 9 = (2 ^ e_full * r) % 9 := by
          rw [he_mod9]; dsimp only [s]; omega
        have hcong : (2 ^ e_full * y'.val) % 9 = (2 ^ e_full * r) % 9 := by omega
        have hinv : ∃ c : ℕ, (c * 2 ^ e_full) % 9 = 1 := by
          have hm6 : e_full % 6 < 6 := Nat.mod_lt _ (by decide)
          have hp9 := two_pow_mod9_period e_full
          interval_cases (e_full % 6)
          · exact ⟨1, by rw [Nat.mul_mod, hp9]; decide⟩
          · exact ⟨5, by rw [Nat.mul_mod, hp9]; decide⟩
          · exact ⟨7, by rw [Nat.mul_mod, hp9]; decide⟩
          · exact ⟨8, by rw [Nat.mul_mod, hp9]; decide⟩
          · exact ⟨4, by rw [Nat.mul_mod, hp9]; decide⟩
          · exact ⟨2, by rw [Nat.mul_mod, hp9]; decide⟩
        rcases hinv with ⟨c, hc⟩
        have hy_mod : y'.val % 9 = (c * (2 ^ e_full * y'.val)) % 9 := by
          rw [← mul_assoc, Nat.mul_mod, hc, one_mul, Nat.mod_mod]
        have hr_mod : r % 9 = (c * (2 ^ e_full * r)) % 9 := by
          rw [← mul_assoc, Nat.mul_mod, hc, one_mul, Nat.mod_mod]
        rw [hy_mod, Nat.mul_mod c, hcong, ← Nat.mul_mod c, ← hr_mod, Nat.mod_eq_of_lt hr_lt]
      · intro hyr
        have hy_act : (2 ^ e_full * y.val) % 3 = 1 := by
          have h1 : y.val % 3 = r % 3 := by omega
          rw [Nat.mul_mod, h1, ← Nat.mul_mod, he_act]
        have hmem : y ∈ Finset.univ.image (branchEmbThree e_full (m + 1)) := by
          rw [branchEmbThree_image_eq_act e_full (m + 1)]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_act⟩
        rcases Finset.mem_image.mp hmem with ⟨x, _, rfl⟩
        refine ⟨x, ?_, rfl⟩
        set y' := branchEmbThree e_full (m + 1) x
        have hpow : (2 : ZMod (3 ^ (m + 2))) ^ e_full * y' =
            ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 2))) := by
          dsimp only [y']; unfold branchEmbThree
          rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
        have hlt : 3 * x.val + 1 < 3 ^ (m + 2) := by
          have := x.val_lt; have hp : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1); omega
        have hLHS : ((2 : ZMod (3 ^ (m + 2))) ^ e_full * y').val % 9 = (2 ^ e_full * r) % 9 := by
          have heq : (2 : ZMod (3 ^ (m + 2))) ^ e_full * y' =
              ((2 ^ e_full * y'.val : ℕ) : ZMod (3 ^ (m + 2))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val y']
            push_cast; rfl
          rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h9dvd, Nat.mul_mod, hyr,
            Nat.mul_mod (2 ^ e_full) r 9, Nat.mod_eq_of_lt hr_lt]
        rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, he_mod9] at hLHS
        dsimp only [s]; omega
    have hsum_eq : ∑ y ∈ mod9Set3 (m + 2) r, deltaYP3 v_min p (m + 1) y ^ 2 =
        (3 * p * wt) ^ 2 * ∑ x ∈ stratumSet3 (m + 1) s, U x ^ 2 := by
      rw [← him_emb, Finset.sum_image (fun a _ b _ h => branchEmbThree_inj e_full (m + 1) h), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hU_eq]
      dsimp only [e_full, wt]
      split_ifs
      · rw [liftEP3_branchEmbThree_a0]; ring
      · rw [liftEP3_branchEmbThree_a1]; dsimp only [q]; ring
    have hwt_nn : 0 ≤ 3 * p * wt := by
      dsimp only [wt]; split_ifs <;> positivity
    rw [hsum_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hwt_nn]
    have hA_eq : mod9A v_min q i = if s = 1 then wt else if s = 0 then wt * q ^ 2 else 0 := by
      unfold mod9A; dsimp only; change (if r % 3 = 0 then 0 else _) = _
      simp only [hr0, ↓reduceIte]; rfl
    have hB_eq : mod9B v_min q i = if s = 2 then wt else 0 := by
      unfold mod9B; dsimp only; change (if r % 3 = 0 then 0 else _) = _
      simp only [hr0, ↓reduceIte]; rfl
    rw [hA_eq, hB_eq]
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs_cases with hs0 | hs1 | hs2
    · rw [hs0]
      simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte,
        zero_mul, add_zero]
      have hS0_rt : Real.sqrt (∑ x ∈ stratumSet3 (m + 1) 0, U x ^ 2) = q ^ 2 * X := by
        rw [hS0_U, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (sq_nonneg q)]
      rw [hS0_rt]; dsimp only [X]; ring
    · rw [hs1]
      simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_mul, add_zero]
      dsimp only [X]; ring
    · rw [hs2]
      simp only [show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
        zero_mul, zero_add]
      dsimp only [Y]; ring

private lemma mod9_universal_gram_bound_succ (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (hm : 1 ≤ m) (L : ℝ) :
    let q := 1 - p
    let AA := 3 * p ^ 2 * ∑ i : Fin 9, mod9UA v_min q i ^ 2
    let BB := 3 * p ^ 2 * ∑ i : Fin 9, mod9UB v_min q i ^ 2
    let AB := 3 * p ^ 2 * ∑ i : Fin 9, mod9UA v_min q i * mod9UB v_min q i
    AA < L * (1 + q ^ 4) →
    AB ^ 2 ≤ (L * (1 + q ^ 4) - AA) * (L - BB) →
    shellL2P3 v_min p (m + 2) ≤ L * shellL2P3 v_min p (m + 1) := by
  dsimp only
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have h1q18_pos : 0 < 1 - q ^ 18 := by
    have : q ^ 18 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
    linarith
  set U := deltaUP3 v_min p (m + 1)
  set f := deltaYP3 v_min p (m + 1)
  set U_prev := deltaUP3 v_min p m
  set X := Real.sqrt (∑ x ∈ stratumSet3 (m + 1) 1, U_prev x ^ 2)
  set Y := Real.sqrt (∑ x ∈ stratumSet3 (m + 1) 2, U_prev x ^ 2)
  intro hAA hdisc
  have h9_bound : ∀ i : Fin 9,
      Real.sqrt (∑ x ∈ mod9Set3 (m + 2) (cyc9Val i), U x ^ 2) ≤
        (3 * p) * (mod9UA v_min q i * X + mod9UB v_min q i * Y) := by
    intro i
    set Mi := mod9Set3 (m + 2) (cyc9Val i)
    have htri := l2_norm_sub_ge Mi U (fun x => U (t4Iter3 (m + 2) 9 x)) (q ^ 18) (by positivity)
    have him9 : Mi.image (t4Iter3 (m + 2) 9) = Mi := by
      have h := mod9_t4Iter3_image (m + 2) (by omega) i 9
      simpa only [show (i.val + 9) % 9 = i.val by have := i.isLt; omega] using h
    have hsum9 : ∑ x ∈ Mi, U (t4Iter3 (m + 2) 9 x) ^ 2 = ∑ x ∈ Mi, U x ^ 2 := by
      conv_rhs => rw [← him9]
      rw [Finset.sum_image (fun a _ b _ h => (t4Iter3_bijective (m + 2) 9).1 h)]
    have hpt : ∀ x ∈ Mi, (U x - q ^ 18 * U (t4Iter3 (m + 2) 9 x)) ^ 2 =
        (∑ j ∈ Finset.range 9, (q ^ 2) ^ j * f (t4Iter3 (m + 2) j x)) ^ 2 := by
      intro x _
      have hu := resolventP3_unroll q hq0 hq1 (m + 2) f 9 x
      have hq18 : (q ^ 2) ^ 9 = q ^ 18 := by ring
      rw [hq18] at hu
      change U x - q ^ 18 * U (t4Iter3 (m + 2) 9 x) = _ at hu
      rw [hu]
    rw [hsum9, Finset.sum_congr rfl hpt] at htri
    have hsum_le := l2_norm_sum_le Mi (Finset.range 9)
      (fun j x => (q ^ 2) ^ j * f (t4Iter3 (m + 2) j x))
    have hterm : ∀ j ∈ Finset.range 9,
        Real.sqrt (∑ x ∈ Mi, ((q ^ 2) ^ j * f (t4Iter3 (m + 2) j x)) ^ 2) =
          (q ^ 2) ^ j * Real.sqrt (∑ y ∈ mod9Set3 (m + 2) (cyc9Val ⟨(i.val + j) % 9, Nat.mod_lt _ (by decide)⟩), f y ^ 2) := by
      intro j _
      have hpull : ∑ x ∈ Mi, ((q ^ 2) ^ j * f (t4Iter3 (m + 2) j x)) ^ 2 =
          ((q ^ 2) ^ j) ^ 2 * ∑ x ∈ Mi, f (t4Iter3 (m + 2) j x) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hpull, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (sq_nonneg q) j),
        ← mod9_t4Iter3_image (m + 2) (by omega) i j,
        Finset.sum_image (fun a _ b _ h => (t4Iter3_bijective (m + 2) j).1 h)]
    rw [Finset.sum_congr rfl hterm] at hsum_le
    have hreindex : ∑ j ∈ Finset.range 9,
          (q ^ 2) ^ j * Real.sqrt (∑ y ∈ mod9Set3 (m + 2) (cyc9Val ⟨(i.val + j) % 9, Nat.mod_lt _ (by decide)⟩), f y ^ 2) =
        ∑ r' : Fin 9, (q ^ 2) ^ ((r'.val + 9 - i.val) % 9) *
          Real.sqrt (∑ y ∈ mod9Set3 (m + 2) (cyc9Val r'), f y ^ 2) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (q ^ 2) ^ j *
        Real.sqrt (∑ y ∈ mod9Set3 (m + 2) (cyc9Val ⟨(i.val + j) % 9, Nat.mod_lt _ (by decide)⟩), f y ^ 2)) 9]
      refine Fintype.sum_bijective
        (fun j : Fin 9 => (⟨(i.val + j.val) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9)) ?_ _ _ ?_
      · exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
          have hv : (i.val + a.val) % 9 = (i.val + b.val) % 9 := congrArg Fin.val hab
          apply Fin.ext; have := a.isLt; have := b.isLt; have := i.isLt; omega, rfl⟩
      · intro j
        have hdiff : ((i.val + j.val) % 9 + 9 - i.val) % 9 = j.val := by
          have := j.isLt; have := i.isLt; omega
        rw [hdiff]
    have hcomb : (1 - q ^ 18) * Real.sqrt (∑ x ∈ Mi, U x ^ 2) ≤
        ∑ r' : Fin 9, (q ^ 2) ^ ((r'.val + 9 - i.val) % 9) *
          Real.sqrt (∑ y ∈ mod9Set3 (m + 2) (cyc9Val r'), f y ^ 2) := by
      rw [← hreindex]; linarith
    have hsub : ∑ r' : Fin 9, (q ^ 2) ^ ((r'.val + 9 - i.val) % 9) *
          Real.sqrt (∑ y ∈ mod9Set3 (m + 2) (cyc9Val r'), f y ^ 2) =
        (1 - q ^ 18) * ((3 * p) * (mod9UA v_min q i * X + mod9UB v_min q i * Y)) := by
      have hpt2 : ∀ r' : Fin 9,
          (q ^ 2) ^ ((r'.val + 9 - i.val) % 9) *
            Real.sqrt (∑ y ∈ mod9Set3 (m + 2) (cyc9Val r'), f y ^ 2) =
          (3 * p) * ((q ^ 2) ^ ((r'.val + 9 - i.val) % 9) * mod9A v_min q r' * X +
            (q ^ 2) ^ ((r'.val + 9 - i.val) % 9) * mod9B v_min q r' * Y) := by
        intro r'
        have hm' := mod9_stratum_norm_of_liftEP3 v_min p hp0 hp1 m hm r'
        dsimp only at hm'
        change Real.sqrt (∑ y ∈ mod9Set3 (m + 2) (cyc9Val r'), f y ^ 2) =
          (3 * p) * (mod9A v_min q r' * X + mod9B v_min q r' * Y) at hm'
        rw [hm']; ring
      rw [Finset.sum_congr rfl (fun r' _ => hpt2 r'), ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul]
      unfold mod9UA mod9UB
      have hne : 1 - q ^ 18 ≠ 0 := ne_of_gt h1q18_pos
      field_simp [hne]
    rw [hsub] at hcomb
    exact le_of_mul_le_mul_left hcomb h1q18_pos
  have hsumU_le : ∑ x : ZMod (3 ^ (m + 2)), U x ^ 2 ≤
      9 * p ^ 2 * ((∑ i : Fin 9, mod9UA v_min q i ^ 2) * X ^ 2 +
        2 * (∑ i : Fin 9, mod9UA v_min q i * mod9UB v_min q i) * X * Y +
        (∑ i : Fin 9, mod9UB v_min q i ^ 2) * Y ^ 2) := by
    rw [sum_zmod_eq_sum_mod9 (m + 2) (fun x => U x ^ 2)]
    have hsq_i : ∀ i : Fin 9,
        ∑ x ∈ mod9Set3 (m + 2) (cyc9Val i), U x ^ 2 ≤
          9 * p ^ 2 * (mod9UA v_min q i ^ 2 * X ^ 2 +
            2 * (mod9UA v_min q i * mod9UB v_min q i) * X * Y +
            mod9UB v_min q i ^ 2 * Y ^ 2) := by
      intro i
      have h1 := h9_bound i
      have hnn : 0 ≤ Real.sqrt (∑ x ∈ mod9Set3 (m + 2) (cyc9Val i), U x ^ 2) := Real.sqrt_nonneg _
      have h2 := mul_self_le_mul_self hnn h1
      rw [Real.mul_self_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h2
      linarith
    calc ∑ i : Fin 9, ∑ x ∈ mod9Set3 (m + 2) (cyc9Val i), U x ^ 2
        ≤ ∑ i : Fin 9, 9 * p ^ 2 * (mod9UA v_min q i ^ 2 * X ^ 2 +
            2 * (mod9UA v_min q i * mod9UB v_min q i) * X * Y +
            mod9UB v_min q i ^ 2 * Y ^ 2) := Finset.sum_le_sum (fun i _ => hsq_i i)
      _ = 9 * p ^ 2 * ((∑ i : Fin 9, mod9UA v_min q i ^ 2) * X ^ 2 +
            2 * (∑ i : Fin 9, mod9UA v_min q i * mod9UB v_min q i) * X * Y +
            (∑ i : Fin 9, mod9UB v_min q i ^ 2) * Y ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
          have h1 : ∑ i : Fin 9, mod9UA v_min q i ^ 2 * X ^ 2 =
              (∑ i : Fin 9, mod9UA v_min q i ^ 2) * X ^ 2 := by rw [Finset.sum_mul]
          have h2 : ∑ i : Fin 9, 2 * (mod9UA v_min q i * mod9UB v_min q i) * X * Y =
              2 * (∑ i : Fin 9, mod9UA v_min q i * mod9UB v_min q i) * X * Y := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          have h3 : ∑ i : Fin 9, mod9UB v_min q i ^ 2 * Y ^ 2 =
              (∑ i : Fin 9, mod9UB v_min q i ^ 2) * Y ^ 2 := by rw [Finset.sum_mul]
          rw [h1, h2, h3]
  have hsumUprev : ∑ x : ZMod (3 ^ (m + 1)), U_prev x ^ 2 = (1 + q ^ 4) * X ^ 2 + Y ^ 2 := by
    have hpart : ∀ g : ZMod (3 ^ (m + 1)) → ℝ,
        ∑ x : ZMod (3 ^ (m + 1)), g x =
          ∑ x ∈ stratumSet3 (m + 1) 0, g x + ∑ x ∈ stratumSet3 (m + 1) 1, g x +
            ∑ x ∈ stratumSet3 (m + 1) 2, g x := by
      intro g
      have hu : (Finset.univ : Finset (ZMod (3 ^ (m + 1)))) =
          (stratumSet3 (m + 1) 0 ∪ stratumSet3 (m + 1) 1) ∪ stratumSet3 (m + 1) 2 := by
        ext x; simp only [stratumSet3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro _; omega
        · intro _; trivial
      have hd01 : Disjoint (stratumSet3 (m + 1) 0) (stratumSet3 (m + 1) 1) := by
        rw [Finset.disjoint_left]; intro x h0 h1
        simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
      have hd012 : Disjoint (stratumSet3 (m + 1) 0 ∪ stratumSet3 (m + 1) 1) (stratumSet3 (m + 1) 2) := by
        rw [Finset.disjoint_left]; intro x h01 h2
        simp only [stratumSet3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2
        omega
      rw [hu, Finset.sum_union hd012, Finset.sum_union hd01]
    have hS0 := (stratum_norm_laws_p3 v_min p hp0 hp1 m hm).2.2
    rw [hpart (fun x => U_prev x ^ 2), hS0]
    dsimp only [X, Y]
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    ring
  have hquad := quad_form_two_by_two_le
    (3 * p ^ 2 * ∑ i : Fin 9, mod9UA v_min q i ^ 2)
    (3 * p ^ 2 * ∑ i : Fin 9, mod9UB v_min q i ^ 2)
    (3 * p ^ 2 * ∑ i : Fin 9, mod9UA v_min q i * mod9UB v_min q i)
    L (1 + q ^ 4) X Y hAA hdisc
  have hratio : ((3 : ℝ) ^ (m + 2))⁻¹ * ∑ x : ZMod (3 ^ (m + 2)), U x ^ 2 ≤
      L * (((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)), U_prev x ^ 2) := by
    rw [hsumUprev, pow_succ' (3 : ℝ) (m + 1), mul_inv]
    have h3m_pos : (0 : ℝ) < ((3 : ℝ) ^ (m + 1))⁻¹ := by positivity
    have hstep : (3 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (m + 2)), U x ^ 2 ≤ L * ((1 + q ^ 4) * X ^ 2 + Y ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt h3m_pos)
    linarith
  have hsh1 := shellL2P3_eq_resolventEnergyP3 v_min p hp0 hp1 (m + 1) (by omega)
  have hsh0 := shellL2P3_eq_resolventEnergyP3 v_min p hp0 hp1 m hm
  rw [hsh1, hsh0]
  unfold resolventEnergyP3
  have hfac_nn : 0 ≤ 3 * p ^ 2 * (1 + (1 - p) ^ 2) := by positivity
  have hgoal := mul_le_mul_of_nonneg_left hratio hfac_nn
  linarith

private lemma mod9_universal_gram_bound (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 2 ≤ k) (L : ℝ) :
    let q := 1 - p
    let AA := 3 * p ^ 2 * ∑ i : Fin 9, mod9UA v_min q i ^ 2
    let BB := 3 * p ^ 2 * ∑ i : Fin 9, mod9UB v_min q i ^ 2
    let AB := 3 * p ^ 2 * ∑ i : Fin 9, mod9UA v_min q i * mod9UB v_min q i
    AA < L * (1 + q ^ 4) →
    AB ^ 2 ≤ (L * (1 + q ^ 4) - AA) * (L - BB) →
    shellL2P3 v_min p (k + 1) ≤ L * shellL2P3 v_min p k := by
  cases k with
  | zero => omega
  | succ m => exact mod9_universal_gram_bound_succ v_min p hp0 hp1 m (by omega) L

private lemma mod9UA_eq_mod6 (v_min : ℕ) (q : ℝ) (i : Fin 9) :
    mod9UA v_min q i = mod9UA (v_min % 6) q i := by
  unfold mod9UA mod9A; simp only [Nat.mod_mod]

private lemma mod9UB_eq_mod6 (v_min : ℕ) (q : ℝ) (i : Fin 9) :
    mod9UB v_min q i = mod9UB (v_min % 6) q i := by
  unfold mod9UB mod9B; simp only [Nat.mod_mod]

private def sumFin9N (f : Fin 9 → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

private lemma sum_fin9_cast_real (f : Fin 9 → ℕ) :
    ((sumFin9N f : ℕ) : ℝ) = ∑ i : Fin 9, (f i : ℝ) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, sumFin9N, add_zero]
  push_cast
  change (f 0 : ℝ) + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8)))))))
  ring

private def mod9A8 (m : ℕ) (i : Fin 9) : ℕ :=
  let r := cyc9Val i
  if r % 3 = 0 then 0
  else
    let e := if (2 ^ (m % 6) * r) % 3 = 1 then m % 6 else m % 6 + 1
    let wt8 : ℕ := if (2 ^ (m % 6) * r) % 3 = 1 then 8 else 4
    let s := ((2 ^ e * r) % 9 - 1) / 3
    if s = 1 then wt8 else if s = 0 then wt8 / 4 else 0

private def mod9B8 (m : ℕ) (i : Fin 9) : ℕ :=
  let r := cyc9Val i
  if r % 3 = 0 then 0
  else
    let e := if (2 ^ (m % 6) * r) % 3 = 1 then m % 6 else m % 6 + 1
    let wt8 : ℕ := if (2 ^ (m % 6) * r) % 3 = 1 then 8 else 4
    let s := ((2 ^ e * r) % 9 - 1) / 3
    if s = 2 then wt8 else 0

private def mod9UAN (m : ℕ) (i : Fin 9) : ℕ :=
  sumFin9N (fun j => 4 ^ (8 - (j.val + 9 - i.val) % 9) * mod9A8 m j)

private def mod9UBN (m : ℕ) (i : Fin 9) : ℕ :=
  sumFin9N (fun j => 4 ^ (8 - (j.val + 9 - i.val) % 9) * mod9B8 m j)

private lemma mod9A8_cast (m : ℕ) (i : Fin 9) : (mod9A8 m i : ℝ) / 8 = mod9A m (1 / 2) i := by
  unfold mod9A8 mod9A; dsimp only; split_ifs <;> norm_num

private lemma mod9B8_cast (m : ℕ) (i : Fin 9) : (mod9B8 m i : ℝ) / 8 = mod9B m (1 / 2) i := by
  unfold mod9B8 mod9B; dsimp only; split_ifs <;> norm_num

private lemma mod9UAN_cast (m : ℕ) (i : Fin 9) : (mod9UAN m i : ℝ) / 524286 = mod9UA m (1 / 2) i := by
  unfold mod9UAN mod9UA
  rw [sum_fin9_cast_real]
  have hpt : ∀ j : Fin 9,
      ((4 ^ (8 - (j.val + 9 - i.val) % 9) * mod9A8 m j : ℕ) : ℝ) / 524286 =
        (1 - (1 / 2 : ℝ) ^ 18)⁻¹ * (((1 / 2 : ℝ) ^ 2) ^ ((j.val + 9 - i.val) % 9) * mod9A m (1 / 2) j) := by
    intro j
    rw [← mod9A8_cast m j]
    set d := (j.val + 9 - i.val) % 9
    have hd : d ≤ 8 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h4pow : (4 : ℝ) ^ (8 - d) * (4 : ℝ) ^ d = 65536 := by
      rw [← pow_add, Nat.sub_add_cancel hd]; norm_num
    have h4ne : (4 : ℝ) ^ d ≠ 0 := by positivity
    push_cast
    have hinv : ((1 / 2 : ℝ) ^ 2) ^ d = ((4 : ℝ) ^ d)⁻¹ := by
      rw [show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow]
    rw [hinv]
    field_simp [h4ne]
    linear_combination (mod9A8 m j : ℝ) * 2097144 * h4pow
  rw [Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => hpt j)

private lemma mod9UBN_cast (m : ℕ) (i : Fin 9) : (mod9UBN m i : ℝ) / 524286 = mod9UB m (1 / 2) i := by
  unfold mod9UBN mod9UB
  rw [sum_fin9_cast_real]
  have hpt : ∀ j : Fin 9,
      ((4 ^ (8 - (j.val + 9 - i.val) % 9) * mod9B8 m j : ℕ) : ℝ) / 524286 =
        (1 - (1 / 2 : ℝ) ^ 18)⁻¹ * (((1 / 2 : ℝ) ^ 2) ^ ((j.val + 9 - i.val) % 9) * mod9B m (1 / 2) j) := by
    intro j
    rw [← mod9B8_cast m j]
    set d := (j.val + 9 - i.val) % 9
    have hd : d ≤ 8 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h4pow : (4 : ℝ) ^ (8 - d) * (4 : ℝ) ^ d = 65536 := by
      rw [← pow_add, Nat.sub_add_cancel hd]; norm_num
    have h4ne : (4 : ℝ) ^ d ≠ 0 := by positivity
    push_cast
    have hinv : ((1 / 2 : ℝ) ^ 2) ^ d = ((4 : ℝ) ^ d)⁻¹ := by
      rw [show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow]
    rw [hinv]
    field_simp [h4ne]
    linear_combination (mod9B8 m j : ℝ) * 2097144 * h4pow
  rw [Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => hpt j)

private lemma mod9_half_cert_vm (m : ℕ) (L : ℝ) (hm : m < 6)
    (h1 : m = 0 → L = 158 / 125) (h2 : m = 1 → L = 609 / 500)
    (h3 : m = 2 → L = 251 / 200) (h4 : m = 3 → L = 158 / 125)
    (h5 : m = 4 → L = 609 / 500) (h6 : m = 5 → L = 251 / 200) :
    3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UA m (1 / 2) i ^ 2 < L * (1 + (1 / 2 : ℝ) ^ 4) ∧
    (3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UA m (1 / 2) i * mod9UB m (1 / 2) i) ^ 2 ≤
      (L * (1 + (1 / 2 : ℝ) ^ 4) - 3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UA m (1 / 2) i ^ 2) *
      (L - 3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UB m (1 / 2) i ^ 2) := by
  have hcast : ∀ (m num den : ℕ), 0 < den →
      12 * den * sumFin9N (fun i => mod9UAN m i ^ 2) < 17 * num * 524286 ^ 2 →
      3 * den * sumFin9N (fun i => mod9UBN m i ^ 2) ≤ 4 * num * 524286 ^ 2 →
      36 * den ^ 2 * (sumFin9N (fun i => mod9UAN m i * mod9UBN m i)) ^ 2 ≤
        (17 * num * 524286 ^ 2 - 12 * den * sumFin9N (fun i => mod9UAN m i ^ 2)) *
        (4 * num * 524286 ^ 2 - 3 * den * sumFin9N (fun i => mod9UBN m i ^ 2)) →
      3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UA m (1 / 2) i ^ 2 <
        ((num : ℝ) / den) * (1 + (1 / 2 : ℝ) ^ 4) ∧
      (3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UA m (1 / 2) i * mod9UB m (1 / 2) i) ^ 2 ≤
        (((num : ℝ) / den) * (1 + (1 / 2 : ℝ) ^ 4) -
          3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UA m (1 / 2) i ^ 2) *
        (((num : ℝ) / den) -
          3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UB m (1 / 2) i ^ 2) := by
    intro m num den hden hlt hleB hdisc
    have hSA : ∑ i : Fin 9, mod9UA m (1 / 2) i ^ 2 =
        ((sumFin9N (fun i => mod9UAN m i ^ 2) : ℕ) : ℝ) / 524286 ^ 2 := by
      rw [sum_fin9_cast_real, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mod9UAN_cast m i, div_pow]; push_cast; rfl
    have hSB : ∑ i : Fin 9, mod9UB m (1 / 2) i ^ 2 =
        ((sumFin9N (fun i => mod9UBN m i ^ 2) : ℕ) : ℝ) / 524286 ^ 2 := by
      rw [sum_fin9_cast_real, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mod9UBN_cast m i, div_pow]; push_cast; rfl
    have hSAB : ∑ i : Fin 9, mod9UA m (1 / 2) i * mod9UB m (1 / 2) i =
        ((sumFin9N (fun i => mod9UAN m i * mod9UBN m i) : ℕ) : ℝ) / 524286 ^ 2 := by
      rw [sum_fin9_cast_real, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mod9UAN_cast m i, ← mod9UBN_cast m i]; push_cast; ring
    rw [hSA, hSB, hSAB]
    have hden_pos : (0 : ℝ) < den := Nat.cast_pos.mpr hden
    have hden_ne : (den : ℝ) ≠ 0 := ne_of_gt hden_pos
    have hltR : (12 : ℝ) * den * ((sumFin9N (fun i => mod9UAN m i ^ 2) : ℕ) : ℝ) <
        17 * num * (524286 : ℝ) ^ 2 := by exact_mod_cast hlt
    have hdiscR : (36 : ℝ) * (den : ℝ) ^ 2 *
          (((sumFin9N (fun i => mod9UAN m i * mod9UBN m i) : ℕ) : ℝ)) ^ 2 ≤
        (17 * (num : ℝ) * (524286 : ℝ) ^ 2 -
          12 * den * ((sumFin9N (fun i => mod9UAN m i ^ 2) : ℕ) : ℝ)) *
        (4 * (num : ℝ) * (524286 : ℝ) ^ 2 -
          3 * den * ((sumFin9N (fun i => mod9UBN m i ^ 2) : ℕ) : ℝ)) := by
      have hcast_d : (((36 * den ^ 2 * (sumFin9N (fun i => mod9UAN m i * mod9UBN m i)) ^ 2 : ℕ) : ℝ)) ≤
          ((((17 * num * 524286 ^ 2 - 12 * den * sumFin9N (fun i => mod9UAN m i ^ 2)) *
            (4 * num * 524286 ^ 2 - 3 * den * sumFin9N (fun i => mod9UBN m i ^ 2)) : ℕ) : ℝ)) :=
        Nat.cast_le.mpr hdisc
      simp only [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt), Nat.cast_sub hleB, Nat.cast_pow,
        Nat.cast_ofNat] at hcast_d
      exact hcast_d
    constructor
    · have hsc : 0 < (16 * (den : ℝ) * (524286 : ℝ) ^ 2)⁻¹ := by positivity
      have hmul := mul_lt_mul_of_pos_right hltR hsc
      have hL : (12 : ℝ) * den * ((sumFin9N (fun i => mod9UAN m i ^ 2) : ℕ) : ℝ) *
            (16 * den * (524286 : ℝ) ^ 2)⁻¹ =
          3 * (1 / 2 : ℝ) ^ 2 * (((sumFin9N (fun i => mod9UAN m i ^ 2) : ℕ) : ℝ) / 524286 ^ 2) := by
        field_simp [hden_ne]; ring
      have hR : 17 * (num : ℝ) * (524286 : ℝ) ^ 2 * (16 * den * (524286 : ℝ) ^ 2)⁻¹ =
          ((num : ℝ) / den) * (1 + (1 / 2 : ℝ) ^ 4) := by
        field_simp [hden_ne]; ring
      linarith
    · have hsc : 0 ≤ (64 * (den : ℝ) ^ 2 * (524286 : ℝ) ^ 4)⁻¹ := by positivity
      have hmul := mul_le_mul_of_nonneg_right hdiscR hsc
      have hL : (36 : ℝ) * (den : ℝ) ^ 2 *
            (((sumFin9N (fun i => mod9UAN m i * mod9UBN m i) : ℕ) : ℝ)) ^ 2 *
            (64 * (den : ℝ) ^ 2 * (524286 : ℝ) ^ 4)⁻¹ =
          (3 * (1 / 2 : ℝ) ^ 2 *
            (((sumFin9N (fun i => mod9UAN m i * mod9UBN m i) : ℕ) : ℝ) / 524286 ^ 2)) ^ 2 := by
        field_simp [hden_ne]; ring
      have hR : (17 * (num : ℝ) * (524286 : ℝ) ^ 2 -
            12 * den * ((sumFin9N (fun i => mod9UAN m i ^ 2) : ℕ) : ℝ)) *
          (4 * (num : ℝ) * (524286 : ℝ) ^ 2 -
            3 * den * ((sumFin9N (fun i => mod9UBN m i ^ 2) : ℕ) : ℝ)) *
          (64 * (den : ℝ) ^ 2 * (524286 : ℝ) ^ 4)⁻¹ =
          (((num : ℝ) / den) * (1 + (1 / 2 : ℝ) ^ 4) -
            3 * (1 / 2 : ℝ) ^ 2 * (((sumFin9N (fun i => mod9UAN m i ^ 2) : ℕ) : ℝ) / 524286 ^ 2)) *
          (((num : ℝ) / den) -
            3 * (1 / 2 : ℝ) ^ 2 * (((sumFin9N (fun i => mod9UBN m i ^ 2) : ℕ) : ℝ) / 524286 ^ 2)) := by
        field_simp [hden_ne]; ring
      linarith
  interval_cases m
  · rw [h1 rfl]; simpa only [Nat.cast_ofNat] using hcast 0 158 125 (by decide) (by decide) (by decide) (by decide)
  · rw [h2 rfl]; simpa only [Nat.cast_ofNat] using hcast 1 609 500 (by decide) (by decide) (by decide) (by decide)
  · rw [h3 rfl]; simpa only [Nat.cast_ofNat] using hcast 2 251 200 (by decide) (by decide) (by decide) (by decide)
  · rw [h4 rfl]; simpa only [Nat.cast_ofNat] using hcast 3 158 125 (by decide) (by decide) (by decide) (by decide)
  · rw [h5 rfl]; simpa only [Nat.cast_ofNat] using hcast 4 609 500 (by decide) (by decide) (by decide) (by decide)
  · rw [h6 rfl]; simpa only [Nat.cast_ofNat] using hcast 5 251 200 (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 2.1 (Correlation-Parameterized `3`-Step Bloch Signed-Cancellation Contraction Criterion
& Unconditional `mod 9` Dead-Zone `9`-Cycle Sharpening of Wave 27's `(7/9, 9/7)`)**:
1. **Exact Correlation-Parameterized `3`-Step Bloch Energy Law (`∀ v_min` odd, `p ∈ (0, 1)`, `k ≥ 1`)**:
   With `q = 1 - p`, if the two `3`-step Bloch stratum correlations obey
   `∑_{S_1} f(x) f(T_4 x) ≤ c ‖f|_{S_1}‖ ‖f|_{S_2}‖` and
   `∑_{S_2} f(x) f(T_4^2 x) ≤ c ‖f|_{S_1}‖ ‖f|_{S_2}‖`, then:
   - `shellL2P3 v_min p (k + 1) ≤ (3 (1 - q)^2 / (1 - q^6)^2) * ((1 + q^4)(q^2 + 2 c q^3 + q^4) + (1 + 2 c q^5 + q^{10})) * shellL2P3 v_min p k`;
   - **Nonpositive-Correlation (`c ≤ 0`) Contraction Corollary**:
     `shellL2P3 v_min p (k + 1) ≤ (3 (1 - q) / (1 + q)) * ((1 + q^6) / (1 - q^6)) * shellL2P3 v_min p k`,
     with strict contraction **`(3 (1 - q) / (1 + q)) * ((1 + q^6) / (1 - q^6)) < 1`** for ALL
     `p ∈ (0, 48/100]` (`q ∈ [52/100, 1)`)!
2. **Universal All-`v_min`, All-`p ∈ (0, 1)`, All-`k ≥ 2` `mod 9` Dead-Zone `9 × 9` Gram Ceiling**:
   `mod9_universal_gram_bound`;
3. **UNCONDITIONAL `γ = 1` (`p = q = 1/2`) `mod 9` Dead-Zone Sharpening (`∀ k ≥ 2`, Strictly Beating Wave 27's `9/7 = 1.28571` Everywhere!)**:
   - **TRUE Collatz (`v_min % 3 = 1`, including `v_min = 1`)**:
     * `shellL2P3 v_min (1/2) (k + 1) ≤ (609 / 500) * shellL2P3 v_min (1/2) k` (`1.218`, cutting `23.7%` of excess above `1`!),
     * `waveletCrossCovP3 v_min (1/2) k ≤ (981 / 2000) * shellL2P3 v_min (1/2) k` (`0.4905 < 1/2`, beating `9/14 = 0.6429`!),
     * `unitActCrossCovP3 (1/2) k ≤ (327 / 1000) * unitShellL2P3 (1/2) k` (`< 1/3`, beating `3/7`!);
   - **SHIFT (`v_min % 3 = 2`, including `v_min = 2`)**:
     `shellL2P3 v_min (1/2) (k + 1) ≤ (251 / 200) * shellL2P3 v_min (1/2) k` (`1.255 < 9/7`);
   - **UNIVERSAL ALL `v_min : ℕ` (`∀ v_min, ∀ k ≥ 2`)**:
     `shellL2P3 v_min (1/2) (k + 1) ≤ (158 / 125) * shellL2P3 v_min (1/2) k` (`1.264 < 9/7`)! -/
theorem exact_mod_nine_dead_zone_sharpening_and_bloch_correlation_law :
    (∀ (v_min : ℕ), v_min % 2 = 1 → ∀ (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      let q := 1 - p
      let f := deltaYP3 v_min p k
      let S1 := stratumSet3 (k + 1) 1
      let S2 := stratumSet3 (k + 1) 2
      ∀ c : ℝ,
        ∑ x ∈ S1, f x * f (t4Map3 (k + 1) x) ≤
          c * Real.sqrt (∑ x ∈ S1, f x ^ 2) * Real.sqrt (∑ x ∈ S2, f x ^ 2) →
        ∑ x ∈ S2, f x * f (t4Iter3 (k + 1) 2 x) ≤
          c * Real.sqrt (∑ x ∈ S1, f x ^ 2) * Real.sqrt (∑ x ∈ S2, f x ^ 2) →
        shellL2P3 v_min p (k + 1) ≤
          (3 * (1 - q) ^ 2 / (1 - q ^ 6) ^ 2) *
            ((1 + q ^ 4) * (q ^ 2 + 2 * c * q ^ 3 + q ^ 4) + (1 + 2 * c * q ^ 5 + q ^ 10)) *
            shellL2P3 v_min p k) ∧
    (∀ (p : ℝ), 0 < p → p ≤ 48 / 100 →
      let q := 1 - p
      (3 * (1 - q) ^ 2 / (1 - q ^ 6) ^ 2) *
        ((1 + q ^ 4) * (q ^ 2 + q ^ 4) + (1 + q ^ 10)) =
        (3 * (1 - q) / (1 + q)) * ((1 + q ^ 6) / (1 - q ^ 6)) ∧
      (3 * (1 - q) / (1 + q)) * ((1 + q ^ 6) / (1 - q ^ 6)) < 1) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 2 ≤ k → ∀ (L : ℝ),
      let q := 1 - p
      let AA := 3 * p ^ 2 * ∑ i : Fin 9, mod9UA v_min q i ^ 2
      let BB := 3 * p ^ 2 * ∑ i : Fin 9, mod9UB v_min q i ^ 2
      let AB := 3 * p ^ 2 * ∑ i : Fin 9, mod9UA v_min q i * mod9UB v_min q i
      AA < L * (1 + q ^ 4) →
      AB ^ 2 ≤ (L * (1 + q ^ 4) - AA) * (L - BB) →
      shellL2P3 v_min p (k + 1) ≤ L * shellL2P3 v_min p k) ∧
    (∀ (v_min k : ℕ), 2 ≤ k →
      (v_min % 3 = 1 →
        shellL2P3 v_min (1 / 2) (k + 1) ≤ (609 / 500 : ℝ) * shellL2P3 v_min (1 / 2) k ∧
        waveletCrossCovP3 v_min (1 / 2) k ≤ (981 / 2000 : ℝ) * shellL2P3 v_min (1 / 2) k) ∧
      (v_min % 3 = 2 →
        shellL2P3 v_min (1 / 2) (k + 1) ≤ (251 / 200 : ℝ) * shellL2P3 v_min (1 / 2) k) ∧
      shellL2P3 v_min (1 / 2) (k + 1) ≤ (158 / 125 : ℝ) * shellL2P3 v_min (1 / 2) k) ∧
    (∀ k : ℕ, 2 ≤ k →
      unitActCrossCovP3 (1 / 2) k ≤ (327 / 1000 : ℝ) * unitShellL2P3 (1 / 2) k) := by
  refine ⟨?_, ?_, mod9_universal_gram_bound, ?_, ?_⟩
  · -- Part 1: Correlation-parameterized 3-step Bloch energy law
    intro v_min hodd p hp0 hp1 k hk
    dsimp only
    intro c hc1 hc2
    set q := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    have h1q6_pos : 0 < 1 - q ^ 6 := by
      have : q ^ 6 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
      linarith
    set U := deltaUP3 v_min p k
    set f := deltaYP3 v_min p k
    set S1 := stratumSet3 (k + 1) 1
    set S2 := stratumSet3 (k + 1) 2
    set S0 := stratumSet3 (k + 1) 0
    have hbloch := (exact_t4_full_cycle_lte_fiber_shift_and_unit_doubling_transitivity.2.2.2.1
      q hq0 hq1 k f).1 (deltaYP3_zero_on_mul3 v_min p k hk)
    have him12 : S1.image (t4Map3 (k + 1)) = S2 := by
      ext y; simp only [S1, S2, stratumSet3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx1, rfl⟩; rw [t4Map3_mod3 (k + 1) (by omega) x, Nat.add_mod, hx1]
      · intro hy2
        rcases (t4Map3_bijective (k + 1)).2 y with ⟨x, hx⟩
        refine ⟨x, ?_, hx⟩
        have hm := t4Map3_mod3 (k + 1) (by omega) x; rw [hx, hy2] at hm; omega
    have him21 : S2.image (t4Iter3 (k + 1) 2) = S1 := by
      ext y; simp only [S1, S2, stratumSet3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx2, rfl⟩
        change (t4Map3 (k + 1) (t4Map3 (k + 1) x)).val % 3 = 1
        rw [t4Map3_mod3 (k + 1) (by omega), Nat.add_mod, t4Map3_mod3 (k + 1) (by omega),
          Nat.add_mod x.val 1 3, hx2]
      · intro hy1
        rcases (t4Iter3_bijective (k + 1) 2).2 y with ⟨x, hx⟩
        refine ⟨x, ?_, hx⟩
        have hm : (t4Iter3 (k + 1) 2 x).val % 3 = (x.val + 2) % 3 := by
          change (t4Map3 (k + 1) (t4Map3 (k + 1) x)).val % 3 = _
          rw [t4Map3_mod3 (k + 1) (by omega), Nat.add_mod, t4Map3_mod3 (k + 1) (by omega),
            Nat.add_mod x.val 1 3]; omega
        rw [hx, hy1] at hm; omega
    have him3_self : ∀ r : ℕ, r < 3 → (stratumSet3 (k + 1) r).image (t4Iter3 (k + 1) 3) =
        stratumSet3 (k + 1) r := by
      intro r hr
      have hm3 : ∀ x : ZMod (3 ^ (k + 1)), (t4Iter3 (k + 1) 3 x).val % 3 = x.val % 3 := by
        intro x
        have hstep := t4Map3_mod3 (k + 1) (by omega)
        have h1 := hstep x
        have h2 := hstep (t4Map3 (k + 1) x)
        have h3 := hstep (t4Map3 (k + 1) (t4Map3 (k + 1) x))
        change (t4Map3 (k + 1) (t4Map3 (k + 1) (t4Map3 (k + 1) x))).val % 3 = x.val % 3
        omega
      ext y; simp only [stratumSet3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hxr, rfl⟩; rw [hm3, hxr]
      · intro hyr
        rcases (t4Iter3_bijective (k + 1) 3).2 y with ⟨x, hx⟩
        refine ⟨x, ?_, hx⟩; have := hm3 x; rw [hx, hyr] at this; omega
    have hstr := stratum_norm_laws_p3 v_min p hp0 hp1 k hk
    have hF1_sq : ∑ x ∈ S1, f x ^ 2 = q ^ 2 * ∑ x ∈ S2, f x ^ 2 := hstr.1 hodd
    have hF1_rt : Real.sqrt (∑ x ∈ S1, f x ^ 2) = q * Real.sqrt (∑ x ∈ S2, f x ^ 2) := by
      rw [hF1_sq, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq (le_of_lt hq0)]
    set F2sq := ∑ x ∈ S2, f x ^ 2
    have hF2_nn : 0 ≤ F2sq := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    -- Bound (1 - q^6)^2 * ∑_{S1} U^2
    have hU1_bd : (1 - q ^ 6) ^ 2 * ∑ x ∈ S1, U x ^ 2 ≤
        (q ^ 2 + 2 * c * q ^ 3 + q ^ 4) * F2sq := by
      have htri := l2_norm_sub_ge S1 U (fun x => U (t4Iter3 (k + 1) 3 x)) (q ^ 6) (by positivity)
      have hsum3 : ∑ x ∈ S1, U (t4Iter3 (k + 1) 3 x) ^ 2 = ∑ x ∈ S1, U x ^ 2 := by
        dsimp only [S1]
        conv_rhs => rw [← him3_self 1 (by decide)]
        rw [Finset.sum_image (fun a _ b _ h => (t4Iter3_bijective (k + 1) 3).1 h)]
      have hpt : ∀ x ∈ S1, (U x - q ^ 6 * U (t4Iter3 (k + 1) 3 x)) ^ 2 =
          (f x + q ^ 2 * f (t4Map3 (k + 1) x)) ^ 2 := fun x hx => by
        have h := hbloch.2.1 x hx
        change U x - q ^ 6 * U (t4Iter3 (k + 1) 3 x) = f x + q ^ 2 * f (t4Map3 (k + 1) x) at h
        rw [h]
      rw [hsum3, Finset.sum_congr rfl hpt] at htri
      have hle : (1 - q ^ 6) * Real.sqrt (∑ x ∈ S1, U x ^ 2) ≤
          Real.sqrt (∑ x ∈ S1, (f x + q ^ 2 * f (t4Map3 (k + 1) x)) ^ 2) := by linarith
      have hsq := mul_self_le_mul_self (mul_nonneg (le_of_lt h1q6_pos) (Real.sqrt_nonneg _)) hle
      rw [Real.mul_self_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsq
      have hLHS : (1 - q ^ 6) * Real.sqrt (∑ x ∈ S1, U x ^ 2) *
          ((1 - q ^ 6) * Real.sqrt (∑ x ∈ S1, U x ^ 2)) =
          (1 - q ^ 6) ^ 2 * ∑ x ∈ S1, U x ^ 2 := by
        calc _ = (1 - q ^ 6) ^ 2 * (Real.sqrt (∑ x ∈ S1, U x ^ 2) ^ 2) := by ring
          _ = (1 - q ^ 6) ^ 2 * ∑ x ∈ S1, U x ^ 2 := by
              rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      rw [hLHS] at hsq
      have hexp : ∑ x ∈ S1, (f x + q ^ 2 * f (t4Map3 (k + 1) x)) ^ 2 =
          ∑ x ∈ S1, f x ^ 2 + 2 * q ^ 2 * ∑ x ∈ S1, f x * f (t4Map3 (k + 1) x) +
            q ^ 4 * ∑ x ∈ S1, f (t4Map3 (k + 1) x) ^ 2 := by
        have h1 : ∀ x ∈ S1, (f x + q ^ 2 * f (t4Map3 (k + 1) x)) ^ 2 =
            f x ^ 2 + 2 * q ^ 2 * (f x * f (t4Map3 (k + 1) x)) + q ^ 4 * f (t4Map3 (k + 1) x) ^ 2 :=
          fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      have him_sum : ∑ x ∈ S1, f (t4Map3 (k + 1) x) ^ 2 = F2sq := by
        dsimp only [F2sq]
        rw [← him12, Finset.sum_image (fun a _ b _ h => (t4Map3_bijective (k + 1)).1 h)]
      rw [hexp, him_sum, hF1_sq] at hsq
      have hc1' : ∑ x ∈ S1, f x * f (t4Map3 (k + 1) x) ≤ c * q * F2sq := by
        change ∑ x ∈ S1, f x * f (t4Map3 (k + 1) x) ≤
          c * Real.sqrt (∑ x ∈ S1, f x ^ 2) * Real.sqrt F2sq at hc1
        rw [hF1_rt] at hc1
        calc ∑ x ∈ S1, f x * f (t4Map3 (k + 1) x)
            ≤ c * (q * Real.sqrt F2sq) * Real.sqrt F2sq := hc1
          _ = c * q * (Real.sqrt F2sq ^ 2) := by ring
          _ = c * q * F2sq := by rw [Real.sq_sqrt hF2_nn]
      have hmul_c1 := mul_le_mul_of_nonneg_left hc1' (by positivity : 0 ≤ 2 * q ^ 2)
      linarith
    -- Bound (1 - q^6)^2 * ∑_{S2} U^2
    have hU2_bd : (1 - q ^ 6) ^ 2 * ∑ x ∈ S2, U x ^ 2 ≤
        (1 + 2 * c * q ^ 5 + q ^ 10) * F2sq := by
      have htri := l2_norm_sub_ge S2 U (fun x => U (t4Iter3 (k + 1) 3 x)) (q ^ 6) (by positivity)
      have hsum3 : ∑ x ∈ S2, U (t4Iter3 (k + 1) 3 x) ^ 2 = ∑ x ∈ S2, U x ^ 2 := by
        dsimp only [S2]
        conv_rhs => rw [← him3_self 2 (by decide)]
        rw [Finset.sum_image (fun a _ b _ h => (t4Iter3_bijective (k + 1) 3).1 h)]
      have hpt : ∀ x ∈ S2, (U x - q ^ 6 * U (t4Iter3 (k + 1) 3 x)) ^ 2 =
          (f x + q ^ 4 * f (t4Iter3 (k + 1) 2 x)) ^ 2 := fun x hx => by
        have h := hbloch.2.2 x hx
        change U x - q ^ 6 * U (t4Iter3 (k + 1) 3 x) = f x + q ^ 4 * f (t4Iter3 (k + 1) 2 x) at h
        rw [h]
      rw [hsum3, Finset.sum_congr rfl hpt] at htri
      have hle : (1 - q ^ 6) * Real.sqrt (∑ x ∈ S2, U x ^ 2) ≤
          Real.sqrt (∑ x ∈ S2, (f x + q ^ 4 * f (t4Iter3 (k + 1) 2 x)) ^ 2) := by linarith
      have hsq := mul_self_le_mul_self (mul_nonneg (le_of_lt h1q6_pos) (Real.sqrt_nonneg _)) hle
      rw [Real.mul_self_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsq
      have hLHS : (1 - q ^ 6) * Real.sqrt (∑ x ∈ S2, U x ^ 2) *
          ((1 - q ^ 6) * Real.sqrt (∑ x ∈ S2, U x ^ 2)) =
          (1 - q ^ 6) ^ 2 * ∑ x ∈ S2, U x ^ 2 := by
        calc _ = (1 - q ^ 6) ^ 2 * (Real.sqrt (∑ x ∈ S2, U x ^ 2) ^ 2) := by ring
          _ = (1 - q ^ 6) ^ 2 * ∑ x ∈ S2, U x ^ 2 := by
              rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      rw [hLHS] at hsq
      have hexp : ∑ x ∈ S2, (f x + q ^ 4 * f (t4Iter3 (k + 1) 2 x)) ^ 2 =
          F2sq + 2 * q ^ 4 * ∑ x ∈ S2, f x * f (t4Iter3 (k + 1) 2 x) +
            q ^ 8 * ∑ x ∈ S2, f (t4Iter3 (k + 1) 2 x) ^ 2 := by
        have h1 : ∀ x ∈ S2, (f x + q ^ 4 * f (t4Iter3 (k + 1) 2 x)) ^ 2 =
            f x ^ 2 + 2 * q ^ 4 * (f x * f (t4Iter3 (k + 1) 2 x)) +
              q ^ 8 * f (t4Iter3 (k + 1) 2 x) ^ 2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      have him_sum : ∑ x ∈ S2, f (t4Iter3 (k + 1) 2 x) ^ 2 = q ^ 2 * F2sq := by
        rw [← hF1_sq, ← him21, Finset.sum_image (fun a _ b _ h => (t4Iter3_bijective (k + 1) 2).1 h)]
      rw [hexp, him_sum] at hsq
      have hc2' : ∑ x ∈ S2, f x * f (t4Iter3 (k + 1) 2 x) ≤ c * q * F2sq := by
        change ∑ x ∈ S2, f x * f (t4Iter3 (k + 1) 2 x) ≤
          c * Real.sqrt (∑ x ∈ S1, f x ^ 2) * Real.sqrt F2sq at hc2
        rw [hF1_rt] at hc2
        calc ∑ x ∈ S2, f x * f (t4Iter3 (k + 1) 2 x)
            ≤ c * (q * Real.sqrt F2sq) * Real.sqrt F2sq := hc2
          _ = c * q * (Real.sqrt F2sq ^ 2) := by ring
          _ = c * q * F2sq := by rw [Real.sq_sqrt hF2_nn]
      have hmul_c2 := mul_le_mul_of_nonneg_left hc2' (by positivity : 0 ≤ 2 * q ^ 4)
      linarith
    -- Combine on S0 ∪ S1 ∪ S2
    have hpart : ∀ g : ZMod (3 ^ (k + 1)) → ℝ,
        ∑ x : ZMod (3 ^ (k + 1)), g x = ∑ x ∈ S0, g x + ∑ x ∈ S1, g x + ∑ x ∈ S2, g x := by
      intro g
      have hu : (Finset.univ : Finset (ZMod (3 ^ (k + 1)))) = (S0 ∪ S1) ∪ S2 := by
        ext x; simp only [S0, S1, S2, stratumSet3, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro _; omega
        · intro _; trivial
      have hd01 : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro x h0 h1
        simp only [S0, S1, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
      have hd012 : Disjoint (S0 ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro x h01 h2
        simp only [S0, S1, S2, stratumSet3, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and] at h01 h2; omega
      rw [hu, Finset.sum_union hd012, Finset.sum_union hd01]
    have hU_tot : ∑ x : ZMod (3 ^ (k + 1)), U x ^ 2 =
        (1 + q ^ 4) * ∑ x ∈ S1, U x ^ 2 + ∑ x ∈ S2, U x ^ 2 := by
      rw [hpart (fun x => U x ^ 2), hstr.2.2]; dsimp only [q]; ring
    have hf0_sum : ∑ x ∈ S0, f x ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      dsimp only [f]
      rw [deltaYP3_zero_on_mul3 v_min p k hk x (Finset.mem_filter.mp hx).2]; ring
    have hf_tot : ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2 = (1 + q ^ 2) * F2sq := by
      rw [hpart (fun x => f x ^ 2), hf0_sum, hF1_sq]; ring
    have hcomb : (1 - q ^ 6) ^ 2 * ∑ x : ZMod (3 ^ (k + 1)), U x ^ 2 ≤
        ((1 + q ^ 4) * (q ^ 2 + 2 * c * q ^ 3 + q ^ 4) + (1 + 2 * c * q ^ 5 + q ^ 10)) * F2sq := by
      rw [hU_tot]
      have h1 := mul_le_mul_of_nonneg_left hU1_bd (by positivity : 0 ≤ 1 + q ^ 4)
      linarith
    rw [shellL2P3_eq_resolventEnergyP3 v_min p hp0 hp1 k hk]
    unfold resolventEnergyP3 shellL2P3
    change 3 * p ^ 2 * (1 + (1 - p) ^ 2) * (((3 : ℝ) ^ (k + 1))⁻¹ * ∑ x, U x ^ 2) ≤
      (3 * (1 - q) ^ 2 / (1 - q ^ 6) ^ 2) *
        ((1 + q ^ 4) * (q ^ 2 + 2 * c * q ^ 3 + q ^ 4) + (1 + 2 * c * q ^ 5 + q ^ 10)) *
        (((3 : ℝ) ^ (k + 1))⁻¹ * ∑ x, f x ^ 2)
    rw [hf_tot]
    have hp_eq : p = 1 - q := by dsimp only [q]; ring
    have h1p_eq : 1 - p = q := rfl
    rw [h1p_eq]
    have hfac_nn : 0 ≤ 3 * (1 - q) ^ 2 * (1 + q ^ 2) * ((3 : ℝ) ^ (k + 1))⁻¹ * ((1 - q ^ 6) ^ 2)⁻¹ := by
      positivity
    have hstep := mul_le_mul_of_nonneg_left hcomb hfac_nn
    have hne : (1 - q ^ 6) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h1q6_pos)
    have hL : 3 * (1 - q) ^ 2 * (1 + q ^ 2) * ((3 : ℝ) ^ (k + 1))⁻¹ * ((1 - q ^ 6) ^ 2)⁻¹ *
          ((1 - q ^ 6) ^ 2 * ∑ x, U x ^ 2) =
        3 * p ^ 2 * (1 + q ^ 2) * (((3 : ℝ) ^ (k + 1))⁻¹ * ∑ x, U x ^ 2) := by
      rw [hp_eq]; field_simp [hne]
    have hR : 3 * (1 - q) ^ 2 * (1 + q ^ 2) * ((3 : ℝ) ^ (k + 1))⁻¹ * ((1 - q ^ 6) ^ 2)⁻¹ *
          (((1 + q ^ 4) * (q ^ 2 + 2 * c * q ^ 3 + q ^ 4) + (1 + 2 * c * q ^ 5 + q ^ 10)) * F2sq) =
        (3 * (1 - q) ^ 2 / (1 - q ^ 6) ^ 2) *
          ((1 + q ^ 4) * (q ^ 2 + 2 * c * q ^ 3 + q ^ 4) + (1 + 2 * c * q ^ 5 + q ^ 10)) *
          (((3 : ℝ) ^ (k + 1))⁻¹ * ((1 + q ^ 2) * F2sq)) := by
      field_simp [hne]
    linarith
  · -- Part 2: c = 0 closed-form collapse & strict < 1 contraction for p <= 48/100
    intro p hp0 hp48
    dsimp only
    set q := 1 - p
    have hq_ge : (52 / 100 : ℝ) ≤ q := by dsimp only [q]; linarith
    have hq_lt : q < 1 := by dsimp only [q]; linarith
    have hq_pos : 0 < q := by linarith
    have h1pq_pos : 0 < 1 + q := by linarith
    have h1q6_pos : 0 < 1 - q ^ 6 := by
      have : q ^ 6 < 1 := pow_lt_one₀ (le_of_lt hq_pos) hq_lt (by decide)
      linarith
    have h1pq_ne : 1 + q ≠ 0 := ne_of_gt h1pq_pos
    have h1q6_ne : 1 - q ^ 6 ≠ 0 := ne_of_gt h1q6_pos
    constructor
    · field_simp [h1pq_ne, h1q6_ne]; ring
    · rw [← mul_div_mul_comm, div_lt_one (mul_pos h1pq_pos h1q6_pos)]
      have hfac : (1 + q) * (1 - q ^ 6) - 3 * (1 - q) * (1 + q ^ 6) =
          2 * (1 - q) * (q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 * (1 - q) - 1) := by ring
      have hq2 : (52 / 100 : ℝ) ^ 2 ≤ q ^ 2 := by nlinarith
      have hq3 : (52 / 100 : ℝ) ^ 3 ≤ q ^ 3 := by nlinarith
      have hq4 : (52 / 100 : ℝ) ^ 4 ≤ q ^ 4 := by nlinarith
      have hq5_pos : 0 < q ^ 5 * (1 - q) := mul_pos (pow_pos hq_pos 5) (by linarith)
      have hsum_gt : 1 < q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 * (1 - q) := by
        have hnum : (1 : ℝ) < 52 / 100 + (52 / 100) ^ 2 + (52 / 100) ^ 3 + (52 / 100) ^ 4 := by norm_num
        linarith
      have hpos : 0 < 2 * (1 - q) * (q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 * (1 - q) - 1) :=
        mul_pos (by linarith) (by linarith)
      linarith
  · -- Part 4: Unconditional γ = 1 (p = 1/2) mod 9 dead-zone ceilings for all v_min and k >= 2
    intro v_min k hk
    have hm_lt : v_min % 6 < 6 := Nat.mod_lt _ (by decide)
    have hsh_nn : 0 ≤ shellL2P3 v_min (1 / 2) k :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have happly : ∀ L : ℝ,
        (3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UA (v_min % 6) (1 / 2) i ^ 2 < L * (1 + (1 / 2 : ℝ) ^ 4)) →
        ((3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UA (v_min % 6) (1 / 2) i * mod9UB (v_min % 6) (1 / 2) i) ^ 2 ≤
          (L * (1 + (1 / 2 : ℝ) ^ 4) - 3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UA (v_min % 6) (1 / 2) i ^ 2) *
          (L - 3 * (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 9, mod9UB (v_min % 6) (1 / 2) i ^ 2)) →
        shellL2P3 v_min (1 / 2) (k + 1) ≤ L * shellL2P3 v_min (1 / 2) k := by
      intro L h1 h2
      have h := mod9_universal_gram_bound v_min (1 / 2) (by norm_num) (by norm_num) k hk L
      dsimp only at h
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12] at h
      simp only [mod9UA_eq_mod6 v_min, mod9UB_eq_mod6 v_min] at h
      exact h h1 h2
    have hmod1 : v_min % 3 = 1 →
        shellL2P3 v_min (1 / 2) (k + 1) ≤ (609 / 500 : ℝ) * shellL2P3 v_min (1 / 2) k := by
      intro hm1
      have hc := mod9_half_cert_vm (v_min % 6) (609 / 500) hm_lt
        (by omega) (fun _ => rfl) (by omega) (by omega) (fun _ => rfl) (by omega)
      exact happly (609 / 500) hc.1 hc.2
    have hmod2 : v_min % 3 = 2 →
        shellL2P3 v_min (1 / 2) (k + 1) ≤ (251 / 200 : ℝ) * shellL2P3 v_min (1 / 2) k := by
      intro hm2
      have hc := mod9_half_cert_vm (v_min % 6) (251 / 200) hm_lt
        (by omega) (by omega) (fun _ => rfl) (by omega) (by omega) (fun _ => rfl)
      exact happly (251 / 200) hc.1 hc.2
    have hmod0 : v_min % 3 = 0 →
        shellL2P3 v_min (1 / 2) (k + 1) ≤ (158 / 125 : ℝ) * shellL2P3 v_min (1 / 2) k := by
      intro hm0
      have hc := mod9_half_cert_vm (v_min % 6) (158 / 125) hm_lt
        (fun _ => rfl) (by omega) (by omega) (fun _ => rfl) (by omega) (by omega)
      exact happly (158 / 125) hc.1 hc.2
    refine ⟨?_, hmod2, ?_⟩
    · intro hm1
      have hsh := hmod1 hm1
      have hrec := shellL2P3_wavelet_recurrence v_min (1 / 2) (by norm_num) (by norm_num) k (by omega)
      have hc1 : 3 * (1 / 2 : ℝ) / (2 - 1 / 2) = 1 := by norm_num
      have hc2 : 4 * (1 - (1 / 2 : ℝ)) / (3 * (2 - 1 / 2)) = 4 / 9 := by norm_num
      rw [hc1, hc2, one_mul] at hrec
      exact ⟨hsh, by linarith⟩
    · have h3 : v_min % 3 = 0 ∨ v_min % 3 = 1 ∨ v_min % 3 = 2 := by omega
      rcases h3 with h0 | h1 | h2
      · exact hmod0 h0
      · have := hmod1 h1; linarith
      · have := hmod2 h2; linarith
  · -- Part 5: Pillar-3 unitActCrossCovP3 <= (327/1000) * unitShellL2P3 (< 1/3!)
    intro k hk
    have hc := mod9_half_cert_vm 1 (609 / 500) (by decide) (by omega) (fun _ => rfl)
      (by omega) (by omega) (by omega) (by omega)
    have hsh : shellL2P3 1 (1 / 2) (k + 1) ≤ (609 / 500 : ℝ) * shellL2P3 1 (1 / 2) k := by
      have h := mod9_universal_gram_bound 1 (1 / 2) (by norm_num) (by norm_num) k hk (609 / 500)
      dsimp only at h
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12] at h
      exact h hc.1 hc.2
    have hrec := shellL2P3_wavelet_recurrence 1 (1 / 2) (by norm_num) (by norm_num) k (by omega)
    have hc1 : 3 * (1 / 2 : ℝ) / (2 - 1 / 2) = 1 := by norm_num
    have hc2 : 4 * (1 - (1 / 2 : ℝ)) / (3 * (2 - 1 / 2)) = 4 / 9 := by norm_num
    rw [hc1, hc2, one_mul] at hrec
    have hcc_bd : waveletCrossCovP3 1 (1 / 2) k ≤ (981 / 2000 : ℝ) * shellL2P3 1 (1 / 2) k := by
      linarith
    have hush : (3 / 2 : ℝ) * unitShellL2P3 (1 / 2) k = shellL2P3 1 (1 / 2) k := by
      unfold unitShellL2P3 shellL2P3 perronZP3
      have hsub : ∑ u ∈ unitSet3 (k + 1),
            ((2 / 3 : ℝ) * hP3 1 (1 / 2) (k + 1) u - (2 / 3 : ℝ) * hP3 1 (1 / 2) k (projMod3 k u)) ^ 2 =
          (4 / 9 : ℝ) * ∑ x : ZMod (3 ^ (k + 1)), deltaYP3 1 (1 / 2) k x ^ 2 := by
        have h1 : ∀ u ∈ unitSet3 (k + 1),
            ((2 / 3 : ℝ) * hP3 1 (1 / 2) (k + 1) u - (2 / 3 : ℝ) * hP3 1 (1 / 2) k (projMod3 k u)) ^ 2 =
            (4 / 9 : ℝ) * deltaYP3 1 (1 / 2) k u ^ 2 := fun u _ => by unfold deltaYP3; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        congr 1; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        have hx0 : x.val % 3 = 0 := by
          by_contra hne; exact hx ((mem_unitSet3_iff (k + 1) x).mpr hne)
        rw [deltaYP3_zero_on_mul3 1 (1 / 2) k (by omega) x hx0]; ring
      rw [hsub]
      push_cast; rw [pow_succ' (3 : ℝ) k]
      have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
      field_simp [h3ne]; ring
    have hucc : unitActCrossCovP3 (1 / 2) k = (4 / 9 : ℝ) * waveletCrossCovP3 1 (1 / 2) k := by
      unfold unitActCrossCovP3 waveletCrossCovP3 perronZP3 deltaXP3 deltaYP3
      have h1 : ∑ x ∈ unitSet3 (k + 1),
          ((2 / 3 : ℝ) * hP3 1 (1 / 2) (k + 2) (2 * branchEmbThree 1 (k + 1) x) -
            (2 / 3 : ℝ) * hP3 1 (1 / 2) (k + 1) (projMod3 (k + 1) (2 * branchEmbThree 1 (k + 1) x))) *
          ((2 / 3 : ℝ) * hP3 1 (1 / 2) (k + 1) x - (2 / 3 : ℝ) * hP3 1 (1 / 2) k (projMod3 k x)) =
          (4 / 9 : ℝ) * ∑ x ∈ unitSet3 (k + 1),
            (hP3 1 (1 / 2) (k + 2) (2 * branchEmbThree 1 (k + 1) x) -
              hP3 1 (1 / 2) (k + 1) (projMod3 (k + 1) (2 * branchEmbThree 1 (k + 1) x))) *
            (hP3 1 (1 / 2) (k + 1) x - hP3 1 (1 / 2) k (projMod3 k x)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1]; ring
    rw [hucc]
    linarith

/-!
## Section 3: Exact Unconditional All-`k ≥ 2` `mod 3^k` RMS Coarse-Profile Tower `Φ_k` (`[MC1]`)
-/

/-- Exact base preimage residue `((2 * u.val - 1) / 3) % 3 ^ (k - 1)` embedded in `ZMod (3 ^ k)`. -/
def basePre3 (k : ℕ) (u : ZMod (3 ^ k)) : ZMod (3 ^ k) :=
  ((((2 * u.val - 1) / 3) % 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))

/-- Exact `3`-fiber shift `3 ^ (k - 1)` in `ZMod (3 ^ k)`. -/
def fiberStep3 (k : ℕ) : ZMod (3 ^ k) :=
  ((3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))

/-- Exact `3`-fiber root-mean-square `√((a^2 + b^2 + c^2) / 3)`. -/
noncomputable def rmsTriple (a b c : ℝ) : ℝ :=
  Real.sqrt ((a ^ 2 + b ^ 2 + c ^ 2) / 3)

/-- Exact `3`-fiber arithmetic mean `(a + b + c) / 3`. -/
noncomputable def amTriple (a b c : ℝ) : ℝ := (a + b + c) / 3

/-- Exact `[MC1]` `mod 3^k` RMS coarse-profile operator `Φ_k` on `U_3(k)` (`k ≥ 2`). -/
noncomputable def phiRMS (k : ℕ) (p : ℝ) (X : ZMod (3 ^ k) → ℝ) : ZMod (3 ^ k) → ℝ :=
  unitDblRes k (1 - p) (fun u =>
    if u.val % 9 = 2 ∨ u.val % 9 = 8 then
      (3 * p) * rmsTriple (X (basePre3 k u))
        (X (basePre3 k u + fiberStep3 k))
        (X (basePre3 k u + 2 * fiberStep3 k))
    else 0)

/-- Exact `mod 3^{m + 2}` cylinder fiber `{y ∈ ZMod (3 ^ (m + 1 + d + 1)) | y.val % 3^(m+2) = u.val}`. -/
def fiberSet3 (m d : ℕ) (u : ZMod (3 ^ (m + 2))) : Finset (ZMod (3 ^ (m + 1 + d + 1))) :=
  Finset.univ.filter (fun y : ZMod (3 ^ (m + 1 + d + 1)) => y.val % 3 ^ (m + 2) = u.val)

/-- Exact `mod 3^{m + 2}` RMS coarse profile of `deltaYP3 1 p (m + 1 + d)`. -/
noncomputable def rmsProfile (m d : ℕ) (p : ℝ) (u : ZMod (3 ^ (m + 2))) : ℝ :=
  Real.sqrt (((3 ^ d : ℝ)⁻¹) * ∑ y ∈ fiberSet3 m d u, deltaYP3 1 p (m + 1 + d) y ^ 2)

/-- Exact closed-form Perron eigenvector `Y_2(q)` of `phiRMS 2 p` on `U_3(2) = {1, 2, 4, 5, 7, 8}`. -/
noncomputable def phiRMS2EigenVec (q : ℝ) (u : ZMod (3 ^ 2)) : ℝ :=
  match u.val with
  | 1 => q ^ 2 * (1 + q)
  | 2 => q * (1 + q)
  | 4 => q * (1 + q ^ 5)
  | 5 => q ^ 3 * (1 + q)
  | 7 => q ^ 4 * (1 + q)
  | 8 => 1 + q ^ 5
  | _ => 0

private lemma basePre3_lifts_mem_unitSet3 (k : ℕ) (hk : 2 ≤ k) (u : ZMod (3 ^ k))
    (hact : u.val % 9 = 2 ∨ u.val % 9 = 8) (j : ℕ) (hj : j < 3) :
    basePre3 k u + (j : ZMod (3 ^ k)) * fiberStep3 k ∈ unitSet3 k := by
  rw [mem_unitSet3_iff]
  have h3dvd : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
  have hlt : ((2 * u.val - 1) / 3) % 3 ^ (k - 1) + j * 3 ^ (k - 1) < 3 ^ k := by
    have hm : ((2 * u.val - 1) / 3) % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (by positivity)
    have hp : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ' 3 (k - 1)]
    have hj2 : j * 3 ^ (k - 1) ≤ 2 * 3 ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have heq : basePre3 k u + (j : ZMod (3 ^ k)) * fiberStep3 k =
      ((((2 * u.val - 1) / 3) % 3 ^ (k - 1) + j * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k)) := by
    unfold basePre3 fiberStep3; push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hmod1 : (((2 * u.val - 1) / 3) % 3 ^ (k - 1) + j * 3 ^ (k - 1)) % 3 =
      ((2 * u.val - 1) / 3) % 3 := by
    rcases h3dvd with ⟨c, hc⟩
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨c, hc⟩, hc]
    have hmul0 : (j * (3 * c)) % 3 = 0 := by rw [show j * (3 * c) = 3 * (j * c) by ring]; omega
    rw [hmul0, add_zero, Nat.mod_mod]
  rw [hmod1]
  rcases hact with h2 | h8 <;> omega

private lemma rmsTriple_mono {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha0 : 0 ≤ a₁) (hb0 : 0 ≤ b₁) (hc0 : 0 ≤ c₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    rmsTriple a₁ b₁ c₁ ≤ rmsTriple a₂ b₂ c₂ := by
  unfold rmsTriple
  apply Real.sqrt_le_sqrt
  have h1 : a₁ ^ 2 ≤ a₂ ^ 2 := by nlinarith
  have h2 : b₁ ^ 2 ≤ b₂ ^ 2 := by nlinarith
  have h3 : c₁ ^ 2 ≤ c₂ ^ 2 := by nlinarith
  linarith

private lemma rmsTriple_smul {c : ℝ} (hc : 0 ≤ c) (a b d : ℝ) :
    rmsTriple (c * a) (c * b) (c * d) = c * rmsTriple a b d := by
  unfold rmsTriple
  have h : ((c * a) ^ 2 + (c * b) ^ 2 + (c * d) ^ 2) / 3 = c ^ 2 * ((a ^ 2 + b ^ 2 + d ^ 2) / 3) := by
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma phiRMS_mono (k : ℕ) (hk : 2 ≤ k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (X Y : ZMod (3 ^ k) → ℝ)
    (hXnn : ∀ u ∈ unitSet3 k, 0 ≤ X u) (hle : ∀ u ∈ unitSet3 k, X u ≤ Y u) :
    ∀ u ∈ unitSet3 k, phiRMS k p X u ≤ phiRMS k p Y u := by
  apply unitDblRes_mono k (by omega) (1 - p) (by linarith) (by linarith)
  intro u _
  split_ifs with hact
  · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hm0 := basePre3_lifts_mem_unitSet3 k hk u hact 0 (by decide)
    have hm1 := basePre3_lifts_mem_unitSet3 k hk u hact 1 (by decide)
    have hm2 := basePre3_lifts_mem_unitSet3 k hk u hact 2 (by decide)
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at hm0 hm1 hm2
    exact rmsTriple_mono (hXnn _ hm0) (hXnn _ hm1) (hXnn _ hm2)
      (hle _ hm0) (hle _ hm1) (hle _ hm2)
  · exact le_rfl

private lemma phiRMS_smul (k : ℕ) (p c : ℝ) (hc : 0 ≤ c) (X : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) :
    phiRMS k p (fun v => c * X v) u = c * phiRMS k p X u := by
  unfold phiRMS
  rw [← unitDblRes_smul k (1 - p) c]
  congr 1; funext v
  split_ifs
  · rw [rmsTriple_smul hc]; ring
  · ring

private lemma phiRMS_nonneg (k : ℕ) (hk : 2 ≤ k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (X : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) (hu : u ∈ unitSet3 k) :
    0 ≤ phiRMS k p X u := by
  have h0 : unitDblRes k (1 - p) (fun _ => 0) u = 0 := by unfold unitDblRes; simp
  rw [← h0]
  apply unitDblRes_mono k (by omega) (1 - p) (by linarith) (by linarith)
  · intro v _
    split_ifs
    · exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    · exact le_rfl
  · exact hu

private lemma fiberSet3_mul2_image (m d : ℕ) (u : ZMod (3 ^ (m + 2))) :
    (fiberSet3 m d u).image
      (fun y : ZMod (3 ^ (m + 1 + d + 1)) => (2 : ZMod (3 ^ (m + 1 + d + 1))) * y) =
      fiberSet3 m d (2 * u) := by
  have hdvd : 3 ^ (m + 2) ∣ 3 ^ (m + 1 + d + 1) := Nat.pow_dvd_pow 3 (by omega)
  have hmul2_mod : ∀ y : ZMod (3 ^ (m + 1 + d + 1)),
      ((2 : ZMod (3 ^ (m + 1 + d + 1))) * y).val % 3 ^ (m + 2) = (2 * y.val) % 3 ^ (m + 2) := by
    intro y
    have heq : (2 : ZMod (3 ^ (m + 1 + d + 1))) * y =
        ((2 * y.val : ℕ) : ZMod (3 ^ (m + 1 + d + 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      push_cast; rfl
    rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]
  have h2u_val : ((2 : ZMod (3 ^ (m + 2))) * u).val = (2 * u.val) % 3 ^ (m + 2) := by
    have heq : (2 : ZMod (3 ^ (m + 2))) * u = ((2 * u.val : ℕ) : ZMod (3 ^ (m + 2))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val u]
      push_cast; rfl
    rw [heq, ZMod.val_natCast]
  ext z; simp only [fiberSet3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hmul2_mod, h2u_val, Nat.mul_mod, hy, Nat.mul_mod 2 u.val, Nat.mod_eq_of_lt u.val_lt]
  · intro hz
    refine ⟨inv2Three (m + 1 + d + 1) * z, ?_, by rw [← mul_assoc, two_mul_inv2Three, one_mul]⟩
    set y := inv2Three (m + 1 + d + 1) * z
    have h2y : (2 * y.val) % 3 ^ (m + 2) = (2 * u.val) % 3 ^ (m + 2) := by
      have h := hmul2_mod y
      have hzy : (2 : ZMod (3 ^ (m + 1 + d + 1))) * y = z := by
        dsimp only [y]; rw [← mul_assoc, two_mul_inv2Three, one_mul]
      rw [hzy, hz, h2u_val] at h
      exact h.symm
    have hcast : (2 : ZMod (3 ^ (m + 2))) * (y.val : ZMod (3 ^ (m + 2))) =
        (2 : ZMod (3 ^ (m + 2))) * u := by
      apply ZMod.val_injective (3 ^ (m + 2))
      have hL : (2 : ZMod (3 ^ (m + 2))) * (y.val : ZMod (3 ^ (m + 2))) =
          ((2 * y.val : ℕ) : ZMod (3 ^ (m + 2))) := by push_cast; rfl
      rw [hL, ZMod.val_natCast, h2u_val, h2y]
    have hyu := (isUnit_two_zmod3 (m + 2)).mul_left_cancel hcast
    have hv := congrArg ZMod.val hyu
    rw [ZMod.val_natCast] at hv
    exact hv

private lemma sum_unitSet3_fiberSet3 (m d : ℕ) (g : ZMod (3 ^ (m + 1 + d + 1)) → ℝ) :
    ∑ y ∈ unitSet3 (m + 1 + d + 1), g y =
      ∑ u ∈ unitSet3 (m + 2), ∑ y ∈ fiberSet3 m d u, g y := by
  have hdvd3 : 3 ∣ 3 ^ (m + 2) := dvd_pow_self 3 (by omega)
  have hbij : (unitSet3 (m + 2)).biUnion (fun u => fiberSet3 m d u) = unitSet3 (m + 1 + d + 1) := by
    ext y; simp only [Finset.mem_biUnion, mem_unitSet3_iff, fiberSet3, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, hy⟩
      have hm : y.val % 3 = u.val % 3 := by
        rw [← hy, Nat.mod_mod_of_dvd _ hdvd3]
      rw [hm]; exact hu
    · intro hy
      refine ⟨(y.val : ZMod (3 ^ (m + 2))), ?_, ?_⟩
      · rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd3]; exact hy
      · rw [ZMod.val_natCast]
  have hdisj : Set.PairwiseDisjoint (↑(unitSet3 (m + 2))) (fun u => fiberSet3 m d u) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro y ha hb
    have h1 : y.val % 3 ^ (m + 2) = a.val := (Finset.mem_filter.mp ha).2
    have h2 : y.val % 3 ^ (m + 2) = b.val := (Finset.mem_filter.mp hb).2
    exact hab (ZMod.val_injective (3 ^ (m + 2)) (by omega))
  rw [← hbij, Finset.sum_biUnion hdisj]

private lemma nat_cases_lt_three (n : ℕ) (hn : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by omega

private lemma rmsProfile_dominance_step (m d : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ u ∈ unitSet3 (m + 2),
      rmsProfile m (d + 1) p u ≤ phiRMS (m + 2) p (rmsProfile m d p) u := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  -- First prove pointwise 1-step inequality on U_3(m + 2):
  --   rmsProfile (d+1) u - q * rmsProfile (d+1) (2 * u) <= rhs_phi u
  set rhs : ZMod (3 ^ (m + 2)) → ℝ := fun u =>
    if u.val % 9 = 2 ∨ u.val % 9 = 8 then
      (3 * p) * rmsTriple (rmsProfile m d p (basePre3 (m + 2) u))
        (rmsProfile m d p (basePre3 (m + 2) u + fiberStep3 (m + 2)))
        (rmsProfile m d p (basePre3 (m + 2) u + 2 * fiberStep3 (m + 2)))
    else 0
  have h1step : ∀ u ∈ unitSet3 (m + 2),
      rmsProfile m (d + 1) p u - q * rmsProfile m (d + 1) p (2 * u) ≤ rhs u := by
    intro u hu
    set Fu := fiberSet3 m (d + 1) u
    set g := deltaYP3 1 p (m + 1 + (d + 1))
    set f := deltaYP3 1 p (m + 1 + d)
    have htri := l2_norm_sub_ge Fu g (fun y => g (2 * y)) q (le_of_lt hq0)
    have hsum_dbl : ∑ y ∈ Fu, g (2 * y) ^ 2 = ∑ z ∈ fiberSet3 m (d + 1) (2 * u), g z ^ 2 := by
      rw [← fiberSet3_mul2_image m (d + 1) u,
        Finset.sum_image (fun a _ b _ h => (isUnit_two_zmod3 (m + 1 + (d + 1) + 1)).mul_left_cancel h)]
    rw [hsum_dbl] at htri
    have h9dvd : 9 ∣ 3 ^ (m + 2) := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
    have h3dvd : 3 ∣ 3 ^ (m + 2) := dvd_pow_self 3 (by omega)
    have hsrc_norm : Real.sqrt (((3 ^ (d + 1) : ℝ)⁻¹) * ∑ y ∈ Fu, (g y - q * g (2 * y)) ^ 2) = rhs u := by
      have hfeq : ∀ y ∈ Fu, g y - q * g (2 * y) =
          if (2 ^ 1 * y.val) % 3 = 1 then
            (3 * p) * f ((((2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) ^ 1 * y - 1).val / 3 : ℕ) :
              ZMod (3 ^ (m + 1 + d + 1)))
          else 0 := fun y _ => deltaYP3_two_term_eq 1 p hp0 hp1 (m + 1 + d) (by omega) y
      dsimp only [rhs]
      by_cases hact : u.val % 9 = 2 ∨ u.val % 9 = 8
      · simp only [hact, ↓reduceIte]
        have hu_mod3 : u.val % 3 = 2 := by omega
        -- Prove branchEmbThree 1 (m + 1 + d + 1) maps the 3 fibers at level d bijectively onto Fu!
        set w0 := basePre3 (m + 2) u
        set w1 := basePre3 (m + 2) u + fiberStep3 (m + 2)
        set w2 := basePre3 (m + 2) u + 2 * fiberStep3 (m + 2)
        set F0 := fiberSet3 m d w0
        set F1 := fiberSet3 m d w1
        set F2 := fiberSet3 m d w2
        have hbase_lt : ((2 * u.val - 1) / 3) % 3 ^ (m + 1) < 3 ^ (m + 1) :=
          Nat.mod_lt _ (by positivity)
        have hstep_val : ∀ j : ℕ, j < 3 →
            (basePre3 (m + 2) u + (j : ZMod (3 ^ (m + 2))) * fiberStep3 (m + 2)).val =
              ((2 * u.val - 1) / 3) % 3 ^ (m + 1) + j * 3 ^ (m + 1) := by
          intro j hj
          have hlt : ((2 * u.val - 1) / 3) % 3 ^ (m + 1) + j * 3 ^ (m + 1) < 3 ^ (m + 2) := by
            have hp : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by
              rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
            have hj2 : j * 3 ^ (m + 1) ≤ 2 * 3 ^ (m + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          have heq : basePre3 (m + 2) u + (j : ZMod (3 ^ (m + 2))) * fiberStep3 (m + 2) =
              ((((2 * u.val - 1) / 3) % 3 ^ (m + 1) + j * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) := by
            unfold basePre3 fiberStep3
            simp only [show m + 2 - 1 = m + 1 by omega]; push_cast; rfl
          rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hw0_val : w0.val = ((2 * u.val - 1) / 3) % 3 ^ (m + 1) := by
          have := hstep_val 0 (by decide); simpa only [Nat.cast_zero, zero_mul, add_zero] using this
        have hw1_val : w1.val = ((2 * u.val - 1) / 3) % 3 ^ (m + 1) + 3 ^ (m + 1) := by
          have := hstep_val 1 (by decide); simpa only [Nat.cast_one, one_mul] using this
        have hw2_val : w2.val = ((2 * u.val - 1) / 3) % 3 ^ (m + 1) + 2 * 3 ^ (m + 1) := by
          have := hstep_val 2 (by decide); simpa only [Nat.cast_ofNat] using this
        have hd01 : Disjoint F0 F1 := by
          rw [Finset.disjoint_left]; intro x h0 h1
          have hx0 : x.val % 3 ^ (m + 2) = w0.val := (Finset.mem_filter.mp h0).2
          have hx1 : x.val % 3 ^ (m + 2) = w1.val := (Finset.mem_filter.mp h1).2
          have : 0 < 3 ^ (m + 1) := by positivity
          omega
        have hd012 : Disjoint (F0 ∪ F1) F2 := by
          rw [Finset.disjoint_left]; intro x h01 h2
          have hx2 : x.val % 3 ^ (m + 2) = w2.val := (Finset.mem_filter.mp h2).2
          have : 0 < 3 ^ (m + 1) := by positivity
          rcases Finset.mem_union.mp h01 with h0 | h1
          · have hx0 : x.val % 3 ^ (m + 2) = w0.val := (Finset.mem_filter.mp h0).2; omega
          · have hx1 : x.val % 3 ^ (m + 2) = w1.val := (Finset.mem_filter.mp h1).2; omega
        have him_eq : ((F0 ∪ F1) ∪ F2).image (branchEmbThree 1 (m + 1 + d + 1)) = Fu := by
          have hdvd_k : 3 ^ (m + 2) ∣ 3 ^ (m + 1 + (d + 1) + 1) := Nat.pow_dvd_pow 3 (by omega)
          have hmem_union : ∀ x : ZMod (3 ^ (m + 1 + d + 1)),
              x ∈ (F0 ∪ F1) ∪ F2 ↔ x.val % 3 ^ (m + 1) = ((2 * u.val - 1) / 3) % 3 ^ (m + 1) := by
            intro x
            simp only [F0, F1, F2, fiberSet3, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and, hw0_val, hw1_val, hw2_val]
            have hp : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
            have hq_lt : (x.val % 3 ^ (m + 2)) / 3 ^ (m + 1) < 3 := by
              have hlt : x.val % 3 ^ (m + 2) < 3 * 3 ^ (m + 1) := by
                rw [← hp]; exact Nat.mod_lt _ (by positivity)
              exact Nat.div_lt_of_lt_mul (by linarith)
            have hdm : x.val % 3 ^ (m + 2) =
                (x.val % 3 ^ (m + 2)) % 3 ^ (m + 1) +
                ((x.val % 3 ^ (m + 2)) / 3 ^ (m + 1)) * 3 ^ (m + 1) := by
              have := Nat.div_add_mod (x.val % 3 ^ (m + 2)) (3 ^ (m + 1)); linarith
            have hmod_sub : (x.val % 3 ^ (m + 2)) % 3 ^ (m + 1) = x.val % 3 ^ (m + 1) :=
              Nat.mod_mod_of_dvd x.val (pow_dvd_pow 3 (Nat.le_succ (m + 1)))
            constructor
            · rintro ((h | h) | h)
              · rw [← hmod_sub, h, Nat.mod_eq_of_lt hbase_lt]
              · rw [← hmod_sub, h, Nat.add_mod_right, Nat.mod_eq_of_lt hbase_lt]
              · rw [← hmod_sub, h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbase_lt]
            · intro hrem
              rw [hmod_sub, hrem] at hdm
              rcases nat_cases_lt_three _ hq_lt with h0 | h1 | h2
              · left; left; rw [h0, zero_mul, add_zero] at hdm; exact hdm
              · left; right; rw [h1, one_mul] at hdm; exact hdm
              · right; rw [h2] at hdm; exact hdm
          ext y
          rw [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx_mod := (hmem_union x).mp hx
            set y' := branchEmbThree 1 (m + 1 + d + 1) x
            have hpow : (2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) * y' =
                ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1 + (d + 1) + 1))) := by
              dsimp only [y']; unfold branchEmbThree
              change (2 : ZMod (3 ^ (m + 1 + d + 1 + 1))) *
                ((inv2Three (m + 1 + d + 1 + 1)) ^ 1 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1 + d + 1 + 1)))) = _
              rw [pow_one, ← mul_assoc, two_mul_inv2Three, one_mul]
            have hlt : 3 * x.val + 1 < 3 ^ (m + 1 + (d + 1) + 1) := by
              have := x.val_lt
              have hp : 3 ^ (m + 1 + (d + 1) + 1) = 3 * 3 ^ (m + 1 + d + 1) := by
                rw [show m + 1 + (d + 1) + 1 = (m + 1 + d + 1) + 1 by omega, pow_succ']
              omega
            have h2y_mod : (2 * y'.val) % 3 ^ (m + 2) = (3 * x.val + 1) % 3 ^ (m + 2) := by
              have hL : ((2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) * y').val % 3 ^ (m + 2) =
                  (2 * y'.val) % 3 ^ (m + 2) := by
                have heq : (2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) * y' =
                    ((2 * y'.val : ℕ) : ZMod (3 ^ (m + 1 + (d + 1) + 1))) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val y']
                  push_cast; rfl
                rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd_k]
              rw [← hL, hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            have h3x1 : (3 * x.val + 1) % 3 ^ (m + 2) = (2 * u.val) % 3 ^ (m + 2) := by
              have h3u : 3 * ((2 * u.val - 1) / 3) + 1 = 2 * u.val := by omega
              have hcong : (3 * x.val) % 3 ^ (m + 2) = (3 * ((2 * u.val - 1) / 3)) % 3 ^ (m + 2) := by
                have haux : ∀ a b : ℕ, a % 3 ^ (m + 1) = b % 3 ^ (m + 1) →
                    (3 * a) % 3 ^ (m + 2) = (3 * b) % 3 ^ (m + 2) := by
                  intro a b hab
                  rw [show m + 2 = (m + 1) + 1 by omega, pow_succ', Nat.mul_mod_mul_left,
                    Nat.mul_mod_mul_left, hab]
                exact haux x.val ((2 * u.val - 1) / 3) hx_mod
              rw [Nat.add_mod, hcong, ← Nat.add_mod, h3u]
            have h2eq : (2 : ZMod (3 ^ (m + 2))) * (y'.val : ZMod (3 ^ (m + 2))) =
                (2 : ZMod (3 ^ (m + 2))) * u := by
              apply ZMod.val_injective (3 ^ (m + 2))
              have hL : (2 : ZMod (3 ^ (m + 2))) * (y'.val : ZMod (3 ^ (m + 2))) =
                  ((2 * y'.val : ℕ) : ZMod (3 ^ (m + 2))) := by push_cast; rfl
              have hR : (2 : ZMod (3 ^ (m + 2))) * u = ((2 * u.val : ℕ) : ZMod (3 ^ (m + 2))) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val u]
                push_cast; rfl
              rw [hL, hR, ZMod.val_natCast, ZMod.val_natCast, h2y_mod, h3x1]
            have hyu := (isUnit_two_zmod3 (m + 2)).mul_left_cancel h2eq
            have hv := congrArg ZMod.val hyu
            rw [ZMod.val_natCast] at hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          · intro hy
            have hyu : y.val % 3 ^ (m + 2) = u.val := (Finset.mem_filter.mp hy).2
            have hy_act : (2 ^ 1 * y.val) % 3 = 1 := by
              have hm3 : y.val % 3 = u.val % 3 := by rw [← hyu, Nat.mod_mod_of_dvd _ h3dvd]
              omega
            have hmem_im : y ∈ Finset.univ.image (branchEmbThree 1 (m + 1 + d + 1)) := by
              rw [branchEmbThree_image_eq_act 1 (m + 1 + d + 1)]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_act⟩
            rcases Finset.mem_image.mp hmem_im with ⟨x, _, rfl⟩
            refine ⟨x, (hmem_union x).mpr ?_, rfl⟩
            set y' := branchEmbThree 1 (m + 1 + d + 1) x
            have hpow : (2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) * y' =
                ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1 + (d + 1) + 1))) := by
              dsimp only [y']; unfold branchEmbThree
              change (2 : ZMod (3 ^ (m + 1 + d + 1 + 1))) *
                ((inv2Three (m + 1 + d + 1 + 1)) ^ 1 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1 + d + 1 + 1)))) = _
              rw [pow_one, ← mul_assoc, two_mul_inv2Three, one_mul]
            have hlt : 3 * x.val + 1 < 3 ^ (m + 1 + (d + 1) + 1) := by
              have := x.val_lt
              have hp : 3 ^ (m + 1 + (d + 1) + 1) = 3 * 3 ^ (m + 1 + d + 1) := by
                rw [show m + 1 + (d + 1) + 1 = (m + 1 + d + 1) + 1 by omega, pow_succ']
              omega
            have h2y_mod : (2 * u.val) % 3 ^ (m + 2) = (3 * x.val + 1) % 3 ^ (m + 2) := by
              have hL : ((2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) * y').val % 3 ^ (m + 2) =
                  (2 * u.val) % 3 ^ (m + 2) := by
                have heq : (2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) * y' =
                    ((2 * y'.val : ℕ) : ZMod (3 ^ (m + 1 + (d + 1) + 1))) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val y']
                  push_cast; rfl
                rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd_k, Nat.mul_mod, hyu,
                  Nat.mul_mod 2 u.val, Nat.mod_eq_of_lt u.val_lt]
              rw [← hL, hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            have h3u : 3 * ((2 * u.val - 1) / 3) + 1 = 2 * u.val := by omega
            have h3cong : (3 * x.val) % 3 ^ (m + 2) = (3 * ((2 * u.val - 1) / 3)) % 3 ^ (m + 2) := by
              have hsub : ∀ a b : ℕ, (a + 1) % 3 ^ (m + 2) = (b + 1) % 3 ^ (m + 2) →
                  a % 3 ^ (m + 2) = b % 3 ^ (m + 2) := by
                intro a b hab
                have hcast : ((a + 1 : ℕ) : ZMod (3 ^ (m + 2))) = ((b + 1 : ℕ) : ZMod (3 ^ (m + 2))) := by
                  apply ZMod.val_injective (3 ^ (m + 2)); rw [ZMod.val_natCast, ZMod.val_natCast, hab]
                rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
                have hc := add_right_cancel hcast
                have hv := congrArg ZMod.val hc
                rw [ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv
              exact hsub (3 * x.val) (3 * ((2 * u.val - 1) / 3)) (by rw [h3u, h2y_mod])
            have hdiv3 : ∀ a b : ℕ, (3 * a) % 3 ^ (m + 2) = (3 * b) % 3 ^ (m + 2) →
                a % 3 ^ (m + 1) = b % 3 ^ (m + 1) := by
              intro a b hab
              rw [show m + 2 = (m + 1) + 1 by omega, pow_succ', Nat.mul_mod_mul_left,
                Nat.mul_mod_mul_left] at hab
              omega
            exact hdiv3 _ _ h3cong
        have hsum_src : ∑ y ∈ Fu, (g y - q * g (2 * y)) ^ 2 =
            (3 * p) ^ 2 * (∑ x ∈ F0, f x ^ 2 + ∑ x ∈ F1, f x ^ 2 + ∑ x ∈ F2, f x ^ 2) := by
          rw [← him_eq]
          have h1 : ∑ y ∈ ((F0 ∪ F1) ∪ F2).image (branchEmbThree 1 (m + 1 + d + 1)),
                (g y - q * g (2 * y)) ^ 2 =
              ∑ x ∈ (F0 ∪ F1) ∪ F2,
                (g (branchEmbThree 1 (m + 1 + d + 1) x) -
                  q * g (2 * branchEmbThree 1 (m + 1 + d + 1) x)) ^ 2 :=
            Finset.sum_image (fun a _ b _ h => branchEmbThree_inj 1 (m + 1 + d + 1) h)
          refine h1.trans ?_
          rw [Finset.sum_union hd012, Finset.sum_union hd01]
          have hpt_emb : ∀ x : ZMod (3 ^ (m + 1 + d + 1)),
              (g (branchEmbThree 1 (m + 1 + d + 1) x) -
                q * g (2 * branchEmbThree 1 (m + 1 + d + 1) x)) ^ 2 =
              (3 * p) ^ 2 * f x ^ 2 := by
            intro x
            set y := branchEmbThree 1 (m + 1 + d + 1) x
            have hpow : (2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) ^ 1 * y =
                ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1 + (d + 1) + 1))) := by
              dsimp only [y]; unfold branchEmbThree
              change (2 : ZMod (3 ^ (m + 1 + d + 1 + 1))) ^ 1 *
                ((inv2Three (m + 1 + d + 1 + 1)) ^ 1 * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1 + d + 1 + 1)))) = _
              rw [pow_one, pow_one, ← mul_assoc, two_mul_inv2Three, one_mul]
            have hlt : 3 * x.val + 1 < 3 ^ (m + 1 + (d + 1) + 1) := by
              have := x.val_lt
              have hp : 3 ^ (m + 1 + (d + 1) + 1) = 3 * 3 ^ (m + 1 + d + 1) := by
                rw [show m + 1 + (d + 1) + 1 = (m + 1 + d + 1) + 1 by omega, pow_succ']
              omega
            have hact_y : (2 ^ 1 * y.val) % 3 = 1 := by
              rw [← val_mod3_two_pow_mul (m + 1 + (d + 1) + 1) 1 (by omega) y,
                hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
            have hpre : ((((2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) ^ 1 * y - 1).val / 3 : ℕ) :
                ZMod (3 ^ (m + 1 + d + 1))) = x := by
              have heq : (2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) ^ 1 * y - 1 =
                  ((3 * x.val : ℕ) : ZMod (3 ^ (m + 1 + (d + 1) + 1))) := by
                rw [hpow, Nat.cast_add, Nat.cast_one]; ring
              rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
                Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
            have h2 := deltaYP3_two_term_eq 1 p hp0 hp1 (m + 1 + d) (by omega) y
            simp only [hact_y, ↓reduceIte, hpre] at h2
            change g y - q * g (2 * y) = (3 * p) * f x at h2
            rw [h2]; ring
          rw [Finset.sum_congr rfl (fun x _ => hpt_emb x),
            Finset.sum_congr rfl (fun x _ => hpt_emb x),
            Finset.sum_congr rfl (fun x _ => hpt_emb x),
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
        rw [hsum_src]
        unfold rmsTriple rmsProfile
        rw [Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))),
          Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))),
          Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
        have h3p_nn : 0 ≤ 3 * p := by linarith
        have hid : ((3 ^ (d + 1) : ℝ)⁻¹) *
              ((3 * p) ^ 2 * (∑ x ∈ F0, f x ^ 2 + ∑ x ∈ F1, f x ^ 2 + ∑ x ∈ F2, f x ^ 2)) =
            (3 * p) ^ 2 * ((((3 ^ d : ℝ)⁻¹) * ∑ x ∈ F0, f x ^ 2 +
              ((3 ^ d : ℝ)⁻¹) * ∑ x ∈ F1, f x ^ 2 + ((3 ^ d : ℝ)⁻¹) * ∑ x ∈ F2, f x ^ 2) / 3) := by
          rw [pow_succ' (3 : ℝ) d, mul_inv]; ring
        rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h3p_nn]
      · -- u % 9 not in {2, 8}: rhs = 0 and g y - q g (2 y) = 0 identically on Fu!
        simp only [hact, ↓reduceIte]
        have hzero : ∑ y ∈ Fu, (g y - q * g (2 * y)) ^ 2 = 0 := by
          apply Finset.sum_eq_zero; intro y hy
          have hyu : y.val % 3 ^ (m + 2) = u.val := (Finset.mem_filter.mp hy).2
          have hy9 : y.val % 9 = u.val % 9 := by rw [← hyu, Nat.mod_mod_of_dvd _ h9dvd]
          rw [hfeq y hy]
          by_cases h1 : (2 ^ 1 * y.val) % 3 = 1
          · -- Must have u.val % 9 = 5, so preimage is divisible by 3, so f(pre) = 0!
            have hu5 : u.val % 9 = 5 := by omega
            have hy5 : y.val % 9 = 5 := by rw [hy9, hu5]
            have hpre0 : ((((2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) ^ 1 * y - 1).val / 3 : ℕ) :
                ZMod (3 ^ (m + 1 + d + 1))).val % 3 = 0 := by
              have hlt_q : ((2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) ^ 1 * y - 1).val / 3 <
                  3 ^ (m + 1 + d + 1) := by
                have hlt := ((2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) ^ 1 * y - 1).val_lt
                have hp : 3 ^ (m + 1 + (d + 1) + 1) = 3 * 3 ^ (m + 1 + d + 1) := by
                  rw [show m + 1 + (d + 1) + 1 = (m + 1 + d + 1) + 1 by omega, pow_succ']
                omega
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_q]
              have h9d : 9 ∣ 3 ^ (m + 1 + (d + 1) + 1) := by
                rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
              have hpos : 1 ≤ 2 * y.val := by omega
              have h2ym1 : (2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) ^ 1 * y - 1 =
                  ((2 * y.val - 1 : ℕ) : ZMod (3 ^ (m + 1 + (d + 1) + 1))) := by
                rw [pow_one, Nat.cast_sub hpos]
                conv_lhs => rw [← ZMod.natCast_zmod_val y]
                push_cast; rfl
              rw [h2ym1, ZMod.val_natCast]
              have hm9 : ((2 * y.val - 1) % 3 ^ (m + 1 + (d + 1) + 1)) % 9 = 0 := by
                rw [Nat.mod_mod_of_dvd _ h9d]; omega
              omega
            simp only [h1, ↓reduceIte]
            have hf0 : f ((((2 : ZMod (3 ^ (m + 1 + (d + 1) + 1))) ^ 1 * y - 1).val / 3 : ℕ) :
                ZMod (3 ^ (m + 1 + d + 1))) = 0 :=
              deltaYP3_zero_on_mul3 1 p (m + 1 + d) (by omega) _ hpre0
            rw [hf0]; ring
          · simp only [h1, ↓reduceIte]; ring
        rw [hzero, mul_zero, Real.sqrt_zero]
    -- Scale htri by sqrt((3^(d+1))⁻¹) > 0
    have hsc_pos : 0 < Real.sqrt (((3 ^ (d + 1) : ℝ)⁻¹)) := Real.sqrt_pos.mpr (by positivity)
    have hmul := mul_le_mul_of_nonneg_left htri (le_of_lt hsc_pos)
    have hnn_inv : (0 : ℝ) ≤ ((3 ^ (d + 1) : ℝ)⁻¹) := by positivity
    rw [mul_sub, ← Real.sqrt_mul hnn_inv, ← Real.sqrt_mul hnn_inv] at hmul
    have hmid : Real.sqrt (((3 ^ (d + 1) : ℝ)⁻¹)) * (q * Real.sqrt (∑ z ∈ fiberSet3 m (d + 1) (2 * u), g z ^ 2)) =
        q * Real.sqrt (((3 ^ (d + 1) : ℝ)⁻¹) * ∑ z ∈ fiberSet3 m (d + 1) (2 * u), g z ^ 2) := by
      rw [← mul_assoc, mul_comm (Real.sqrt _) q, mul_assoc, ← Real.sqrt_mul hnn_inv]
    rw [hmid, hsrc_norm] at hmul
    exact hmul
  -- Now apply monotone unitDblRes (m + 2) q to h1step!
  intro u hu
  have hY_eq := unitDblRes_unique (m + 2) (by omega) q hq0 hq1
    (fun v => rmsProfile m (d + 1) p v - q * rmsProfile m (d + 1) p (2 * v))
    (rmsProfile m (d + 1) p) (fun _ _ => rfl) u hu
  rw [hY_eq]
  exact unitDblRes_mono (m + 2) (by omega) q hq0 hq1 _ rhs h1step u hu

private lemma phiRMS2_closed_form_eigenvector (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let q := 1 - p
    ∀ u ∈ unitSet3 2,
      phiRMS 2 p (phiRMS2EigenVec q) u =
        Real.sqrt (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) * phiRMS2EigenVec q u := by
  dsimp only
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  set lam := Real.sqrt (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2))
  have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
  have h1q6_pos : 0 < 1 - q ^ 6 := by
    have : q ^ 6 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
    linarith
  have h1q3_pos : 0 < 1 - q ^ 3 := by
    have : q ^ 3 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
    linarith
  have h1qq_pos : 0 < 1 + q + q ^ 2 := by positivity
  have h1mqq_pos : 0 < 1 - q + q ^ 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  -- Compute exact A2 and A1 of phiRMS2EigenVec q
  have hY1 : phiRMS2EigenVec q 1 = q ^ 2 * (1 + q) := rfl
  have hY2 : phiRMS2EigenVec q 2 = q * (1 + q) := rfl
  have hY4 : phiRMS2EigenVec q 4 = q * (1 + q ^ 5) := rfl
  have hY5 : phiRMS2EigenVec q 5 = q ^ 3 * (1 + q) := rfl
  have hY7 : phiRMS2EigenVec q 7 = q ^ 4 * (1 + q) := rfl
  have hY8 : phiRMS2EigenVec q 8 = 1 + q ^ 5 := rfl
  have hA2_sq : ((phiRMS2EigenVec q 2) ^ 2 + (phiRMS2EigenVec q 5) ^ 2 + (phiRMS2EigenVec q 8) ^ 2) / 3 =
      ((1 + q ^ 3) ^ 2 * (1 + q ^ 2 + q ^ 4)) / 3 := by
    rw [hY2, hY5, hY8]; ring
  have hA1_sq : ((phiRMS2EigenVec q 1) ^ 2 + (phiRMS2EigenVec q 4) ^ 2 + (phiRMS2EigenVec q 7) ^ 2) / 3 =
      q ^ 2 * (((1 + q ^ 3) ^ 2 * (1 + q ^ 2 + q ^ 4)) / 3) := by
    rw [hY1, hY4, hY7]; ring
  have h3p_A2 : (3 * p) * rmsTriple (phiRMS2EigenVec q 2) (phiRMS2EigenVec q 5) (phiRMS2EigenVec q 8) =
      (1 - q ^ 6) * lam := by
    unfold rmsTriple
    rw [hA2_sq]
    have hL_nn : 0 ≤ (3 * p) * Real.sqrt (((1 + q ^ 3) ^ 2 * (1 + q ^ 2 + q ^ 4)) / 3) := by positivity
    have hR_nn : 0 ≤ (1 - q ^ 6) * lam := mul_nonneg (le_of_lt h1q6_pos) hlam_nn
    rw [← Real.sqrt_sq hL_nn, ← Real.sqrt_sq hR_nn]
    congr 1
    have hsq1 : ((3 * p) * Real.sqrt (((1 + q ^ 3) ^ 2 * (1 + q ^ 2 + q ^ 4)) / 3)) ^ 2 =
        9 * (1 - q) ^ 2 * (((1 + q ^ 3) ^ 2 * (1 + q ^ 2 + q ^ 4)) / 3) := by
      have hp_eq : p = 1 - q := by dsimp only [q]; ring
      rw [mul_pow, Real.sq_sqrt (by positivity), hp_eq]; ring
    have hsq2 : ((1 - q ^ 6) * lam) ^ 2 =
        (1 - q ^ 6) ^ 2 * (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) := by
      dsimp only [lam]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq1, hsq2]
    have hne : 1 + q + q ^ 2 ≠ 0 := ne_of_gt h1qq_pos
    field_simp [hne]; ring
  have h3p_A1 : (3 * p) * rmsTriple (phiRMS2EigenVec q 1) (phiRMS2EigenVec q 4) (phiRMS2EigenVec q 7) =
      q * ((1 - q ^ 6) * lam) := by
    unfold rmsTriple at h3p_A2 ⊢
    rw [hA1_sq, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq (le_of_lt hq0), ← hA2_sq]
    linear_combination q * h3p_A2
  -- Verify directly via unitDblRes_unique: lam * Y satisfies (I - q S_2)(lam * Y) = rhs(Y) on unitSet3 2!
  have hrec : ∀ u ∈ unitSet3 2,
      lam * phiRMS2EigenVec q u - q * (lam * phiRMS2EigenVec q (2 * u)) =
        if u.val % 9 = 2 ∨ u.val % 9 = 8 then
          (3 * p) * rmsTriple (phiRMS2EigenVec q (basePre3 2 u))
            (phiRMS2EigenVec q (basePre3 2 u + fiberStep3 2))
            (phiRMS2EigenVec q (basePre3 2 u + 2 * fiberStep3 2))
        else 0 := by
    intro u hu
    rw [mem_unitSet3_iff] at hu
    fin_cases u
    · exfalso; exact hu (by decide)
    · -- u = 1
      change lam * phiRMS2EigenVec q 1 - q * (lam * phiRMS2EigenVec q (2 * 1)) =
        if (1 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (1 : ZMod (3 ^ 2)).val % 9 = 8 then _ else 0
      have hnot : ¬((1 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (1 : ZMod (3 ^ 2)).val % 9 = 8) := by decide
      simp only [hnot, ↓reduceIte]
      rw [mul_one, hY1, hY2]; ring
    · -- u = 2
      change lam * phiRMS2EigenVec q 2 - q * (lam * phiRMS2EigenVec q (2 * 2)) =
        if (2 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (2 : ZMod (3 ^ 2)).val % 9 = 8 then
          (3 * p) * rmsTriple (phiRMS2EigenVec q (basePre3 2 2))
            (phiRMS2EigenVec q (basePre3 2 2 + fiberStep3 2))
            (phiRMS2EigenVec q (basePre3 2 2 + 2 * fiberStep3 2))
        else 0
      have hact : (2 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (2 : ZMod (3 ^ 2)).val % 9 = 8 := by decide
      have hb0 : basePre3 2 2 = 1 := by decide
      have hb1 : basePre3 2 2 + fiberStep3 2 = 4 := by decide
      have hb2 : basePre3 2 2 + 2 * fiberStep3 2 = 7 := by decide
      simp only [hact, ↓reduceIte]
      rw [hb1, hb2, hb0, h3p_A1]
      have h22 : (2 : ZMod (3 ^ 2)) * 2 = 4 := by decide
      rw [h22, hY2, hY4]; ring
    · exfalso; exact hu (by decide)
    · -- u = 4
      change lam * phiRMS2EigenVec q 4 - q * (lam * phiRMS2EigenVec q (2 * 4)) =
        if (4 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (4 : ZMod (3 ^ 2)).val % 9 = 8 then _ else 0
      have hnot : ¬((4 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (4 : ZMod (3 ^ 2)).val % 9 = 8) := by decide
      simp only [hnot, ↓reduceIte]
      have h24 : (2 : ZMod (3 ^ 2)) * 4 = 8 := by decide
      rw [h24, hY4, hY8]; ring
    · -- u = 5
      change lam * phiRMS2EigenVec q 5 - q * (lam * phiRMS2EigenVec q (2 * 5)) =
        if (5 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (5 : ZMod (3 ^ 2)).val % 9 = 8 then _ else 0
      have hnot : ¬((5 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (5 : ZMod (3 ^ 2)).val % 9 = 8) := by decide
      simp only [hnot, ↓reduceIte]
      have h25 : (2 : ZMod (3 ^ 2)) * 5 = 1 := by decide
      rw [h25, hY5, hY1]; ring
    · exfalso; exact hu (by decide)
    · -- u = 7
      change lam * phiRMS2EigenVec q 7 - q * (lam * phiRMS2EigenVec q (2 * 7)) =
        if (7 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (7 : ZMod (3 ^ 2)).val % 9 = 8 then _ else 0
      have hnot : ¬((7 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (7 : ZMod (3 ^ 2)).val % 9 = 8) := by decide
      simp only [hnot, ↓reduceIte]
      have h27 : (2 : ZMod (3 ^ 2)) * 7 = 5 := by decide
      rw [h27, hY7, hY5]; ring
    · -- u = 8
      change lam * phiRMS2EigenVec q 8 - q * (lam * phiRMS2EigenVec q (2 * 8)) =
        if (8 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (8 : ZMod (3 ^ 2)).val % 9 = 8 then
          (3 * p) * rmsTriple (phiRMS2EigenVec q (basePre3 2 8))
            (phiRMS2EigenVec q (basePre3 2 8 + fiberStep3 2))
            (phiRMS2EigenVec q (basePre3 2 8 + 2 * fiberStep3 2))
        else 0
      have hact : (8 : ZMod (3 ^ 2)).val % 9 = 2 ∨ (8 : ZMod (3 ^ 2)).val % 9 = 8 := by decide
      have hb0 : basePre3 2 8 = 2 := by decide
      have hb1 : basePre3 2 8 + fiberStep3 2 = 5 := by decide
      have hb2 : basePre3 2 8 + 2 * fiberStep3 2 = 8 := by decide
      simp only [hact, ↓reduceIte]
      rw [hb1, hb2, hb0, h3p_A2]
      have h28 : (2 : ZMod (3 ^ 2)) * 8 = 7 := by decide
      rw [h28, hY8, hY7]; ring
  intro u hu
  exact (unitDblRes_unique 2 (by decide) q hq0 hq1 _ (fun v => lam * phiRMS2EigenVec q v) hrec u hu).symm

/-- **Theorem 3.1 (`[MC1]` Exact Unconditional All-`k ≥ 2` `mod 3^k` RMS Coarse-Profile Tower `Φ_k`
& Exact `k = 2` Wave-29 Reconciliation)**:
1. **Order-Monotonicity, `1`-Homogeneity, & Nonnegativity (`∀ k ≥ 2, p ∈ (0, 1)`)**:
   `phiRMS k p` is nonnegative, `1`-homogeneous (`phiRMS k p (c • X) = c • phiRMS k p X`), and
   monotone on `{X ≥ 0 on U_3(k)}`;
2. **Exact Unconditional Fiber-RMS Dominance (`∀ m, d : ℕ, p ∈ (0, 1)`)**:
   At every level `L = m + 2 + d` and every coarse residue `u ∈ U_3(m + 2)`:
   - `rmsProfile m (d + 1) p u ≤ phiRMS (m + 2) p (rmsProfile m d p) u`;
   - Exact `L^2` conservation:
     `((2 * 3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ u ∈ unitSet3 (m + 2), rmsProfile m d p u ^ 2 = (3 / 2 : ℝ) * shellL2P3 1 p (m + 1 + d)`;
3. **Exact `k = 2` (`mod 9`) Closed-Form Eigenvector & Wave-29 Reconciliation (`∀ p ∈ (0, 1)`)**:
   With `q = 1 - p`, the explicit positive vector `phiRMS2EigenVec q` satisfies
   `∀ u ∈ U_3(2), 0 < phiRMS2EigenVec q u ∧ phiRMS 2 p (phiRMS2EigenVec q) u = √(3(1 - q + q^2)/(1 + q + q^2)) * phiRMS2EigenVec q u`! -/
theorem exact_mod_three_pow_k_rms_tower_and_monotone_shellL2_envelope :
    (∀ (k : ℕ), 2 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 →
      (∀ (X Y : ZMod (3 ^ k) → ℝ),
        (∀ u ∈ unitSet3 k, 0 ≤ X u) → (∀ u ∈ unitSet3 k, X u ≤ Y u) →
        ∀ u ∈ unitSet3 k, phiRMS k p X u ≤ phiRMS k p Y u) ∧
      (∀ (c : ℝ), 0 ≤ c → ∀ (X : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)),
        phiRMS k p (fun v => c * X v) u = c * phiRMS k p X u) ∧
      (∀ (X : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)), u ∈ unitSet3 k → 0 ≤ phiRMS k p X u)) ∧
    (∀ (m d : ℕ) (p : ℝ), 0 < p → p < 1 →
      (∀ u ∈ unitSet3 (m + 2),
        rmsProfile m (d + 1) p u ≤ phiRMS (m + 2) p (rmsProfile m d p) u) ∧
      ((2 * 3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ u ∈ unitSet3 (m + 2), rmsProfile m d p u ^ 2 =
        (3 / 2 : ℝ) * shellL2P3 1 p (m + 1 + d)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      let q := 1 - p
      ∀ u ∈ unitSet3 2,
        0 < phiRMS2EigenVec q u ∧
        phiRMS 2 p (phiRMS2EigenVec q) u =
          Real.sqrt (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) * phiRMS2EigenVec q u) := by
  refine ⟨fun k hk p hp0 hp1 => ⟨phiRMS_mono k hk p hp0 hp1, fun c hc X u => phiRMS_smul k p c hc X u,
    phiRMS_nonneg k hk p hp0 hp1⟩, ?_, ?_⟩
  · intro m d p hp0 hp1
    refine ⟨rmsProfile_dominance_step m d p hp0 hp1, ?_⟩
    have hsq : ∀ u ∈ unitSet3 (m + 2),
        rmsProfile m d p u ^ 2 =
          ((3 ^ d : ℝ)⁻¹) * ∑ y ∈ fiberSet3 m d u, deltaYP3 1 p (m + 1 + d) y ^ 2 := by
      intro u _
      unfold rmsProfile
      exact Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    rw [Finset.sum_congr rfl hsq, ← Finset.mul_sum,
      ← sum_unitSet3_fiberSet3 m d (fun y => deltaYP3 1 p (m + 1 + d) y ^ 2)]
    have htot : ∑ y ∈ unitSet3 (m + 1 + d + 1), deltaYP3 1 p (m + 1 + d) y ^ 2 =
        ∑ y : ZMod (3 ^ (m + 1 + d + 1)), deltaYP3 1 p (m + 1 + d) y ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      have hy0 : y.val % 3 = 0 := by
        by_contra hne; exact hy ((mem_unitSet3_iff (m + 1 + d + 1) y).mpr hne)
      rw [deltaYP3_zero_on_mul3 1 p (m + 1 + d) (by omega) y hy0]; ring
    rw [htot]
    unfold shellL2P3
    push_cast
    have hpow : (3 : ℝ) ^ (m + 1 + d + 1) = (3 : ℝ) * (3 : ℝ) ^ (m + 1) * (3 : ℝ) ^ d := by
      rw [pow_succ' (3 : ℝ) (m + 1 + d), pow_add (3 : ℝ) (m + 1) d]; ring
    rw [hpow]
    have h3m : (3 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h3m, h3d]
  · intro p hp0 hp1
    dsimp only
    set q := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    intro u hu
    refine ⟨?_, phiRMS2_closed_form_eigenvector p hp0 hp1 u hu⟩
    rw [mem_unitSet3_iff] at hu
    fin_cases u
    · exfalso; exact hu (by decide)
    · unfold phiRMS2EigenVec; change 0 < q ^ 2 * (1 + q); positivity
    · unfold phiRMS2EigenVec; change 0 < q * (1 + q); positivity
    · exfalso; exact hu (by decide)
    · unfold phiRMS2EigenVec; change 0 < q * (1 + q ^ 5); positivity
    · unfold phiRMS2EigenVec; change 0 < q ^ 3 * (1 + q); positivity
    · exfalso; exact hu (by decide)
    · unfold phiRMS2EigenVec; change 0 < q ^ 4 * (1 + q); positivity
    · unfold phiRMS2EigenVec; change 0 < 1 + q ^ 5; positivity

/-!
## Section 4: FORMAL BARRIER `#50` — Unconditional All-`k ≥ 2`, All-`p ∈ (0, 1)` `RMS > AM`
## Positivity Obstruction (`λ_k(p) > 1` Strictly at EVERY Finite Scale `mod 3^k`!)
-/

private lemma exists_min_on_nonempty_finset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨m, hm_mem, hm_le⟩
      by_cases hle : f a ≤ f m
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans hle (hm_le y hyt)
      · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · linarith
        · exact hm_le y hyt
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      rw [ht0]
      exact ⟨a, Finset.mem_singleton_self a, fun y hy => by rw [Finset.mem_singleton.mp hy]⟩

private lemma hP3_nonneg_and_unit_pos (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ N : ℕ, (∀ x : ZMod (3 ^ N), 0 ≤ hP3 v_min p N x) ∧
      (1 ≤ N → ∀ u ∈ unitSet3 N, 0 < hP3 v_min p N u) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  intro N
  induction N with
  | zero =>
    refine ⟨fun _ => by change (0 : ℝ) ≤ 1; norm_num, fun h => by omega⟩
  | succ N ih =>
    have hex_pos : ∃ x : ZMod (3 ^ N), 0 < hP3 v_min p N x := by
      cases N with
      | zero => exact ⟨0, by change (0 : ℝ) < 1; norm_num⟩
      | succ m =>
        have h1 : (1 : ZMod (3 ^ (m + 1))) ∈ unitSet3 (m + 1) := by
          have := two_pow_mem_unitSet3 (m + 1) 0 (by omega)
          simpa only [pow_zero] using this
        exact ⟨1, ih.2 (by omega) 1 h1⟩
    -- Since T_4 is a full single cycle on ZMod(3^N), resolventP3 q N (hP3 N) is STRICTLY POSITIVE everywhere!
    have hres_pos : ∀ z : ZMod (3 ^ N), 0 < resolventP3 q N (hP3 v_min p N) z := by
      rcases hex_pos with ⟨x0, hx0⟩
      intro z
      -- Both z and x0 are in the single T_4-orbit of 0!
      rcases (t4Iter3_zero_bijective N).2 z with ⟨iz, hiz⟩
      rcases (t4Iter3_zero_bijective N).2 x0 with ⟨ix, hix⟩
      dsimp only at hiz hix
      set r0 := (ix.val + 3 ^ N - iz.val) % 3 ^ N
      have hr0_lt : r0 < 3 ^ N := Nat.mod_lt _ (by positivity)
      have hr0_eq : t4Iter3 N r0 z = x0 := by
        rw [← hiz, ← t4Iter3_add, t4Iter3_mod_period N (r0 + iz.val) 0]
        have hmod : (r0 + iz.val) % 3 ^ N = ix.val % 3 ^ N := by
          have h1 : r0 + iz.val ≡ (ix.val + 3 ^ N - iz.val) + iz.val [MOD 3 ^ N] :=
            Nat.ModEq.add_right iz.val (Nat.mod_modEq _ (3 ^ N))
          have h2 : (ix.val + 3 ^ N - iz.val) + iz.val = ix.val + 3 ^ N := by
            have := iz.isLt; omega
          rw [h2] at h1
          change (r0 + iz.val) % 3 ^ N = (ix.val + 3 ^ N) % 3 ^ N at h1
          rw [h1, Nat.add_mod_right]
        rw [hmod, ← t4Iter3_mod_period N ix.val 0, hix]
      unfold resolventP3
      refine mul_pos (inv_pos.mpr (one_sub_q_sq_pow_pos q hq0 hq1 N)) ?_
      have hterm : 0 < (q ^ 2) ^ r0 * hP3 v_min p N (t4Iter3 N r0 z) := by
        rw [hr0_eq]; exact mul_pos (pow_pos (sq_pos_of_pos hq0) r0) hx0
      have hle : (q ^ 2) ^ r0 * hP3 v_min p N (t4Iter3 N r0 z) ≤
          ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * hP3 v_min p N (t4Iter3 N r z) :=
        Finset.single_le_sum
          (f := fun r => (q ^ 2) ^ r * hP3 v_min p N (t4Iter3 N r z))
          (fun r _ => mul_nonneg (pow_nonneg (sq_nonneg q) r) (ih.1 _))
          (Finset.mem_range.mpr hr0_lt)
      linarith
    have hunit : ∀ u ∈ unitSet3 (N + 1), 0 < hP3 v_min p (N + 1) u := by
      intro u hu
      have hu0 : u.val % 3 ≠ 0 := (mem_unitSet3_iff (N + 1) u).mp hu
      change 0 < liftEP3 v_min p N (resolventP3 q N (hP3 v_min p N)) u
      unfold liftEP3
      simp only [hu0, ↓reduceIte]
      split_ifs
      · exact mul_pos (by linarith) (hres_pos _)
      · exact mul_pos (by nlinarith) (hres_pos _)
    refine ⟨?_, fun _ => hunit⟩
    intro x
    by_cases hx0 : x.val % 3 = 0
    · rw [hP3_zero_on_mul3 v_min p (N + 1) (by omega) x hx0]
    · exact le_of_lt (hunit x ((mem_unitSet3_iff (N + 1) x).mpr hx0))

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
      calc r + ((q + 4 * j) % 3) * 3 ^ N
          < 3 ^ N + 2 * 3 ^ N := by nlinarith
        _ = 3 ^ (N + 1) := by rw [pow_succ' 3 N]; ring
    rw [Nat.mod_eq_of_lt hRHS_lt]
    have hsum : q * 3 ^ N + r + 4 * j * 3 ^ N =
        ((q + 4 * j) / 3) * 3 ^ (N + 1) + (r + ((q + 4 * j) % 3) * 3 ^ N) := by
      have hdm : q + 4 * j = 3 * ((q + 4 * j) / 3) + (q + 4 * j) % 3 :=
        (Nat.div_add_mod (q + 4 * j) 3).symm
      calc q * 3 ^ N + r + 4 * j * 3 ^ N
          = (q + 4 * j) * 3 ^ N + r := by ring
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

private lemma avgFiber3_t4Iter3 (N n : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) :
    avgFiber3 N (fun y => f (t4Iter3 (N + 1) n y)) x = avgFiber3 N f (t4Iter3 N n x) := by
  induction n generalizing x with
  | zero => simp [t4Iter3]
  | succ n ih =>
    unfold t4Iter3 at ih ⊢
    have h2 : (t4Map3 N)^[n + 1] x = (t4Map3 N)^[n] (t4Map3 N x) := Function.iterate_succ_apply _ n x
    rw [h2, ← ih (t4Map3 N x), ← avgFiber3_t4Map3 N (fun y => f ((t4Map3 (N + 1))^[n] y)) x]
    apply congrFun (congrArg (avgFiber3 N) _) x
    funext y; rw [Function.iterate_succ_apply]

private lemma avgFiber3_resolventP3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) :
    avgFiber3 N (resolventP3 q (N + 1) f) x = resolventP3 q N (avgFiber3 N f) x := by
  have h1 : ∀ z : ZMod (3 ^ N),
      avgFiber3 N (resolventP3 q (N + 1) f) z -
        q ^ 2 * avgFiber3 N (resolventP3 q (N + 1) f) (t4Map3 N z) = avgFiber3 N f z := by
    intro z
    rw [← avgFiber3_t4Map3 N (resolventP3 q (N + 1) f) z]
    unfold avgFiber3
    have hfac : q ^ 2 * ((3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          resolventP3 q (N + 1) f (t4Map3 (N + 1) (((z.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))))) =
        (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          q ^ 2 * resolventP3 q (N + 1) f (t4Map3 (N + 1) (((z.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by
      rw [← Finset.mul_sum]; ring
    rw [hfac, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
    exact resolventP3_eq q hq0 hq1 (N + 1) f _
  -- Unique solution to (I - q^2 T_4) G = avgFiber3 f on ZMod(3^N)
  have huniq : ∀ G : ZMod (3 ^ N) → ℝ,
      (∀ z : ZMod (3 ^ N), G z - q ^ 2 * G (t4Map3 N z) = avgFiber3 N f z) →
      G x = resolventP3 q N (avgFiber3 N f) x := by
    intro G hG
    have htele : ∀ n : ℕ, G x - (q ^ 2) ^ n * G (t4Iter3 N n x) =
        ∑ r ∈ Finset.range n, (q ^ 2) ^ r * avgFiber3 N f (t4Iter3 N r x) := by
      intro n; induction n with
      | zero => simp [t4Iter3]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hstep := hG (t4Iter3 N n x)
        have hnext : t4Map3 N (t4Iter3 N n x) = t4Iter3 N (n + 1) x := by
          unfold t4Iter3; rw [Function.iterate_succ_apply']
        rw [hnext] at hstep
        rw [pow_succ (q ^ 2) n]
        linear_combination (q ^ 2) ^ n * hstep
    have hP := htele (3 ^ N)
    rw [t4Iter3_period N x] at hP
    have hden_ne : 1 - (q ^ 2) ^ (3 ^ N) ≠ 0 := ne_of_gt (one_sub_q_sq_pow_pos q hq0 hq1 N)
    unfold resolventP3
    have hmul : (1 - (q ^ 2) ^ (3 ^ N)) * G x =
        ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * avgFiber3 N f (t4Iter3 N r x) := by linarith
    rw [← hmul, inv_mul_cancel_left₀ hden_ne]
  exact huniq (avgFiber3 N (resolventP3 q (N + 1) f)) h1

private lemma avgFiber3_liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ)
    (U : ZMod (3 ^ (N + 1)) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    avgFiber3 (N + 1) (liftEP3 v_min p (N + 1) U) y = liftEP3 v_min p N (avgFiber3 N U) y := by
  have hy_mod : ∀ j : ℕ, (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 = y.val % 3 := by
    intro j
    have h3 : 3 ∣ 3 ^ (N + 2) := dvd_pow_self 3 (by omega)
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3]
    have haux : ∀ a : ℕ, (a + j * 3 ^ (N + 1)) % 3 = a % 3 := by
      intro a
      rw [pow_succ' 3 N, show a + j * (3 * 3 ^ N) = a + 3 * (j * 3 ^ N) by ring,
        Nat.add_mul_mod_self_left]
    exact haux y.val
  unfold avgFiber3 liftEP3
  by_cases hy0 : y.val % 3 = 0
  · simp only [hy0, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun j _ => by rw [hy_mod j]; simp only [hy0, ↓reduceIte]),
      mul_zero]
  · have hbranch : ∀ (e : ℕ) (c : ℝ), (2 ^ e * y.val) % 3 = 1 →
        (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          c * U ((((2 : ZMod (3 ^ (N + 2))) ^ e *
            ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
        c * ((3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3,
          U (((((((2 : ZMod (3 ^ (N + 1))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val +
            j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) := by
      intro e c hact
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (3 : ℝ)⁻¹ c, mul_assoc]
      congr 2
      have hpos_z : 1 ≤ 2 ^ e * y.val := by omega
      set m := (2 ^ e * y.val - 1) / 3
      have h3m : 3 * m = 2 ^ e * y.val - 1 := by dsimp only [m]; omega
      set r := m % 3 ^ N
      set q := m / 3 ^ N
      have hdm : m = q * 3 ^ N + r := by
        dsimp only [q, r]; have := Nat.div_add_mod m (3 ^ N); linarith
      have hr_eq : ((((2 : ZMod (3 ^ (N + 1))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val = r := by
        have hz : (2 : ZMod (3 ^ (N + 1))) ^ e * y - 1 =
            ((3 * m : ℕ) : ZMod (3 ^ (N + 1))) := by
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
            have hle := Nat.mul_le_mul_left (2 ^ e) (Nat.le_add_right y.val (j * 3 ^ (N + 1)))
            omega
          rw [hnat, Nat.cast_sub hge1]
          push_cast; ring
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
          calc r + ((q + 2 ^ e * j) % 3) * 3 ^ N
              < 3 ^ N + 2 * 3 ^ N := by nlinarith
            _ = 3 ^ (N + 1) := by rw [pow_succ' 3 N]; ring
        rw [Nat.mod_eq_of_lt hRHS_lt]
        have hsum : q * 3 ^ N + r + 2 ^ e * j * 3 ^ N =
            ((q + 2 ^ e * j) / 3) * 3 ^ (N + 1) + (r + ((q + 2 ^ e * j) % 3) * 3 ^ N) := by
          have hdm3 : q + 2 ^ e * j = 3 * ((q + 2 ^ e * j) / 3) + (q + 2 ^ e * j) % 3 :=
            (Nat.div_add_mod (q + 2 ^ e * j) 3).symm
          calc q * 3 ^ N + r + 2 ^ e * j * 3 ^ N
              = (q + 2 ^ e * j) * 3 ^ N + r := by ring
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

private lemma avgFiber3_hP3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (N : ℕ) (x : ZMod (3 ^ N)), avgFiber3 N (hP3 v_min p (N + 1)) x = hP3 v_min p N x := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  intro N; induction N with
  | zero =>
    intro x
    have hx : x = 0 := ZMod.val_injective 1 (by have := x.val_lt; have h0 : (0 : ZMod 1).val = 0 := rfl; omega)
    subst hx
    have h0 : hP3 v_min p 0 0 = 1 := rfl
    rw [h0]
    unfold avgFiber3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    have hres0 : resolventP3 q 0 (hP3 v_min p 0) 0 = (1 - q ^ 2)⁻¹ := by
      unfold resolventP3; simp [hP3]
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
      have h10 : (1 : ZMod 3).val % 3 ≠ 0 := by decide
      have h20 : (2 : ZMod 3).val % 3 ≠ 0 := by decide
      have h1v : (1 : ZMod 3).val = 1 := by decide
      have h2v : (2 : ZMod 3).val = 2 := by decide
      simp only [h10, h20, ↓reduceIte]
      simp only [h1v, h2v]
      have hres_sub : ∀ z : ZMod 1, resolventP3 q 0 (hP3 v_min p 0) z = (1 - q ^ 2)⁻¹ := fun z => by
        have hz0 : z = 0 := ZMod.val_injective 1 (by have := z.val_lt; have h0' : (0 : ZMod 1).val = 0 := rfl; omega)
        rw [hz0, hres0]
      simp only [hres_sub]
      have hne : 1 - q ^ 2 ≠ 0 := by dsimp only [q]; nlinarith
      have h2p : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
        have := two_pow_mod3_ne_zero v_min; omega
      rcases h2p with h | h
      · have ha1 : (2 ^ v_min * 1) % 3 = 1 := by rw [mul_one, h]
        have ha2 : (2 ^ v_min * 2) % 3 ≠ 1 := by rw [Nat.mul_mod, h]; decide
        simp only [ha1, ha2, ↓reduceIte]
        have hp_eq : p = 1 - q := by dsimp only [q]; ring
        rw [hp_eq]; field_simp [hne]; ring
      · have ha1 : (2 ^ v_min * 1) % 3 ≠ 1 := by rw [mul_one, h]; decide
        have ha2 : (2 ^ v_min * 2) % 3 = 1 := by rw [Nat.mul_mod, h]
        simp only [ha1, ha2, ↓reduceIte]
        have hp_eq : p = 1 - q := by dsimp only [q]; ring
        rw [hp_eq]; field_simp [hne]; ring
    rw [hv0, zero_add, h12]; norm_num
  | succ N ih =>
    intro y
    change avgFiber3 (N + 1) (liftEP3 v_min p (N + 1) (resolventP3 q (N + 1) (hP3 v_min p (N + 1)))) y =
      liftEP3 v_min p N (resolventP3 q N (hP3 v_min p N)) y
    rw [avgFiber3_liftEP3 v_min p N]
    congr 1; funext z
    rw [avgFiber3_resolventP3 q hq0 hq1 N (hP3 v_min p (N + 1)) z]
    congr 1; funext w; exact ih w

private lemma perronZP3_am_fixed_point (k : ℕ) (hk : 2 ≤ k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ u ∈ unitSet3 k,
      perronZP3 p k u = unitDblRes k (1 - p) (fun v =>
        if v.val % 9 = 2 ∨ v.val % 9 = 8 then
          (3 * p) * amTriple (perronZP3 p k (basePre3 k v))
            (perronZP3 p k (basePre3 k v + fiberStep3 k))
            (perronZP3 p k (basePre3 k v + 2 * fiberStep3 k))
        else 0) u := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  apply unitDblRes_unique k (by omega) q hq0 hq1 _ (perronZP3 p k)
  intro v hv
  have hk_eq : k = (k - 1) + 1 := by omega
  have h2t := liftEP3_two_term_eq 1 p hp0 hp1 (k - 1) (hP3 1 p (k - 1))
  -- Apply h2t to v (transporting across k = (k - 1) + 1 via cases k)
  cases k with
  | zero => omega
  | succ m =>
    have hm1 : 1 ≤ m := by omega
    have h2m := liftEP3_two_term_eq 1 p hp0 hp1 m (hP3 1 p m) v
    change hP3 1 p (m + 1) v - q * hP3 1 p (m + 1) (2 * v) = _ at h2m
    unfold perronZP3
    have hscale : (2 / 3 : ℝ) * hP3 1 p (m + 1) v - q * ((2 / 3 : ℝ) * hP3 1 p (m + 1) (2 * v)) =
        (2 / 3 : ℝ) * (hP3 1 p (m + 1) v - q * hP3 1 p (m + 1) (2 * v)) := by ring
    rw [hscale, h2m]
    by_cases hact : v.val % 9 = 2 ∨ v.val % 9 = 8
    · simp only [hact, ↓reduceIte]
      have h2v : (2 ^ 1 * v.val) % 3 = 1 := by omega
      simp only [h2v, ↓reduceIte]
      set pre := ((((2 : ZMod (3 ^ (m + 1))) ^ 1 * v - 1).val / 3 : ℕ) : ZMod (3 ^ m))
      have havg := (avgFiber3_hP3 1 p hp0 hp1 m pre).symm
      rw [havg]
      unfold avgFiber3 amTriple
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
      have hpre_val : pre.val = ((2 * v.val - 1) / 3) % 3 ^ m := by
        dsimp only [pre]
        have hpos : 1 ≤ 2 * v.val := by omega
        have heq : (2 : ZMod (3 ^ (m + 1))) ^ 1 * v - 1 =
            ((2 * v.val - 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
          rw [pow_one, Nat.cast_sub hpos]
          conv_lhs => rw [← ZMod.natCast_zmod_val v]
          push_cast; rfl
        rw [ZMod.val_natCast, heq, ZMod.val_natCast]
        have h3div : 3 * ((2 * v.val - 1) / 3) = 2 * v.val - 1 := by omega
        have haux : ∀ a : ℕ, (3 * a % 3 ^ (m + 1)) / 3 = a % 3 ^ m := fun a => by
          rw [pow_succ' 3 m, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
        conv_lhs => rw [← h3div]
        rw [haux, Nat.mod_mod]
      have hpt : ∀ j : ℕ, (((pre.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
          basePre3 (m + 1) v + (j : ZMod (3 ^ (m + 1))) * fiberStep3 (m + 1) := by
        intro j; unfold basePre3 fiberStep3
        simp only [Nat.add_sub_cancel, hpre_val]; push_cast; rfl
      rw [hpt 0, hpt 1, hpt 2]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
      ring
    · simp only [hact, ↓reduceIte]
      by_cases h2v : (2 ^ 1 * v.val) % 3 = 1
      · have hv5 : v.val % 9 = 5 := by omega
        simp only [h2v, ↓reduceIte]
        have hpre0 : ((((2 : ZMod (3 ^ (m + 1))) ^ 1 * v - 1).val / 3 : ℕ) : ZMod (3 ^ m)).val % 3 = 0 := by
          have hpos : 1 ≤ 2 * v.val := by omega
          have heq : (2 : ZMod (3 ^ (m + 1))) ^ 1 * v - 1 =
              ((2 * v.val - 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
            rw [pow_one, Nat.cast_sub hpos]
            conv_lhs => rw [← ZMod.natCast_zmod_val v]
            push_cast; rfl
          rw [ZMod.val_natCast, heq, ZMod.val_natCast]
          have h3div : 3 * ((2 * v.val - 1) / 3) = 2 * v.val - 1 := by omega
          have haux : ∀ a : ℕ, (3 * a % 3 ^ (m + 1)) / 3 = a % 3 ^ m := fun a => by
            rw [pow_succ' 3 m, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
          rw [← h3div, haux, Nat.mod_mod,
            Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
          omega
        rw [hP3_zero_on_mul3 1 p m hm1 _ hpre0]; ring
      · simp only [h2v, ↓reduceIte]; ring

private lemma shellL2P3_pos_all_k (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ m : ℕ, 0 < shellL2P3 1 p (m + 1) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  intro m; induction m with
  | zero =>
    -- Base case m = 0: hP3 1 p 2 7 = q^2 * hP3 1 p 2 1 < hP3 1 p 2 1, yet projMod3 1 7 = projMod3 1 1!
    have h75 := liftEP3_two_term_eq 1 p hp0 hp1 1 (hP3 1 p 1) (7 : ZMod 9)
    have h51 := liftEP3_two_term_eq 1 p hp0 hp1 1 (hP3 1 p 1) (5 : ZMod 9)
    change hP3 1 p 2 7 - q * hP3 1 p 2 (2 * 7) = _ at h75
    change hP3 1 p 2 5 - q * hP3 1 p 2 (2 * 5) = _ at h51
    have hnot7 : (2 ^ 1 * (7 : ZMod 9).val) % 3 ≠ 1 := by decide
    have hact5 : (2 ^ 1 * (5 : ZMod 9).val) % 3 = 1 := by decide
    have h27 : (2 : ZMod 9) * 7 = 5 := by decide
    have h25 : (2 : ZMod 9) * 5 = 1 := by decide
    have hpre5 : ((((2 : ZMod 9) ^ 1 * 5 - 1).val / 3 : ℕ) : ZMod 3) = 0 := by decide
    simp only [hnot7, h27, ↓reduceIte] at h75
    simp only [hact5, h25, hpre5, ↓reduceIte] at h51
    rw [hP3_zero_on_mul3 1 p 1 (by decide) 0 (by decide), mul_zero] at h51
    have h7_eq : hP3 1 p 2 7 = q ^ 2 * hP3 1 p 2 1 := by linear_combination h75 + q * h51
    have h1_pos : 0 < hP3 1 p 2 1 :=
      (hP3_nonneg_and_unit_pos 1 p hp0 hp1 2).2 (by decide) 1 (by rw [mem_unitSet3_iff]; decide)
    have hq2_lt : q ^ 2 < 1 := by nlinarith
    have h7_lt : hP3 1 p 2 7 < hP3 1 p 2 1 := by rw [h7_eq]; nlinarith
    have hproj_eq : projMod3 1 (7 : ZMod 9) = projMod3 1 (1 : ZMod 9) := by decide
    have hne : deltaYP3 1 p 1 (7 : ZMod 9) ≠ 0 ∨ deltaYP3 1 p 1 (1 : ZMod 9) ≠ 0 := by
      by_contra hall
      have h70 : deltaYP3 1 p 1 (7 : ZMod 9) = 0 := by
        by_contra h; exact hall (Or.inl h)
      have h10 : deltaYP3 1 p 1 (1 : ZMod 9) = 0 := by
        by_contra h; exact hall (Or.inr h)
      unfold deltaYP3 at h70 h10
      rw [hproj_eq] at h70
      linarith
    unfold shellL2P3
    refine mul_pos (by positivity) ?_
    rcases hne with h7ne | h1ne
    · have hpos7 : 0 < deltaYP3 1 p 1 (7 : ZMod 9) ^ 2 := sq_pos_of_ne_zero h7ne
      have hle : deltaYP3 1 p 1 (7 : ZMod 9) ^ 2 ≤ ∑ x : ZMod (3 ^ 2), deltaYP3 1 p 1 x ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      linarith
    · have hpos1 : 0 < deltaYP3 1 p 1 (1 : ZMod 9) ^ 2 := sq_pos_of_ne_zero h1ne
      have hle : deltaYP3 1 p 1 (1 : ZMod 9) ^ 2 ≤ ∑ x : ZMod (3 ^ 2), deltaYP3 1 p 1 x ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      linarith
  | succ m ih =>
    rw [shellL2P3_eq_resolventEnergyP3 1 p hp0 hp1 (m + 1) (by omega)]
    refine mul_pos (by positivity) ?_
    unfold resolventEnergyP3
    refine mul_pos (by positivity) ?_
    by_contra hle
    have hsum0 : ∑ x : ZMod (3 ^ (m + 2)), deltaUP3 1 p (m + 1) x ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hU0 : ∀ x : ZMod (3 ^ (m + 2)), deltaUP3 1 p (m + 1) x = 0 := by
      intro x
      have hx2 : deltaUP3 1 p (m + 1) x ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 x (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp hx2
    have hf0 : ∀ x : ZMod (3 ^ (m + 2)), deltaYP3 1 p (m + 1) x = 0 := by
      intro x
      have hr := resolventP3_eq q hq0 hq1 (m + 2) (deltaYP3 1 p (m + 1)) x
      change deltaUP3 1 p (m + 1) x - q ^ 2 * deltaUP3 1 p (m + 1) (t4Map3 (m + 2) x) =
        deltaYP3 1 p (m + 1) x at hr
      rw [hU0 x, hU0 _] at hr; linarith
    have hsh0 : shellL2P3 1 p (m + 1) = 0 := by
      unfold shellL2P3
      rw [Finset.sum_eq_zero (fun x _ => by rw [hf0 x]; ring), mul_zero]
    linarith

private lemma amTriple_le_rmsTriple (a b c : ℝ) : amTriple a b c ≤ rmsTriple a b c := by
  unfold amTriple rmsTriple
  have hsq : ((a + b + c) / 3) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) / 3 := by
    have hid : (a ^ 2 + b ^ 2 + c ^ 2) / 3 - ((a + b + c) / 3) ^ 2 =
        ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 9 := by ring
    have hnn : 0 ≤ ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 9 := by positivity
    linarith
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)

private lemma amTriple_lt_rmsTriple_of_ne (a b c : ℝ) (hne : ¬(a = b ∧ b = c)) :
    amTriple a b c < rmsTriple a b c := by
  unfold amTriple rmsTriple
  have hstrict : ((a + b + c) / 3) ^ 2 < (a ^ 2 + b ^ 2 + c ^ 2) / 3 := by
    have hid : (a ^ 2 + b ^ 2 + c ^ 2) / 3 - ((a + b + c) / 3) ^ 2 =
        ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 9 := by ring
    have hpos : 0 < (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by
      by_cases hab : a = b
      · have hbc : b ≠ c := fun h => hne ⟨hab, h⟩
        have : 0 < (b - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hbc)
        nlinarith [sq_nonneg (a - b), sq_nonneg (c - a)]
      · have : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
        nlinarith [sq_nonneg (b - c), sq_nonneg (c - a)]
    linarith
  have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hstrict
  rw [Real.sqrt_sq_eq_abs] at hrt
  exact lt_of_le_of_lt (le_abs_self _) hrt

/-- **Theorem 4.1 (FORMAL BARRIER `#50` — Unconditional All-`k ≥ 2`, All-`p ∈ (0, 1)` `RMS > AM`
Positivity Obstruction)**:
For EVERY finite scale `k ≥ 2` (`mod 9, 27, 81, 243, 729, ...`) and EVERY `p ∈ (0, 1)` (hence EVERY
`γ : ℝ`, including ALL `γ > 0` and Tao's `γ = 1`!):
1. **Strict Positivity of `perronZP3 p k` & Non-Vanishing of `shellL2P3 1 p (k - 1)`**:
   `∀ u ∈ U_3(k), 0 < perronZP3 p k u` AND `0 < shellL2P3 1 p (k - 1)`;
2. **Strict Pointwise `RMS > AM` Expansion**:
   `∀ u ∈ U_3(k), perronZP3 p k u < phiRMS k p (perronZP3 p k) u`;
3. **Uniform Expansion Margin `ε > 0` & Exponential Growth**:
   `∃ ε > 0`, such that:
   - `∀ u ∈ U_3(k), (1 + ε) * perronZP3 p k u ≤ phiRMS k p (perronZP3 p k) u`,
   - `∀ n : ℕ, ∀ u ∈ U_3(k), (1 + ε) ^ n * perronZP3 p k u ≤ (phiRMS k p)^[n] (perronZP3 p k) u`,
   - **Universal Collatz–Wielandt No-Go (`λ_k(p) > 1` STRICTLY)**:
     For ANY `λ : ℝ` and ANY positive vector `v : ZMod (3 ^ k) → ℝ` (`∀ u ∈ U_3(k), 0 < v u`) with
     `∀ u ∈ U_3(k), phiRMS k p v u ≤ λ * v u`, we MUST have **`1 + ε ≤ λ` (hence `1 < λ` strictly)**!
   - **Universal `L^2`-Norm No-Go (`‖Φ_k‖_{L^2 → L^2} > 1` STRICTLY)**:
     For ANY `C : ℝ`, if `∀ X, (∀ u ∈ U_3(k), 0 ≤ X u) → ∑ u ∈ U_3(k), phiRMS k p X u ^ 2 ≤ C * ∑ u ∈ U_3(k), X u ^ 2`,
     then **`(1 + ε) ^ 2 ≤ C` (hence `1 < C` strictly)**! -/
theorem formal_barrier_50_unconditional_all_k_all_p_rms_gt_am_obstruction :
    ∀ (k : ℕ), 2 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 →
      (∀ u ∈ unitSet3 k, 0 < perronZP3 p k u) ∧
      0 < shellL2P3 1 p (k - 1) ∧
      (∀ u ∈ unitSet3 k, perronZP3 p k u < phiRMS k p (perronZP3 p k) u) ∧
      (∃ ε : ℝ, 0 < ε ∧
        (∀ u ∈ unitSet3 k, (1 + ε) * perronZP3 p k u ≤ phiRMS k p (perronZP3 p k) u) ∧
        (∀ (n : ℕ) (u : ZMod (3 ^ k)), u ∈ unitSet3 k →
          (1 + ε) ^ n * perronZP3 p k u ≤ (phiRMS k p)^[n] (perronZP3 p k) u) ∧
        (∀ (lam : ℝ) (v : ZMod (3 ^ k) → ℝ),
          (∀ u ∈ unitSet3 k, 0 < v u) →
          (∀ u ∈ unitSet3 k, phiRMS k p v u ≤ lam * v u) →
          1 + ε ≤ lam ∧ 1 < lam) ∧
        (∀ C : ℝ,
          (∀ X : ZMod (3 ^ k) → ℝ, (∀ u ∈ unitSet3 k, 0 ≤ X u) →
            ∑ u ∈ unitSet3 k, phiRMS k p X u ^ 2 ≤ C * ∑ u ∈ unitSet3 k, X u ^ 2) →
          (1 + ε) ^ 2 ≤ C ∧ 1 < C)) := by
  intro k hk p hp0 hp1
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  set z := perronZP3 p k
  have hz_pos : ∀ u ∈ unitSet3 k, 0 < z u := by
    intro u hu; unfold z perronZP3
    exact mul_pos (by norm_num) ((hP3_nonneg_and_unit_pos 1 p hp0 hp1 k).2 (by omega) u hu)
  have hsh_pos : 0 < shellL2P3 1 p (k - 1) := by
    have h := shellL2P3_pos_all_k p hp0 hp1 (k - 2)
    simpa only [show k - 2 + 1 = k - 1 by omega] using h
  -- Prove there exists an active u0 ∈ unitSet3 k (u0.val % 9 ∈ {2, 8}) whose 3-fiber is non-constant!
  have hex_nonconst : ∃ u0 ∈ unitSet3 k, (u0.val % 9 = 2 ∨ u0.val % 9 = 8) ∧
      ¬(z (basePre3 k u0) = z (basePre3 k u0 + fiberStep3 k) ∧
        z (basePre3 k u0 + fiberStep3 k) = z (basePre3 k u0 + 2 * fiberStep3 k)) := by
    cases k with
    | zero => omega
    | succ m =>
      have hm1 : 1 ≤ m := by omega
      -- First find w ∈ unitSet3 m where z is non-constant on {w, w + 3^m, w + 2*3^m}
      have hex_w : ∃ w ∈ unitSet3 m,
          ¬(hP3 1 p (m + 1) ((w.val : ZMod (3 ^ (m + 1)))) =
              hP3 1 p (m + 1) (((w.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) ∧
            hP3 1 p (m + 1) (((w.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
              hP3 1 p (m + 1) (((w.val + 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))) := by
        by_contra hall
        -- If constant on every unit fiber, then deltaYP3 1 p m = 0 everywhere, contradicting hsh_pos!
        have hconst : ∀ w ∈ unitSet3 m,
            hP3 1 p (m + 1) ((w.val : ZMod (3 ^ (m + 1)))) =
              hP3 1 p (m + 1) (((w.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) ∧
            hP3 1 p (m + 1) (((w.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
              hP3 1 p (m + 1) (((w.val + 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
          intro w hw; by_contra hnc; exact hall ⟨w, hw, hnc⟩
        have hdelta0 : ∀ y : ZMod (3 ^ (m + 1)), deltaYP3 1 p m y = 0 := by
          intro y
          by_cases hy0 : y.val % 3 = 0
          · exact deltaYP3_zero_on_mul3 1 p m hm1 y hy0
          · set w := projMod3 m y
            have hw_mem : w ∈ unitSet3 m := by
              rw [mem_unitSet3_iff]; dsimp only [w]; rw [projMod3_mod3_eq m hm1 y]; exact hy0
            have hc := hconst w hw_mem
            have havg := avgFiber3_hP3 1 p hp0 hp1 m w
            unfold avgFiber3 at havg
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_zero, zero_add] at havg
            simp only [zero_mul, add_zero, one_mul] at havg
            have hval0 : hP3 1 p (m + 1) ((w.val : ZMod (3 ^ (m + 1)))) = hP3 1 p m w := by
              linarith [hc.1, hc.2, havg]
            have hw_val : w.val = y.val % 3 ^ m := by
              have heq : projMod3 m y = (y.val : ZMod (3 ^ m)) := by
                unfold projMod3
                conv_lhs => rw [← ZMod.natCast_zmod_val y]
                rw [map_natCast]
              dsimp only [w]; rw [heq, ZMod.val_natCast]
            have hq_lt : y.val / 3 ^ m < 3 := by
              have hlt := y.val_lt
              have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
              exact Nat.div_lt_of_lt_mul (by linarith)
            have hy_eq : y = ((w.val + (y.val / 3 ^ m) * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
              apply ZMod.val_injective (3 ^ (m + 1))
              have hdm : w.val + (y.val / 3 ^ m) * 3 ^ m = y.val := by
                rw [hw_val]; have := Nat.div_add_mod y.val (3 ^ m); linarith
              rw [hdm, ZMod.val_natCast, Nat.mod_eq_of_lt y.val_lt]
            unfold deltaYP3; change hP3 1 p (m + 1) y - hP3 1 p m w = 0
            rw [hy_eq]
            rcases nat_cases_lt_three _ hq_lt with h0 | h1 | h2
            · rw [h0, zero_mul, add_zero]; linarith
            · rw [h1, one_mul]; linarith [hc.1, hval0]
            · rw [h2]; linarith [hc.1, hc.2, hval0]
        have hsh0 : shellL2P3 1 p m = 0 := by
          unfold shellL2P3; rw [Finset.sum_eq_zero (fun y _ => by rw [hdelta0 y]; ring), mul_zero]
        have hsh_pos' : 0 < shellL2P3 1 p m := by simpa only [Nat.add_sub_cancel] using hsh_pos
        linarith
      rcases hex_w with ⟨w, hw_mem, hw_nc⟩
      have hw_ne0 : w.val % 3 ≠ 0 := (mem_unitSet3_iff m w).mp hw_mem
      set u0 := branchEmbThree 1 m w
      have hpow : (2 : ZMod (3 ^ (m + 1))) * u0 = ((3 * w.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
        dsimp only [u0]; unfold branchEmbThree
        rw [pow_one, ← mul_assoc, two_mul_inv2Three, one_mul]
      have hlt : 3 * w.val + 1 < 3 ^ (m + 1) := by have := w.val_lt; rw [pow_succ']; omega
      have h9dvd : 9 ∣ 3 ^ (m + 1) := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
      have h2u_mod9 : (2 * u0.val) % 9 = (3 * w.val + 1) % 9 := by
        have hL : ((2 : ZMod (3 ^ (m + 1))) * u0).val % 9 = (2 * u0.val) % 9 := by
          have heq : (2 : ZMod (3 ^ (m + 1))) * u0 = ((2 * u0.val : ℕ) : ZMod (3 ^ (m + 1))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val u0]
            push_cast; rfl
          rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h9dvd]
        rw [← hL, hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hu0_act : u0.val % 9 = 2 ∨ u0.val % 9 = 8 := by omega
      have hu0_mem : u0 ∈ unitSet3 (m + 1) := by rw [mem_unitSet3_iff]; omega
      have hbase_eq : basePre3 (m + 1) u0 = (w.val : ZMod (3 ^ (m + 1))) := by
        unfold basePre3
        simp only [Nat.add_sub_cancel]
        have hpos : 1 ≤ 2 * u0.val := by omega
        have h2u_eq : (2 * u0.val - 1) / 3 % 3 ^ m = w.val := by
          have h2u_mod : (2 * u0.val) % 3 ^ (m + 1) = 3 * w.val + 1 := by
            have heq : (2 : ZMod (3 ^ (m + 1))) * u0 = ((2 * u0.val : ℕ) : ZMod (3 ^ (m + 1))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val u0]
              push_cast; rfl
            have hv := congrArg ZMod.val (heq.symm.trans hpow)
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv; exact hv
          have h3div : 3 * ((2 * u0.val - 1) / 3) + 1 = 2 * u0.val := by omega
          have h3mod : (3 * ((2 * u0.val - 1) / 3)) % 3 ^ (m + 1) = 3 * w.val := by
            have hlt3 : 3 * w.val < 3 ^ (m + 1) := by omega
            have hcast : ((3 * ((2 * u0.val - 1) / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
                ((3 * w.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
              apply ZMod.val_injective (3 ^ (m + 1))
              rw [ZMod.val_natCast, ZMod.val_natCast, h3div, h2u_mod, Nat.mod_eq_of_lt hlt]
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
            have hc := add_right_cancel hcast
            have hv := congrArg ZMod.val hc
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt3] at hv; exact hv
          have hdiv3 : ∀ a b : ℕ, (3 * a) % 3 ^ (m + 1) = 3 * b → a % 3 ^ m = b := by
            intro a b hab
            rw [pow_succ' 3 m, Nat.mul_mod_mul_left] at hab; omega
          exact hdiv3 _ _ h3mod
        rw [h2u_eq]
      refine ⟨u0, hu0_mem, hu0_act, ?_⟩
      intro hceq
      have h1 : basePre3 (m + 1) u0 + fiberStep3 (m + 1) =
          ((w.val + 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
        rw [hbase_eq]; unfold fiberStep3; simp only [Nat.add_sub_cancel]; push_cast; rfl
      have h2 : basePre3 (m + 1) u0 + 2 * fiberStep3 (m + 1) =
          ((w.val + 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
        rw [hbase_eq]; unfold fiberStep3; simp only [Nat.add_sub_cancel]; push_cast; rfl
      rw [h1, h2, hbase_eq] at hceq
      unfold z perronZP3 at hceq
      exact hw_nc ⟨by linarith [hceq.1], by linarith [hceq.2]⟩
  -- Now prove strict pointwise expansion z u < phiRMS k p z u via strict positivity of unitDblRes!
  have hstrict : ∀ u ∈ unitSet3 k, z u < phiRMS k p z u := by
    set rhsRMS : ZMod (3 ^ k) → ℝ := fun v =>
      if v.val % 9 = 2 ∨ v.val % 9 = 8 then
        (3 * p) * rmsTriple (z (basePre3 k v)) (z (basePre3 k v + fiberStep3 k))
          (z (basePre3 k v + 2 * fiberStep3 k))
      else 0
    set rhsAM : ZMod (3 ^ k) → ℝ := fun v =>
      if v.val % 9 = 2 ∨ v.val % 9 = 8 then
        (3 * p) * amTriple (z (basePre3 k v)) (z (basePre3 k v + fiberStep3 k))
          (z (basePre3 k v + 2 * fiberStep3 k))
      else 0
    have hdiff_nn : ∀ v ∈ unitSet3 k, 0 ≤ rhsRMS v - rhsAM v := by
      intro v _
      dsimp only [rhsRMS, rhsAM]
      split_ifs
      · have hle := amTriple_le_rmsTriple (z (basePre3 k v))
          (z (basePre3 k v + fiberStep3 k)) (z (basePre3 k v + 2 * fiberStep3 k))
        have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 3 * p)
        linarith
      · linarith
    have hdiff_pos : ∃ v ∈ unitSet3 k, 0 < rhsRMS v - rhsAM v := by
      rcases hex_nonconst with ⟨u0, hu0_mem, hu0_act, hu0_nc⟩
      refine ⟨u0, hu0_mem, ?_⟩
      dsimp only [rhsRMS, rhsAM]
      simp only [hu0_act, ↓reduceIte]
      have hlt := amTriple_lt_rmsTriple_of_ne _ _ _ hu0_nc
      have hmul := mul_lt_mul_of_pos_left hlt (by linarith : 0 < 3 * p)
      linarith
    intro u hu
    have hpos := unitDblRes_strict_pos k (by omega) q hq0 hq1 (fun v => rhsRMS v - rhsAM v)
      hdiff_nn hdiff_pos u hu
    rw [unitDblRes_sub] at hpos
    have hz_eq := perronZP3_am_fixed_point k hk p hp0 hp1 u hu
    change z u = unitDblRes k q rhsAM u at hz_eq
    change 0 < phiRMS k p z u - unitDblRes k q rhsAM u at hpos
    linarith
  -- Extract uniform margin ε > 0 via exists_min_on_nonempty_finset on unitSet3 k
  have hne_unit : (unitSet3 k).Nonempty := by
    have h1 : (1 : ZMod (3 ^ k)) ∈ unitSet3 k := by
      have := two_pow_mem_unitSet3 k 0 (by omega)
      simpa only [pow_zero] using this
    exact ⟨1, h1⟩
  rcases exists_min_on_nonempty_finset (unitSet3 k) hne_unit (fun u => phiRMS k p z u / z u - 1)
    with ⟨umin, humin_mem, humin_le⟩
  set ε := phiRMS k p z umin / z umin - 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have h1 := hstrict umin humin_mem
    have h2 := hz_pos umin humin_mem
    have hgt : 1 < phiRMS k p z umin / z umin := (one_lt_div h2).mpr h1
    linarith
  have hmargin : ∀ u ∈ unitSet3 k, (1 + ε) * z u ≤ phiRMS k p z u := by
    intro u hu
    have hle := humin_le u hu
    have hpos := hz_pos u hu
    have h1 : 1 + ε ≤ phiRMS k p z u / z u := by dsimp only [ε]; linarith
    exact (le_div_iff₀ hpos).mp h1
  have hiter : ∀ (n : ℕ) (u : ZMod (3 ^ k)), u ∈ unitSet3 k →
      (1 + ε) ^ n * z u ≤ (phiRMS k p)^[n] z u := by
    intro n; induction n with
    | zero => intro u _; simp
    | succ n ih =>
      intro u hu
      rw [Function.iterate_succ_apply']
      have hmono := phiRMS_mono k hk p hp0 hp1
        (fun v => (1 + ε) ^ n * z v) ((phiRMS k p)^[n] z)
        (fun v hv => mul_nonneg (pow_nonneg (by linarith) n) (le_of_lt (hz_pos v hv)))
        ih u hu
      rw [phiRMS_smul k p ((1 + ε) ^ n) (pow_nonneg (by linarith) n) z u] at hmono
      have hmul := mul_le_mul_of_nonneg_left (hmargin u hu) (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε) n)
      calc (1 + ε) ^ (n + 1) * z u
          = (1 + ε) ^ n * ((1 + ε) * z u) := by rw [pow_succ (1 + ε) n]; ring
        _ ≤ (1 + ε) ^ n * phiRMS k p z u := hmul
        _ ≤ phiRMS k p ((phiRMS k p)^[n] z) u := hmono
  have hcw : ∀ (lam : ℝ) (v : ZMod (3 ^ k) → ℝ),
      (∀ u ∈ unitSet3 k, 0 < v u) →
      (∀ u ∈ unitSet3 k, phiRMS k p v u ≤ lam * v u) →
      1 + ε ≤ lam ∧ 1 < lam := by
    intro lam v hv_pos hv_sub
    rcases exists_min_on_nonempty_finset (unitSet3 k) hne_unit (fun u => v u / z u)
      with ⟨u0, hu0_mem, hu0_le⟩
    set c := v u0 / z u0
    have hc_pos : 0 < c := div_pos (hv_pos u0 hu0_mem) (hz_pos u0 hu0_mem)
    have hcz_le : ∀ u ∈ unitSet3 k, c * z u ≤ v u := by
      intro u hu; exact (le_div_iff₀ (hz_pos u hu)).mp (hu0_le u hu)
    have hcz_eq : c * z u0 = v u0 := div_mul_cancel₀ (v u0) (ne_of_gt (hz_pos u0 hu0_mem))
    have h1 := phiRMS_mono k hk p hp0 hp1 (fun u => c * z u) v
      (fun u hu => mul_nonneg (le_of_lt hc_pos) (le_of_lt (hz_pos u hu))) hcz_le u0 hu0_mem
    rw [phiRMS_smul k p c (le_of_lt hc_pos) z u0] at h1
    have h2 := mul_le_mul_of_nonneg_left (hmargin u0 hu0_mem) (le_of_lt hc_pos)
    have h3 := hv_sub u0 hu0_mem
    have hprod_pos : 0 < c * z u0 := mul_pos hc_pos (hz_pos u0 hu0_mem)
    have hcomb : (1 + ε) * (c * z u0) ≤ lam * (c * z u0) := by
      calc (1 + ε) * (c * z u0) = c * ((1 + ε) * z u0) := by ring
        _ ≤ c * phiRMS k p z u0 := h2
        _ ≤ phiRMS k p v u0 := h1
        _ ≤ lam * v u0 := h3
        _ = lam * (c * z u0) := by rw [hcz_eq]
    have hle_lam : 1 + ε ≤ lam := le_of_mul_le_mul_right hcomb hprod_pos
    exact ⟨hle_lam, by linarith⟩
  have hl2_nogo : ∀ C : ℝ,
      (∀ X : ZMod (3 ^ k) → ℝ, (∀ u ∈ unitSet3 k, 0 ≤ X u) →
        ∑ u ∈ unitSet3 k, phiRMS k p X u ^ 2 ≤ C * ∑ u ∈ unitSet3 k, X u ^ 2) →
      (1 + ε) ^ 2 ≤ C ∧ 1 < C := by
    intro C hC
    have hC_z := hC z (fun u hu => le_of_lt (hz_pos u hu))
    have hsum_pos : 0 < ∑ u ∈ unitSet3 k, z u ^ 2 := by
      have h1 : 0 < z umin ^ 2 := sq_pos_of_pos (hz_pos umin humin_mem)
      have hle : z umin ^ 2 ≤ ∑ u ∈ unitSet3 k, z u ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) humin_mem
      linarith
    have hlb : (1 + ε) ^ 2 * ∑ u ∈ unitSet3 k, z u ^ 2 ≤ ∑ u ∈ unitSet3 k, phiRMS k p z u ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun u hu => ?_)
      have hm := hmargin u hu
      have hnn : 0 ≤ (1 + ε) * z u := mul_nonneg (by linarith) (le_of_lt (hz_pos u hu))
      have hsq := mul_self_le_mul_self hnn hm
      linarith
    have hle_C : (1 + ε) ^ 2 ≤ C := le_of_mul_le_mul_right (le_trans hlb hC_z) hsum_pos
    have h1_lt : 1 < (1 + ε) ^ 2 := by nlinarith
    exact ⟨hle_C, by linarith⟩
  exact ⟨hz_pos, hsh_pos, hstrict, ⟨ε, hε_pos, hmargin, hiter, hcw, hl2_nogo⟩⟩

/-!
## Section 5: Unified Milestone Wave 30 Master Capstone
-/

/-- **Theorem 5.1 (Phase 25 Pillar 1 Milestone Wave 30 Master Capstone)**:
Assembles ALL four pure Wall-1 spectral & `3`-adic operator breakthroughs with ZERO `Collatz/`
dependencies, ZERO finite tables, and ZERO compiler option overrides:
1. Exact `T_4` Full-Cycle LTE Fiber-Shift Theorem (`t4Iter3 (k + 1) (3 ^ k) x = x + 3 ^ k`),
   `3`-Step Bloch Compression, & Primitive-Root `2` Transitivity / Strictly Positive Unit-Doubling
   Resolvent Kernel (`exact_t4_full_cycle_lte_fiber_shift_and_unit_doubling_transitivity`);
2. Exact Correlation-Parameterized `3`-Step Bloch Signed-Cancellation Contraction Criterion
   (`c ≤ 0 ⇒ ρ_2(p) · (1 + q^6)/(1 - q^6) < 1` for ALL `p ≤ 48/100`) & UNCONDITIONAL `mod 9`
   Dead-Zone Sharpening beating Wave 27's `9/7` for EVERY `v_min` and `k ≥ 2` (`9/7 → 609/500`,
   `waveletCrossCovP3 ≤ (981/2000) shellL2P3 < (1/2) shellL2P3`, `unitActCrossCovP3 ≤ (327/1000) unitShellL2P3 < (1/3) unitShellL2P3`!)
   (`exact_mod_nine_dead_zone_sharpening_and_bloch_correlation_law`);
3. Exact Unconditional All-`k ≥ 2` `mod 3^k` RMS Coarse-Profile Tower `Φ_k` Dominance & Exact
   Closed-Form `k = 2` Wave-29 Reconciliation (`exact_mod_three_pow_k_rms_tower_and_monotone_shellL2_envelope`);
4. **FORMAL BARRIER `#50`**: Unconditional All-`k ≥ 2`, All-`p ∈ (0, 1)` `RMS > AM` Positivity
   Obstruction forcing `λ_k(p) > 1` & `‖Φ_k‖_{L^2 → L^2} > 1` strictly at EVERY finite scale `mod 3^k`
   (`formal_barrier_50_unconditional_all_k_all_p_rms_gt_am_obstruction`)! -/
theorem wall_one_wave30_t4_full_cycle_mod_nine_sharpening_and_barrier_50_master :
    (∀ (k : ℕ) (x : ZMod (3 ^ (k + 1))),
      t4Iter3 (k + 1) (3 ^ k) x = x + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) ∧
    (∀ (N : ℕ), Function.Bijective (fun n : Fin (3 ^ N) => t4Iter3 N n.val 0)) ∧
    (∀ (k : ℕ), 1 ≤ k →
      Finset.univ.image (fun t : Fin (2 * 3 ^ (k - 1)) => (2 : ZMod (3 ^ k)) ^ t.val) = unitSet3 k) ∧
    (∀ (p : ℝ), 0 < p → p ≤ 48 / 100 →
      let q := 1 - p
      (3 * (1 - q) / (1 + q)) * ((1 + q ^ 6) / (1 - q ^ 6)) < 1) ∧
    (∀ (v_min k : ℕ), 2 ≤ k →
      (v_min % 3 = 1 →
        shellL2P3 v_min (1 / 2) (k + 1) ≤ (609 / 500 : ℝ) * shellL2P3 v_min (1 / 2) k ∧
        waveletCrossCovP3 v_min (1 / 2) k ≤ (981 / 2000 : ℝ) * shellL2P3 v_min (1 / 2) k) ∧
      shellL2P3 v_min (1 / 2) (k + 1) ≤ (158 / 125 : ℝ) * shellL2P3 v_min (1 / 2) k) ∧
    (∀ k : ℕ, 2 ≤ k →
      unitActCrossCovP3 (1 / 2) k ≤ (327 / 1000 : ℝ) * unitShellL2P3 (1 / 2) k) ∧
    (∀ (m d : ℕ) (p : ℝ), 0 < p → p < 1 →
      (∀ u ∈ unitSet3 (m + 2),
        rmsProfile m (d + 1) p u ≤ phiRMS (m + 2) p (rmsProfile m d p) u) ∧
      ((2 * 3 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ u ∈ unitSet3 (m + 2), rmsProfile m d p u ^ 2 =
        (3 / 2 : ℝ) * shellL2P3 1 p (m + 1 + d)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      let q := 1 - p
      ∀ u ∈ unitSet3 2,
        phiRMS 2 p (phiRMS2EigenVec q) u =
          Real.sqrt (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) * phiRMS2EigenVec q u) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 →
      (∀ u ∈ unitSet3 k, perronZP3 p k u < phiRMS k p (perronZP3 p k) u) ∧
      (∀ (lam : ℝ) (v : ZMod (3 ^ k) → ℝ),
        (∀ u ∈ unitSet3 k, 0 < v u) →
        (∀ u ∈ unitSet3 k, phiRMS k p v u ≤ lam * v u) → 1 < lam) ∧
      (∀ C : ℝ,
        (∀ X : ZMod (3 ^ k) → ℝ, (∀ u ∈ unitSet3 k, 0 ≤ X u) →
          ∑ u ∈ unitSet3 k, phiRMS k p X u ^ 2 ≤ C * ∑ u ∈ unitSet3 k, X u ^ 2) → 1 < C)) := by
  have h1 := exact_t4_full_cycle_lte_fiber_shift_and_unit_doubling_transitivity
  have h2 := exact_mod_nine_dead_zone_sharpening_and_bloch_correlation_law
  have h3 := exact_mod_three_pow_k_rms_tower_and_monotone_shellL2_envelope
  refine ⟨h1.2.1, fun N => (h1.2.2.1 N).2, fun k hk => (h1.2.2.2.2 k hk).2.1,
    fun p hp0 hp48 => (h2.2.1 p hp0 hp48).2,
    fun v_min k hk => ⟨(h2.2.2.2.1 v_min k hk).1, (h2.2.2.2.1 v_min k hk).2.2⟩,
    h2.2.2.2.2, h3.2.1,
    fun p hp0 hp1 u hu => (h3.2.2 p hp0 hp1 u hu).2, ?_⟩
  intro k hk p hp0 hp1
  have h4 := formal_barrier_50_unconditional_all_k_all_p_rms_gt_am_obstruction k hk p hp0 hp1
  rcases h4.2.2.2 with ⟨_, _, _, _, hcw, hl2⟩
  exact ⟨h4.2.2.1, fun lam v hv1 hv2 => (hcw lam v hv1 hv2).2, fun C hC => (hl2 C hC).2⟩

end WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty

end
