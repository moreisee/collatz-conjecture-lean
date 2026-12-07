module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
# Phase 25 Pillar 1 Wave 29: Universal All-Odd-`q` Wavelet-`L^2` Phase-Transition Law
# `ρ_2^{(q)}(γ) = q / (1 + 2 q^{1 - γ})`, Exact `p`-Deformed `3`-Adic `T_4`-Resolvent Martingale
# & `[MA1]` `z_L(γ) = (2/3) h_L` Perron Reconciliation, Universal All-`v_min` All-`p` Sharp
# Two-Sided `shellL2` Sandwich, & `p`-Deformed `(3 p)^N` Spike / `3 p^2` RG Wave / `q^3` Dead Zone

100% pure deep Wall-1 ↔ Pillar-3 unification theory (ZERO `ℂ`, ZERO measure-theoretic imports,
ZERO `Collatz/` deps, ZERO finite tables, targeted non-deprecated pure Mathlib):
1. **Section 1 (`[LY3]` Universal All-Odd-`q` Wavelet-`L^2` Identity & Phase-Transition Law)**:
   - For EVERY odd `q ≥ 3`, EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, and ANY `f : ZMod (q ^ (k + 1)) → ℝ`,
     `g : ZMod (q ^ (k + 2)) → ℝ` obeying `g(y) - (1 - p) g(2 y) = syrSourceQ q v_min p (k + 1) f y`:
     `E[g^2] = (q p / (2 - p)) E[f^2] + (2 (1 - p) / (2 - p)) E[g(2 e_0(x)) f(x)]` (and identical unit-set
     normalization on `U_q` whenever `f, g` vanish on multiples of `q`);
   - Exact all-odd-`q` phase law with `hValQ q γ = 2^{-γ} + (q/2)^γ / q`, `pWeightQ q γ = (1 + q^{1-γ})⁻¹`:
     `rho2Q q γ = q / (1 + 2 q^{1 - γ}) < 1 ↔ γ < γ_crit^{(q)} := 1 - log((q - 1)/2) / log q`,
     unifying `q = 3` (`γ_crit^{(3)} = 1`, Tao Wall-1 criticality AT `γ = 1`!), `q = 5` (`5/9 < γ_crit^{(5)} < 4/7`,
     with strict `5x + 1` falsification `rho2Q 5 (45/100) < 1 < rho2Q 5 (60/100)`!), and `q = 7` (`3/7 < γ_crit^{(7)} < 4/9`).
2. **Section 2 (`[MA1]` Exact `p`-Deformed `3`-Adic `T_4`-Resolvent Martingale & `z_L(γ) = (2/3) h_L` Reconciliation)**:
   - Exact `p`-deformed operator `syrStepLP3 v_min p N = liftEP3 v_min p N ∘ resolventP3 (1 - p) N` (`U - q^2 T_4^* U = f`),
     exact `2`-term equation `syrStepLP3 f y - (1 - p) syrStepLP3 f (2 y) = syrSourceP3 f y`, and exact `3`-adic
     martingale tower `avgFiber3 N (hP3 v_min p (N + 1)) = hP3 v_min p N` (`∀ v_min, p ∈ (0, 1), N`) ⇒ unit mean &
     Pythagorean ANOVA `E[hP3 N^2] = 1 + ∑_{k < N} shellL2P3 v_min p k`;
   - Exact `[MA1]` level-`1` Perron fixed point `perronZP3 p 1 1 = 2 (1 - p) / (2 - p)`, `perronZP3 p 1 2 = 2 / (2 - p)`
     (`[2/3, 4/3]` at `p = 1/2`), exact all-`γ` Perron eigenvalue equation on `U_3(L)` (`∀ L ≥ 2, ∀ γ : ℝ`), and exact
     zero-error `γ = 1` reconciliation `hP3 v_min (1/2) N = syrDensR3 v_min N`, `perronZP3 (1/2) L u = (2/3) syrDensR3 1 L u`,
     and `(3/2) unitShellL2P3 (1/2) k = shellL2P3 1 (1/2) k` (`∀ k ≥ 1`)!
3. **Section 3 (Exact `p`-Deformed `T_4`-Resolvent `L^2` Energy Law & Universal All-`v_min`, All-`p` Sharp Sandwich)**:
   - Pure-`ℝ` `q`-deformed `T_4`-resolvent quadratic identity, exact `q^2/(1 + q^2)` vs `1/(1 + q^2)` wavelet stratum
     energy law, `S_0` `q^4` dead-zone resolvent energy law, exact `shellL2P3 (k + 1) = (3 p / (2 - p)) shellL2P3 k +
     (4 (1 - p) / (3 (2 - p))) waveletCrossCovP3 k` recurrence, exact `U_3(L)` Perron form, & geometric `L^2` finiteness;
   - **Universal All-`v_min`, All-`p ∈ (0, 1)` Sharp Two-Sided Sandwich (`q = 1 - p`)**:
     * Universal upper bound: `shellL2P3 (k + 1) ≤ (3 (1 - q + q^2) / (1 + q + q^2)) shellL2P3 k` and
       `waveletCrossCovP3 k ≤ (9 q^2 / (2 (1 + q + q^2))) shellL2P3 k`;
     * Universal lower bound (`∀ q ∈ (0, 1)`): `(3 (1 - q)^2 (1 + q^4) / (1 + q^4 + q^8)) shellL2P3 k ≤ shellL2P3 (k + 1)`;
     * Sharp physical-regime lower bound (`∀ q ∈ (0, 1)` with `q + q^5 ≤ 1`, covering ALL `γ ≥ 0`, i.e., `q ≤ 3/4`!):
       `(3 (1 - q)^2 (1 + q + q^2) / ((1 + q)^2 (1 - q + q^2))) shellL2P3 k ≤ shellL2P3 (k + 1)` and
       `-(9 q^2 (1 - q) / (2 (1 + q) (1 - q + q^2))) shellL2P3 k ≤ waveletCrossCovP3 k`,
       recovering Wave 27's exact `(7/9, 9/7)` sandwich and `[-1/2, +9/14]` Rayleigh bounds at `p = q = 1/2`!
4. **Section 4 (Exact `p`-Deformed `(3 p)^N` Spike Transition, `3 p^2` RG Wave, & `q^3` Dead-Zone Collapse)**:
   - Unconditional nonnegativity `0 ≤ hP3 v_min p N y` & exact fixed-point spike lower bound `(3 p)^N ≤ hP3 v_min p N u_fix`,
     with exact spike divergence threshold `3 * pWeightQ 3 γ > 1 ↔ γ > 1 - log 2 / log 3` (exponential `L^∞` spike
     divergence coexisting with `ρ_2(γ) < 1` across `1 - log_3 2 < γ < 1`!);
   - Exact `p`-deformed `TRUE` local wavelet RG law, universal `deltaXP3 1 p k w = (1 - p) Δ_{k+1} h_p(T_4(rgMap3 k w))`,
     exact `(3 p^2)` shell-to-shell RG traveling-wave recurrence (`< 3/4` for ALL `γ < 1`!), and exact `q^3 = (1 - p)^3`
     triple-doubling dead-zone collapse `Δ_k h_p(w) = (1 - p)^3 Δ_k h_p(8 w)` on ALL `w.val % 9 = 7` (`∀ k ≥ 2`)!
5. **Section 5**: Unified Wave 29 Master Capstone.
-/

@[expose] public section

namespace WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich

open scoped BigOperators

/-!
## Section 0: Shared All-Odd-`q` & `p`-Deformed `3`-Adic Primitives
-/

private lemma three_pow_pos (N : ℕ) : 0 < 3 ^ N := pow_pos (by decide : 0 < 3) N

private lemma zmod_pow_zero_eq_zero (q : ℕ) (x : ZMod (q ^ 0)) : x = 0 := by
  apply ZMod.val_injective (q ^ 0)
  have hlt := x.val_lt
  rw [ZMod.val_zero]; simp only [pow_zero] at hlt; omega

/-- Unit proof for `2` in `ZMod (q ^ N)` for any odd `q`. -/
lemma isUnit_two_zmod_odd_pow (q N : ℕ) (hq : q % 2 = 1) : IsUnit (2 : ZMod (q ^ N)) := by
  have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  simpa using (ZMod.isUnit_iff_coprime 2 (q ^ N)).mpr (hcop.pow_right N)

/-- Modular inverse `2⁻¹` in `ZMod (q ^ N)` for any odd `q`. -/
noncomputable def inv2OddPow (q N : ℕ) (hq : q % 2 = 1) : ZMod (q ^ N) :=
  (isUnit_two_zmod_odd_pow q N hq).unit.inv

private lemma two_mul_inv2OddPow (q N : ℕ) (hq : q % 2 = 1) :
    (2 : ZMod (q ^ N)) * inv2OddPow q N hq = 1 := by
  unfold inv2OddPow
  have hu := isUnit_two_zmod_odd_pow q N hq
  have h := hu.unit.val_inv
  rwa [hu.unit_spec] at h

/-- General odd-`q` active branch embedding `e_{q, v_min, N}(x) = 2^{-v_min} (q x + 1)` into `ZMod (q ^ (N + 1))`. -/
noncomputable def branchEmbQ (q v_min N : ℕ) (hq : q % 2 = 1) (x : ZMod (q ^ N)) : ZMod (q ^ (N + 1)) :=
  (inv2OddPow q (N + 1) hq) ^ v_min * (((q * x.val + 1 : ℕ) : ZMod (q ^ (N + 1))))

/-- General odd-`q` active-branch source term `S_{q, v_min, p, N}(f)(y)`. -/
noncomputable def syrSourceQ (q v_min : ℕ) (p : ℝ) (N : ℕ) (f : ZMod (q ^ N) → ℝ)
    (y : ZMod (q ^ (N + 1))) : ℝ :=
  if (2 ^ v_min * y.val) % q = 1 then
    ((q : ℝ) * p) * f ((((2 : ZMod (q ^ (N + 1))) ^ v_min * y - 1).val / q : ℕ) : ZMod (q ^ N))
  else 0

/-- General odd-`q` unit set `U_q(N) = { u ∈ ZMod (q ^ N) | u.val % q ≠ 0 }`. -/
def unitSetQ (q N : ℕ) [NeZero q] : Finset (ZMod (q ^ N)) :=
  Finset.univ.filter (fun u : ZMod (q ^ N) => u.val % q ≠ 0)

/-- General odd-`q` Perron eigenvalue `h_q(γ) = 2^{-γ} + (q/2)^γ / q`. -/
noncomputable def hValQ (q : ℕ) (γ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-γ) + ((q : ℝ) / 2) ^ γ / (q : ℝ)

/-- General odd-`q` active-branch weight `p_q(γ) = ((q/2)^γ / q) / h_q(γ)`. -/
noncomputable def pWeightQ (q : ℕ) (γ : ℝ) : ℝ :=
  (((q : ℝ) / 2) ^ γ / (q : ℝ)) / hValQ q γ

/-- General odd-`q` wavelet-`L^2` contraction factor `ρ_2^{(q)}(γ) = q p_q(γ) / (2 - p_q(γ))`. -/
noncomputable def rho2Q (q : ℕ) (γ : ℝ) : ℝ :=
  (q : ℝ) * pWeightQ q γ / (2 - pWeightQ q γ)

/-- General odd-`q` critical exponent `γ_crit^{(q)} = 1 - log((q - 1) / 2) / log q`. -/
noncomputable def gammaCritQ (q : ℕ) : ℝ :=
  1 - Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)

/-- Modular inverse `2⁻¹` in `ZMod (3 ^ N)`. -/
noncomputable def inv2Three (N : ℕ) : ZMod (3 ^ N) :=
  inv2OddPow 3 N (by decide)

private lemma isUnit_two_zmod3 (N : ℕ) : IsUnit (2 : ZMod (3 ^ N)) :=
  isUnit_two_zmod_odd_pow 3 N (by decide)

private lemma two_mul_inv2Three (N : ℕ) : (2 : ZMod (3 ^ N)) * inv2Three N = 1 :=
  two_mul_inv2OddPow 3 N (by decide)

private lemma inv2Three_mul_two (N : ℕ) : inv2Three N * (2 : ZMod (3 ^ N)) = 1 := by
  rw [mul_comm, two_mul_inv2Three]

/-- The `3`-adic affine map `T_4(y) = 4 y + 1` on `ZMod (3 ^ N)`. -/
def t4Map3 (N : ℕ) (y : ZMod (3 ^ N)) : ZMod (3 ^ N) := 4 * y + 1

/-- `q`-deformed `T_4`-resolvent `(I - q^2 T_4^*)⁻¹` on `ZMod (3 ^ N)`. -/
noncomputable def resolventP3 (q : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) : ℝ :=
  (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
    ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] y)

/-- `p`-deformed `3`-adic isometry lift `E_{v_min, p}` (`3 p` on active branch, `3 p (1 - p)` on inactive). -/
noncomputable def liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 * p) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 * p * (1 - p)) *
      f ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- `p`-deformed one-step transfer operator `L_{v_min, p, N} = E_{v_min, p, N} ∘ (I - (1 - p)^2 T_4^*)⁻¹`. -/
noncomputable def syrStepLP3 (v_min : ℕ) (p : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) :
    ZMod (3 ^ (N + 1)) → ℝ :=
  liftEP3 v_min p N (resolventP3 (1 - p) N f)

/-- `p`-deformed `3`-adic Syracuse density `h_{v_min, p, N}` on `ZMod (3 ^ N)`. -/
noncomputable def hP3 (v_min : ℕ) (p : ℝ) : (N : ℕ) → ZMod (3 ^ N) → ℝ
  | 0 => fun _ => 1
  | N + 1 => syrStepLP3 v_min p N (hP3 v_min p N)

/-- Exact Pillar-3 Perron eigenvector `z_{p, L}(u) = (2/3) * h_{1, p, L}(u)` (normalized to mean `1` on `U_3(L)`). -/
noncomputable def perronZP3 (p : ℝ) (L : ℕ) (u : ZMod (3 ^ L)) : ℝ :=
  (2 / 3 : ℝ) * hP3 1 p L u

/-- Tao's standard `γ = 1` (`p = 1/2`) `3`-adic Syracuse density `h_N` on `ZMod (3 ^ N)`. -/
noncomputable def syrDensR3 (v_min : ℕ) : (N : ℕ) → ZMod (3 ^ N) → ℝ
  | 0 => fun _ => 1
  | N + 1 =>
    liftEP3 v_min (1 / 2 : ℝ) N (resolventP3 (1 / 2 : ℝ) N (syrDensR3 v_min N))

/-- Canonical `3`-adic projection `π_N : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N)`. -/
def projMod3 (N : ℕ) : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N) :=
  ZMod.castHom ⟨3, by rw [pow_succ]⟩ (ZMod (3 ^ N))

/-- Exact `3`-fiber conditional expectation `avgFiber3 N f x = (1/3) ∑_{j < 3} f(x + j · 3^N)`. -/
noncomputable def avgFiber3 (N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (3 : ℝ)⁻¹ * ∑ j ∈ Finset.range 3, f (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))

/-- `3`-adic active branch embedding `e_{v_min, N}(x) = 2^{-v_min} (3 x + 1)`. -/
noncomputable def branchEmbThree (v_min N : ℕ) (x : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  branchEmbQ 3 v_min N (by decide) x

/-- Active `3`-adic unit set `U_3(N) = { u ∈ ZMod (3 ^ N) | u.val % 3 ≠ 0 }`. -/
def activeUnitSet3 (N : ℕ) : Finset (ZMod (3 ^ N)) :=
  unitSetQ 3 N

/-- Residue stratum `S_{N, r} = { x ∈ ZMod (3 ^ N) | x.val % 3 = r }`. -/
def stratumSet3 (N r : ℕ) : Finset (ZMod (3 ^ N)) :=
  Finset.univ.filter (fun x : ZMod (3 ^ N) => x.val % 3 = r)

/-- `p`-deformed wavelet innovation `Δ_k h_p(x) = h_{p, k+1}(x) - h_{p, k}(π_k x)`. -/
noncomputable def deltaYP3 (v_min : ℕ) (p : ℝ) (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  hP3 v_min p (k + 1) x - hP3 v_min p k (projMod3 k x)

/-- `p`-deformed resolvent wavelet `deltaUP3 v_min p k = (I - (1 - p)^2 T_4^*)⁻¹ (deltaYP3 v_min p k)`. -/
noncomputable def deltaUP3 (v_min : ℕ) (p : ℝ) (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  resolventP3 (1 - p) (k + 1) (deltaYP3 v_min p k) x

/-- `p`-deformed active-branch doubled wavelet `deltaXP3 v_min p k x = Δ_{k+1} h_p(2 e_0(x))`. -/
noncomputable def deltaXP3 (v_min : ℕ) (p : ℝ) (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  deltaYP3 v_min p (k + 1) (2 * branchEmbThree v_min (k + 1) x)

/-- `p`-deformed shell `L^2` increment `shellL2P3 v_min p k = 3^{-(k+1)} ∑ (Δ_k h_p)^2`. -/
noncomputable def shellL2P3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (3 ^ (k + 1) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k x ^ 2

/-- `p`-deformed resolvent energy `resolventEnergyP3 v_min p k = 3^{-(k+1)} ∑ (deltaUP3)^2`. -/
noncomputable def resolventEnergyP3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (3 ^ (k + 1) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (k + 1)), deltaUP3 v_min p k x ^ 2

/-- `p`-deformed full-space wavelet cross-covariance `(2 * 3^k)⁻¹ ∑_{3 ∤ x} deltaXP3 x * deltaYP3 x`. -/
noncomputable def waveletCrossCovP3 (v_min : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1), deltaXP3 v_min p k x * deltaYP3 v_min p k x

/-- Pillar-3 unit-set wavelet `L^2` increment `‖Δ_{k+1} z_p‖_{L^2(U_3)}^2` (`k ≥ 1`). -/
noncomputable def unitShellL2P3 (p : ℝ) (k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1),
      (perronZP3 p (k + 1) x - perronZP3 p k (projMod3 k x)) ^ 2

/-- Pillar-3 active-branch unit-set cross-covariance `E_{U}[Δ_{k+2} z_p(2 e_0(x)) * Δ_{k+1} z_p(x)]`. -/
noncomputable def unitActCrossCovP3 (p : ℝ) (k : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ x ∈ activeUnitSet3 (k + 1),
      (perronZP3 p (k + 2) (2 * branchEmbThree 1 (k + 1) x) -
        perronZP3 p (k + 1) (projMod3 (k + 1) (2 * branchEmbThree 1 (k + 1) x))) *
      (perronZP3 p (k + 1) x - perronZP3 p k (projMod3 k x))

/-- `2^{v_min} - 3` is a unit in `ZMod (3 ^ N)` for all `v_min, N`. -/
lemma isUnit_two_pow_sub_three (v_min N : ℕ) :
    IsUnit ((2 : ZMod (3 ^ N)) ^ v_min - 3) := by
  rcases N with _ | N
  · have h : (2 : ZMod (3 ^ 0)) ^ v_min - 3 = 1 := by
      rw [zmod_pow_zero_eq_zero 3 ((2 : ZMod (3 ^ 0)) ^ v_min - 3), zmod_pow_zero_eq_zero 3 1]
    rw [h]; exact isUnit_one
  · set a : ZMod (3 ^ (N + 1)) := (2 : ZMod (3 ^ (N + 1))) ^ v_min - 3
    have h2ne : 2 ^ v_min % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ 2 ^ v_min := Nat.dvd_of_mod_eq_zero h0
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
      omega
    have ha_mod : a.val % 3 ≠ 0 := by
      have hadd : ((a.val + 3 : ℕ) : ZMod (3 ^ (N + 1))) = ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; dsimp only [a]; push_cast; ring
      have hv := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) hadd
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)),
        Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)),
        Nat.add_mod_right] at hv
      rw [hv]; exact h2ne
    have hcop : Nat.Coprime a.val 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    have hu := (ZMod.isUnit_iff_coprime a.val (3 ^ (N + 1))).mpr (hcop.pow_right (N + 1))
    rwa [ZMod.natCast_zmod_val] at hu

/-- Exact active-branch fixed point `u_fix(v_min, N) = (2^{v_min} - 3)⁻¹ ∈ ZMod (3 ^ N)`. -/
noncomputable def uFix3 (v_min N : ℕ) : ZMod (3 ^ N) :=
  (isUnit_two_pow_sub_three v_min N).unit.inv

/-- Canonical multiplication-by-`3` lift `ZMod (3 ^ N) → ZMod (3 ^ (N + 1))`. -/
def mul3Lift (N : ℕ) (t : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  ((3 * t.val : ℕ) : ZMod (3 ^ (N + 1)))

/-- Local RG shell map `w ↦ -1/2 + 3 · 2⁻¹ (w + 1/2)`. -/
noncomputable def rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) : ZMod (3 ^ (k + 2)) :=
  -inv2Three (k + 2) + mul3Lift (k + 1) (inv2Three (k + 1) * (w + inv2Three (k + 1)))

/-- Exact `3`-adic valuation shell `v_3(4 w + 2) = v` in `ZMod (3 ^ (k + 1))`. -/
def wstarShell3 (k v : ℕ) : Finset (ZMod (3 ^ (k + 1))) :=
  Finset.univ.filter (fun w : ZMod (3 ^ (k + 1)) =>
    3 ^ v ∣ (4 * w + 2).val ∧ ¬ (3 ^ (v + 1) ∣ (4 * w + 2).val))

/-- `p`-deformed normalized lag-`1` `T_4`-autocorrelation on shell `v_3(4 w + 2) = v`. -/
noncomputable def shellAutoCorrP3 (p : ℝ) (k v : ℕ) : ℝ :=
  ((2 * 3 ^ k : ℕ) : ℝ)⁻¹ *
    ∑ w ∈ wstarShell3 k v, deltaYP3 1 p k (t4Map3 (k + 1) w) * deltaYP3 1 p k w

/-- `p`-deformed inhomogeneous boundary-drive defect in the `(3 p^2)` shell-to-shell RG wave equation. -/
noncomputable def rgShellDefectP3 (p : ℝ) (k v : ℕ) : ℝ :=
  ((2 * 3 ^ (k + 1) : ℕ) : ℝ)⁻¹ *
    ∑ w ∈ wstarShell3 k v,
      ((3 * p * (1 - p)) * deltaYP3 1 p k w *
          deltaYP3 1 p (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) +
       (3 * p * (1 - p) ^ 2) * deltaYP3 1 p k (t4Map3 (k + 1) w) *
          deltaYP3 1 p (k + 1) (4 * rgMap3 k w) +
       ((1 - p) ^ 3) * deltaYP3 1 p (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) *
          deltaYP3 1 p (k + 1) (4 * rgMap3 k w))

/-!
## Section 1: `[LY3]` Universal All-Odd-`q` Wavelet-`L^2` Identity & Phase-Transition Law
-/

private lemma val_mod_q_two_pow_mul (q N a : ℕ) [NeZero q] (y : ZMod (q ^ (N + 1))) :
    (((2 : ZMod (q ^ (N + 1))) ^ a * y).val) % q = (2 ^ a * y.val) % q := by
  have heq : (2 : ZMod (q ^ (N + 1))) ^ a * y = ((2 ^ a * y.val : ℕ) : ZMod (q ^ (N + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self q (Nat.succ_ne_zero N))]

private lemma branchEmbQ_inj (q v_min N : ℕ) [NeZero q] (hq : q % 2 = 1) (hq3 : 3 ≤ q) :
    Function.Injective (branchEmbQ q v_min N hq) := by
  intro x1 x2 h
  have hmul := congrArg ((2 : ZMod (q ^ (N + 1))) ^ v_min * ·) h
  unfold branchEmbQ at hmul
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, two_mul_inv2OddPow, one_pow, one_mul, one_mul] at hmul
  have hv := congrArg ZMod.val hmul
  have hlt1 : q * x1.val + 1 < q ^ (N + 1) := by
    have h1 := x1.val_lt; rw [pow_succ']; nlinarith
  have hlt2 : q * x2.val + 1 < q ^ (N + 1) := by
    have h2 := x2.val_lt; rw [pow_succ']; nlinarith
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
  exact ZMod.val_injective (q ^ N) (by nlinarith)

private lemma syrSourceQ_branchEmbQ (q v_min N : ℕ) [NeZero q] (hq : q % 2 = 1) (hq3 : 3 ≤ q)
    (p : ℝ) (f : ZMod (q ^ N) → ℝ) (x : ZMod (q ^ N)) :
    syrSourceQ q v_min p N f (branchEmbQ q v_min N hq x) = ((q : ℝ) * p) * f x := by
  set y := branchEmbQ q v_min N hq x
  have hpow : (2 : ZMod (q ^ (N + 1))) ^ v_min * y =
      ((q * x.val + 1 : ℕ) : ZMod (q ^ (N + 1))) := by
    dsimp only [y]; unfold branchEmbQ
    rw [← mul_assoc, ← mul_pow, two_mul_inv2OddPow, one_pow, one_mul]
  have hlt : q * x.val + 1 < q ^ (N + 1) := by
    have := x.val_lt; rw [pow_succ']; nlinarith
  have hval : ((2 : ZMod (q ^ (N + 1))) ^ v_min * y).val = q * x.val + 1 := by
    rw [hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hact : (2 ^ v_min * y.val) % q = 1 := by
    rw [← val_mod_q_two_pow_mul q N v_min y, hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsub : ((2 : ZMod (q ^ (N + 1))) ^ v_min * y - 1).val = q * x.val := by
    have heq : (2 : ZMod (q ^ (N + 1))) ^ v_min * y - 1 = ((q * x.val : ℕ) : ZMod (q ^ (N + 1))) := by
      rw [hpow, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hpre : ((((2 : ZMod (q ^ (N + 1))) ^ v_min * y - 1).val / q : ℕ) : ZMod (q ^ N)) = x := by
    rw [hsub, Nat.mul_div_right _ (by omega), ZMod.natCast_zmod_val]
  unfold syrSourceQ
  simp only [hact, ↓reduceIte, hpre]

private lemma branchEmbQ_image_eq_act (q v_min N : ℕ) [NeZero q] (hq : q % 2 = 1) (hq3 : 3 ≤ q) :
    Finset.univ.image (branchEmbQ q v_min N hq) =
      Finset.univ.filter (fun y : ZMod (q ^ (N + 1)) => (2 ^ v_min * y.val) % q = 1) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    have hpow : (2 : ZMod (q ^ (N + 1))) ^ v_min * branchEmbQ q v_min N hq x =
        ((q * x.val + 1 : ℕ) : ZMod (q ^ (N + 1))) := by
      unfold branchEmbQ; rw [← mul_assoc, ← mul_pow, two_mul_inv2OddPow, one_pow, one_mul]
    have hlt : q * x.val + 1 < q ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; nlinarith
    rw [← val_mod_q_two_pow_mul q N v_min, hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · intro hy
    set z := (2 : ZMod (q ^ (N + 1))) ^ v_min * y
    have hz1 : z.val % q = 1 := by rw [val_mod_q_two_pow_mul q N v_min y, hy]
    have hq_lt : z.val / q < q ^ N := by
      have hlt := z.val_lt; have hp : q ^ (N + 1) = q * q ^ N := pow_succ' q N
      exact Nat.div_lt_of_lt_mul (hp ▸ hlt)
    refine ⟨((z.val / q : ℕ) : ZMod (q ^ N)), ?_⟩
    have hu : IsUnit ((2 : ZMod (q ^ (N + 1))) ^ v_min) :=
      (isUnit_two_zmod_odd_pow q (N + 1) hq).pow v_min
    apply hu.mul_left_cancel
    unfold branchEmbQ
    rw [← mul_assoc, ← mul_pow, two_mul_inv2OddPow, one_pow, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt hq_lt]
    have hdm := Nat.div_add_mod z.val q
    rw [hz1] at hdm
    have heq : ((q * (z.val / q) + 1 : ℕ) : ZMod (q ^ (N + 1))) = z := by
      rw [hdm, ZMod.natCast_zmod_val]
    exact heq

/-- **Theorem 1.1 (`[LY3]`): Universal All-Odd-`q` Wavelet-`L^2` Energy Identity & Phase-Transition Law**:
1. **Exact All-Odd-`q` Wavelet-`L^2` Identity (`∀ q ≥ 3` odd, `∀ v_min, k`, `∀ p ∈ (0, 1)`)**:
   For ANY `f : ZMod (q ^ (k + 1)) → ℝ` and `g : ZMod (q ^ (k + 2)) → ℝ` satisfying the exact active/inactive
   functional equation `∀ y, g y - (1 - p) * g (2 * y) = syrSourceQ q v_min p (k + 1) f y`:
   - Full-space form:
     `(q ^ (k + 2) : ℝ)⁻¹ * ∑ y, g y ^ 2 = (q * p / (2 - p)) * ((q ^ (k + 1) : ℝ)⁻¹ * ∑ x, f x ^ 2) + (2 * (1 - p) / (2 - p)) * ((q ^ (k + 1) : ℝ)⁻¹ * ∑ x, g (2 * branchEmbQ q v_min (k + 1) hq x) * f x)`;
   - Unit-set form (whenever `f` vanishes on `q ∣ x.val` and `g` vanishes on `q ∣ y.val`):
     `(((q - 1) * q ^ (k + 1) : ℕ) : ℝ)⁻¹ * ∑ y ∈ unitSetQ q (k + 2), g y ^ 2 = (q * p / (2 - p)) * ((((q - 1) * q ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ unitSetQ q (k + 1), f x ^ 2) + (2 * (1 - p) / (2 - p)) * ((((q - 1) * q ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ unitSetQ q (k + 1), g (2 * branchEmbQ q v_min (k + 1) hq x) * f x)`.
2. **Exact All-Odd-`q` Phase-Transition Formula (`∀ q ≥ 3` odd, `∀ γ : ℝ`)**:
   - `0 < pWeightQ q γ ∧ pWeightQ q γ < 1 ∧ pWeightQ q γ = (1 + (q : ℝ) ^ (1 - γ))⁻¹`;
   - `rho2Q q γ = (q : ℝ) / (1 + 2 * (q : ℝ) ^ (1 - γ))`;
   - **`rho2Q q γ < 1 ↔ γ < gammaCritQ q`** (`1 - Real.log ((q - 1) / 2) / Real.log q`)!
3. **Exact Specializations (`q = 3`, `q = 5`, `q = 7`) & Brutal `5x + 1` Falsification**:
   - `q = 3`: `gammaCritQ 3 = 1`, `rho2Q 3 γ < 1 ↔ γ < 1`, `rho2Q 3 1 = 1`, `pWeightQ 3 1 = 1 / 2`;
   - `q = 5`: `5 / 9 < gammaCritQ 5 ∧ gammaCritQ 5 < 4 / 7`, forcing `rho2Q 5 (45 / 100) < 1 < rho2Q 5 (60 / 100)`;
   - `q = 7`: `3 / 7 < gammaCritQ 7 ∧ gammaCritQ 7 < 4 / 9`. -/
theorem universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law :
    (∀ (q v_min k : ℕ) [NeZero q] (hq : q % 2 = 1), 3 ≤ q →
      ∀ (p : ℝ), 0 < p → p < 1 →
      ∀ (f : ZMod (q ^ (k + 1)) → ℝ) (g : ZMod (q ^ (k + 2)) → ℝ),
        (∀ y : ZMod (q ^ (k + 2)),
          g y - (1 - p) * g (2 * y) = syrSourceQ q v_min p (k + 1) f y) →
        ((q ^ (k + 2) : ℝ)⁻¹ * ∑ y : ZMod (q ^ (k + 2)), g y ^ 2 =
          ((q : ℝ) * p / (2 - p)) * ((q ^ (k + 1) : ℝ)⁻¹ * ∑ x : ZMod (q ^ (k + 1)), f x ^ 2) +
          (2 * (1 - p) / (2 - p)) *
            ((q ^ (k + 1) : ℝ)⁻¹ *
              ∑ x : ZMod (q ^ (k + 1)), g (2 * branchEmbQ q v_min (k + 1) hq x) * f x)) ∧
        ((∀ x : ZMod (q ^ (k + 1)), x.val % q = 0 → f x = 0) →
         (∀ y : ZMod (q ^ (k + 2)), y.val % q = 0 → g y = 0) →
          (((q - 1) * q ^ (k + 1) : ℕ) : ℝ)⁻¹ * ∑ y ∈ unitSetQ q (k + 2), g y ^ 2 =
            ((q : ℝ) * p / (2 - p)) *
              ((((q - 1) * q ^ k : ℕ) : ℝ)⁻¹ * ∑ x ∈ unitSetQ q (k + 1), f x ^ 2) +
            (2 * (1 - p) / (2 - p)) *
              ((((q - 1) * q ^ k : ℕ) : ℝ)⁻¹ *
                ∑ x ∈ unitSetQ q (k + 1), g (2 * branchEmbQ q v_min (k + 1) hq x) * f x))) ∧
    (∀ (q : ℕ), 3 ≤ q → ∀ γ : ℝ,
      0 < pWeightQ q γ ∧ pWeightQ q γ < 1 ∧
      pWeightQ q γ = (1 + (q : ℝ) ^ (1 - γ))⁻¹ ∧
      rho2Q q γ = (q : ℝ) / (1 + 2 * (q : ℝ) ^ (1 - γ)) ∧
      (rho2Q q γ < 1 ↔ γ < gammaCritQ q)) ∧
    ((gammaCritQ 3 = 1 ∧ (∀ γ : ℝ, rho2Q 3 γ < 1 ↔ γ < 1) ∧
        rho2Q 3 1 = 1 ∧ pWeightQ 3 1 = 1 / 2) ∧
     ((5 / 9 : ℝ) < gammaCritQ 5 ∧ gammaCritQ 5 < (4 / 7 : ℝ) ∧
        rho2Q 5 (45 / 100) < 1 ∧ 1 < rho2Q 5 (60 / 100)) ∧
     ((3 / 7 : ℝ) < gammaCritQ 7 ∧ gammaCritQ 7 < (4 / 9 : ℝ))) := by
  have hphase : ∀ (q : ℕ), 3 ≤ q → ∀ γ : ℝ,
      0 < pWeightQ q γ ∧ pWeightQ q γ < 1 ∧
      pWeightQ q γ = (1 + (q : ℝ) ^ (1 - γ))⁻¹ ∧
      rho2Q q γ = (q : ℝ) / (1 + 2 * (q : ℝ) ^ (1 - γ)) ∧
      (rho2Q q γ < 1 ↔ γ < gammaCritQ q) := by
    intro q hq3 γ
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have h2_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
    have h2g_pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos h2_pos (-γ)
    have hqg_pos : (0 : ℝ) < ((q : ℝ) / 2) ^ γ / (q : ℝ) :=
      div_pos (Real.rpow_pos_of_pos (div_pos hq_pos h2_pos) γ) hq_pos
    have hh_pos : (0 : ℝ) < hValQ q γ := add_pos h2g_pos hqg_pos
    have hratio : (2 : ℝ) ^ (-γ) / (((q : ℝ) / 2) ^ γ / (q : ℝ)) = (q : ℝ) ^ (1 - γ) := by
      rw [Real.div_rpow (le_of_lt hq_pos) (le_of_lt h2_pos), Real.rpow_neg (le_of_lt h2_pos),
        Real.rpow_sub hq_pos, Real.rpow_one]
      have h2ne : (2 : ℝ) ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h2_pos γ)
      have hqne : (q : ℝ) ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq_pos γ)
      field_simp [h2ne, hqne, hq_ne]
    have hp_inv : pWeightQ q γ = (1 + (q : ℝ) ^ (1 - γ))⁻¹ := by
      unfold pWeightQ hValQ
      have hbne : ((q : ℝ) / 2) ^ γ / (q : ℝ) ≠ 0 := ne_of_gt hqg_pos
      have h1 : (2 : ℝ) ^ (-γ) = (q : ℝ) ^ (1 - γ) * (((q : ℝ) / 2) ^ γ / (q : ℝ)) := by
        rw [← hratio]; field_simp [hbne]
      rw [h1]
      have hden : (0 : ℝ) < 1 + (q : ℝ) ^ (1 - γ) := by
        have := Real.rpow_pos_of_pos hq_pos (1 - γ); linarith
      field_simp [hbne, ne_of_gt hden]; ring
    have hq1g_pos : (0 : ℝ) < (q : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hq_pos (1 - γ)
    have hp_pos : 0 < pWeightQ q γ := by rw [hp_inv]; positivity
    have hp_lt1 : pWeightQ q γ < 1 := by
      rw [hp_inv, inv_lt_one_iff₀]; right; linarith
    have hrho : rho2Q q γ = (q : ℝ) / (1 + 2 * (q : ℝ) ^ (1 - γ)) := by
      unfold rho2Q; rw [hp_inv]
      have hd1 : (1 + (q : ℝ) ^ (1 - γ)) ≠ 0 := by linarith
      have hd2 : (1 + 2 * (q : ℝ) ^ (1 - γ)) ≠ 0 := by linarith
      have h2m : 2 - (1 + (q : ℝ) ^ (1 - γ))⁻¹ = (1 + 2 * (q : ℝ) ^ (1 - γ)) / (1 + (q : ℝ) ^ (1 - γ)) := by
        field_simp [hd1]; ring
      rw [h2m]; field_simp [hd1, hd2]
    have hiff : rho2Q q γ < 1 ↔ γ < gammaCritQ q := by
      rw [hrho]
      have hd2 : (0 : ℝ) < 1 + 2 * (q : ℝ) ^ (1 - γ) := by linarith
      rw [div_lt_one hd2]
      have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
      have hqm1_pos : (0 : ℝ) < ((q : ℝ) - 1) / 2 := by
        have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        linarith
      have h1 : (q : ℝ) < 1 + 2 * (q : ℝ) ^ (1 - γ) ↔ ((q : ℝ) - 1) / 2 < (q : ℝ) ^ (1 - γ) := by
        constructor <;> intro h <;> linarith
      rw [h1]
      have h2 : ((q : ℝ) - 1) / 2 < (q : ℝ) ^ (1 - γ) ↔
          Real.log (((q : ℝ) - 1) / 2) < Real.log ((q : ℝ) ^ (1 - γ)) :=
        (Real.log_lt_log_iff hqm1_pos hq1g_pos).symm
      rw [h2, Real.log_rpow hq_pos]
      unfold gammaCritQ
      constructor
      · intro h
        have hdiv : Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ) < 1 - γ :=
          (div_lt_iff₀ hlogq).mpr h
        linarith
      · intro h
        have hdiv : Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ) < 1 - γ := by linarith
        exact (div_lt_iff₀ hlogq).mp hdiv
    exact ⟨hp_pos, hp_lt1, hp_inv, hrho, hiff⟩
  refine ⟨?_, hphase, ?_⟩
  · intro q v_min k _ hq hq3 p hp0 hp1 f g hfeq
    have hbij2 : Function.Bijective (fun y : ZMod (q ^ (k + 2)) => (2 : ZMod (q ^ (k + 2))) * y) := by
      have hu := isUnit_two_zmod_odd_pow q (k + 2) hq
      constructor
      · intro a b hab; exact hu.mul_left_cancel hab
      · intro y; refine ⟨inv2OddPow q (k + 2) hq * y, ?_⟩
        dsimp only; rw [← mul_assoc, two_mul_inv2OddPow, one_mul]
    have hsum_dbl : ∑ y : ZMod (q ^ (k + 2)), g (2 * y) ^ 2 =
        ∑ y : ZMod (q ^ (k + 2)), g y ^ 2 :=
      Fintype.sum_bijective (fun y : ZMod (q ^ (k + 2)) => (2 : ZMod (q ^ (k + 2))) * y)
        hbij2 _ _ (fun _ => rfl)
    have hsq : ∀ y : ZMod (q ^ (k + 2)),
        g y ^ 2 = (1 - p) ^ 2 * g (2 * y) ^ 2 +
          2 * (1 - p) * g (2 * y) * syrSourceQ q v_min p (k + 1) f y +
          syrSourceQ q v_min p (k + 1) f y ^ 2 := by
      intro y
      have h := hfeq y
      have hg : g y = (1 - p) * g (2 * y) + syrSourceQ q v_min p (k + 1) f y := by linarith
      rw [hg]; ring
    have hsum_sq : ∑ y : ZMod (q ^ (k + 2)), g y ^ 2 =
        (1 - p) ^ 2 * ∑ y : ZMod (q ^ (k + 2)), g y ^ 2 +
        2 * (1 - p) * ∑ y : ZMod (q ^ (k + 2)), g (2 * y) * syrSourceQ q v_min p (k + 1) f y +
        ∑ y : ZMod (q ^ (k + 2)), syrSourceQ q v_min p (k + 1) f y ^ 2 := by
      conv_lhs => rw [Finset.sum_congr rfl (fun y _ => hsq y)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dbl]
      have hmid : ∑ y : ZMod (q ^ (k + 2)), 2 * (1 - p) * g (2 * y) * syrSourceQ q v_min p (k + 1) f y =
          2 * (1 - p) * ∑ y : ZMod (q ^ (k + 2)), g (2 * y) * syrSourceQ q v_min p (k + 1) f y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [hmid]
    set A := Finset.univ.filter (fun y : ZMod (q ^ (k + 2)) => (2 ^ v_min * y.val) % q = 1)
    have hsrc_zero : ∀ y : ZMod (q ^ (k + 2)), y ∉ A → syrSourceQ q v_min p (k + 1) f y = 0 := by
      intro y hy
      have hnot : (2 ^ v_min * y.val) % q ≠ 1 := by
        intro h1; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      unfold syrSourceQ; simp only [hnot, ↓reduceIte]
    have hsum_S2 : ∑ y : ZMod (q ^ (k + 2)), syrSourceQ q v_min p (k + 1) f y ^ 2 =
        ((q : ℝ) * p) ^ 2 * ∑ x : ZMod (q ^ (k + 1)), f x ^ 2 := by
      have hfilt : ∑ y : ZMod (q ^ (k + 2)), syrSourceQ q v_min p (k + 1) f y ^ 2 =
          ∑ y ∈ A, syrSourceQ q v_min p (k + 1) f y ^ 2 := by
        symm; apply Finset.sum_subset (Finset.subset_univ A)
        intro y _ hy; rw [hsrc_zero y hy]; ring
      rw [hfilt]; dsimp only [A]
      rw [← branchEmbQ_image_eq_act q v_min (k + 1) hq hq3,
        Finset.sum_image (fun a _ b _ h => branchEmbQ_inj q v_min (k + 1) hq hq3 h),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [syrSourceQ_branchEmbQ q v_min (k + 1) hq hq3 p f x]; ring
    have hsum_gS : ∑ y : ZMod (q ^ (k + 2)), g (2 * y) * syrSourceQ q v_min p (k + 1) f y =
        ((q : ℝ) * p) * ∑ x : ZMod (q ^ (k + 1)), g (2 * branchEmbQ q v_min (k + 1) hq x) * f x := by
      have hfilt : ∑ y : ZMod (q ^ (k + 2)), g (2 * y) * syrSourceQ q v_min p (k + 1) f y =
          ∑ y ∈ A, g (2 * y) * syrSourceQ q v_min p (k + 1) f y := by
        symm; apply Finset.sum_subset (Finset.subset_univ A)
        intro y _ hy; rw [hsrc_zero y hy, mul_zero]
      rw [hfilt]; dsimp only [A]
      rw [← branchEmbQ_image_eq_act q v_min (k + 1) hq hq3,
        Finset.sum_image (fun a _ b _ h => branchEmbQ_inj q v_min (k + 1) hq hq3 h),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [syrSourceQ_branchEmbQ q v_min (k + 1) hq hq3 p f x]; ring
    have hfull : (q ^ (k + 2) : ℝ)⁻¹ * ∑ y : ZMod (q ^ (k + 2)), g y ^ 2 =
        ((q : ℝ) * p / (2 - p)) * ((q ^ (k + 1) : ℝ)⁻¹ * ∑ x : ZMod (q ^ (k + 1)), f x ^ 2) +
        (2 * (1 - p) / (2 - p)) *
          ((q ^ (k + 1) : ℝ)⁻¹ *
            ∑ x : ZMod (q ^ (k + 1)), g (2 * branchEmbQ q v_min (k + 1) hq x) * f x) := by
      rw [hsum_S2, hsum_gS] at hsum_sq
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hqk_ne : ((q : ℝ) ^ (k + 1)) ≠ 0 := pow_ne_zero (k + 1) hq_ne
      have hp_ne : p ≠ 0 := ne_of_gt hp0
      have h2p_ne : 2 - p ≠ 0 := by linarith
      have hkey : p * (2 - p) * ∑ y : ZMod (q ^ (k + 2)), g y ^ 2 =
          ((q : ℝ) * p) ^ 2 * ∑ x : ZMod (q ^ (k + 1)), f x ^ 2 +
          2 * (1 - p) * ((q : ℝ) * p) *
            ∑ x : ZMod (q ^ (k + 1)), g (2 * branchEmbQ q v_min (k + 1) hq x) * f x := by
        linarith
      rw [pow_succ (q : ℝ) (k + 1)]
      field_simp [hq_ne, hqk_ne, h2p_ne]
      have hcancel : p * ((∑ y : ZMod (q ^ (k + 2)), g y ^ 2) * (2 - p)) =
          p * ((q : ℝ) * ((q : ℝ) * p * ∑ x : ZMod (q ^ (k + 1)), f x ^ 2 +
            2 * (1 - p) *
              ∑ x : ZMod (q ^ (k + 1)), g (2 * branchEmbQ q v_min (k + 1) hq x) * f x)) := by
        linear_combination hkey
      exact mul_left_cancel₀ hp_ne hcancel
    refine ⟨hfull, ?_⟩
    intro hf0 hg0
    have hsum_gU : ∑ y ∈ unitSetQ q (k + 2), g y ^ 2 = ∑ y : ZMod (q ^ (k + 2)), g y ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      have hy0 : y.val % q = 0 := by
        by_contra hne; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hg0 y hy0]; ring
    have hsum_fU : ∑ x ∈ unitSetQ q (k + 1), f x ^ 2 = ∑ x : ZMod (q ^ (k + 1)), f x ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hx0 : x.val % q = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hf0 x hx0]; ring
    have hsum_cU : ∑ x ∈ unitSetQ q (k + 1), g (2 * branchEmbQ q v_min (k + 1) hq x) * f x =
        ∑ x : ZMod (q ^ (k + 1)), g (2 * branchEmbQ q v_min (k + 1) hq x) * f x := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hx0 : x.val % q = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hf0 x hx0, mul_zero]
    rw [hsum_gU, hsum_fU, hsum_cU]
    have hqm1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - 1 ≠ 0)
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hqk_ne : (q : ℝ) ^ k ≠ 0 := pow_ne_zero k hq_ne
    have hL : ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * ((q ^ (k + 2) : ℝ)⁻¹ * ∑ y : ZMod (q ^ (k + 2)), g y ^ 2) =
        (((q - 1) * q ^ (k + 1) : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (q ^ (k + 2)), g y ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_pow, pow_succ (q : ℝ) (k + 1)]
      field_simp [hq_ne, hqm1_ne, hqk_ne]
    have hR : ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * ((q ^ (k + 1) : ℝ)⁻¹) =
        (((q - 1) * q ^ k : ℕ) : ℝ)⁻¹ := by
      rw [Nat.cast_mul, Nat.cast_pow, pow_succ (q : ℝ) k]
      field_simp [hq_ne, hqm1_ne, hqk_ne]
    rw [← hL, hfull, mul_add]
    congr 1
    · calc ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * (((q : ℝ) * p / (2 - p)) * ((q ^ (k + 1) : ℝ)⁻¹ * ∑ x, f x ^ 2))
          = ((q : ℝ) * p / (2 - p)) * ((((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * (q ^ (k + 1) : ℝ)⁻¹) * ∑ x, f x ^ 2) := by ring
        _ = ((q : ℝ) * p / (2 - p)) * ((((q - 1) * q ^ k : ℕ) : ℝ)⁻¹ * ∑ x, f x ^ 2) := by rw [hR]
    · calc ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) *
              ((2 * (1 - p) / (2 - p)) * ((q ^ (k + 1) : ℝ)⁻¹ * ∑ x, g (2 * branchEmbQ q v_min (k + 1) hq x) * f x))
          = (2 * (1 - p) / (2 - p)) *
              ((((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * (q ^ (k + 1) : ℝ)⁻¹) *
                ∑ x, g (2 * branchEmbQ q v_min (k + 1) hq x) * f x) := by ring
        _ = (2 * (1 - p) / (2 - p)) *
              ((((q - 1) * q ^ k : ℕ) : ℝ)⁻¹ *
                ∑ x, g (2 * branchEmbQ q v_min (k + 1) hq x) * f x) := by rw [hR]
  · -- Specializations q = 3, 5, 7
    have hgc3 : gammaCritQ 3 = 1 := by
      unfold gammaCritQ
      have h1 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
      rw [h1, Real.log_one, zero_div, sub_zero]
    have h3 := hphase 3 (by decide)
    have hrho3_1 : rho2Q 3 1 = 1 := by
      rw [(h3 1).2.2.2.1]; norm_num
    have hp3_1 : pWeightQ 3 1 = 1 / 2 := by
      rw [(h3 1).2.2.1]; norm_num
    have hgc5 : (5 / 9 : ℝ) < gammaCritQ 5 ∧ gammaCritQ 5 < (4 / 7 : ℝ) := by
      unfold gammaCritQ
      have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
      have h52 : (((5 : ℕ) : ℝ) - 1) / 2 = 2 := by norm_num
      rw [h52, show ((5 : ℕ) : ℝ) = (5 : ℝ) by norm_num]
      constructor
      · have hlt : (2 : ℝ) ^ (9 : ℕ) < (5 : ℝ) ^ (4 : ℕ) := by norm_num
        have hlog := Real.log_lt_log (by positivity) hlt
        rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
        have hdiv : Real.log 2 / Real.log 5 < 4 / 9 := by
          rw [div_lt_iff₀ hlog5]; linarith
        linarith
      · have hlt : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
        have hlog := Real.log_lt_log (by positivity) hlt
        rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
        have hdiv : 3 / 7 < Real.log 2 / Real.log 5 := by
          rw [lt_div_iff₀ hlog5]; linarith
        linarith
    have h5_sub : rho2Q 5 (45 / 100) < 1 :=
      (hphase 5 (by decide) (45 / 100)).2.2.2.2.mpr (by linarith [hgc5.1])
    have h5_sup : 1 < rho2Q 5 (60 / 100) := by
      have hge : 1 ≤ rho2Q 5 (60 / 100) := by
        by_contra hlt
        have hlt2 := (hphase 5 (by decide) (60 / 100)).2.2.2.2.mp (not_le.mp hlt)
        linarith [hgc5.2]
      have hne : rho2Q 5 (60 / 100) ≠ 1 := by
        intro heq
        rw [(hphase 5 (by decide) (60 / 100)).2.2.2.1] at heq
        have hd : (0 : ℝ) < 1 + 2 * (5 : ℝ) ^ (1 - (60 / 100 : ℝ)) := by
          have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) (1 - (60 / 100 : ℝ)); linarith
        have heq2 : (5 : ℝ) ^ (1 - (60 / 100 : ℝ)) = 2 := by
          have := (div_eq_one_iff_eq (ne_of_gt hd)).mp heq
          push_cast at this; linarith
        have hlog := congrArg Real.log heq2
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at hlog
        have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
        have hdiv : Real.log 2 / Real.log 5 = 40 / 100 := by
          rw [div_eq_iff (ne_of_gt hlog5)]; linarith
        have hlt : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
        have hlog' := Real.log_lt_log (by positivity) hlt
        rw [Real.log_pow, Real.log_pow] at hlog'; push_cast at hlog'
        have : 3 / 7 < Real.log 2 / Real.log 5 := by rw [lt_div_iff₀ hlog5]; linarith
        linarith
      exact lt_of_le_of_ne hge hne.symm
    have hgc7 : (3 / 7 : ℝ) < gammaCritQ 7 ∧ gammaCritQ 7 < (4 / 9 : ℝ) := by
      unfold gammaCritQ
      have hlog7 : 0 < Real.log (7 : ℝ) := Real.log_pos (by norm_num)
      have h73 : (((7 : ℕ) : ℝ) - 1) / 2 = 3 := by norm_num
      rw [h73, show ((7 : ℕ) : ℝ) = (7 : ℝ) by norm_num]
      constructor
      · have hlt : (3 : ℝ) ^ (7 : ℕ) < (7 : ℝ) ^ (4 : ℕ) := by norm_num
        have hlog := Real.log_lt_log (by positivity) hlt
        rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
        have hdiv : Real.log 3 / Real.log 7 < 4 / 7 := by rw [div_lt_iff₀ hlog7]; linarith
        linarith
      · have hlt : (7 : ℝ) ^ (5 : ℕ) < (3 : ℝ) ^ (9 : ℕ) := by norm_num
        have hlog := Real.log_lt_log (by positivity) hlt
        rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
        have hdiv : 5 / 9 < Real.log 3 / Real.log 7 := by rw [lt_div_iff₀ hlog7]; linarith
        linarith
    exact ⟨⟨hgc3, fun γ => by rw [(h3 γ).2.2.2.2, hgc3], hrho3_1, hp3_1⟩,
      ⟨hgc5.1, hgc5.2, h5_sub, h5_sup⟩, hgc7⟩

/-!
## Section 2: `[MA1]` Exact `p`-Deformed `3`-Adic `T_4`-Resolvent Martingale &
## Exact `z_L(γ) = (2/3) h_L` Perron Reconciliation
-/

private lemma two_pow_mod3_cases (v : ℕ) :
    (v % 2 = 0 → 2 ^ v % 3 = 1) ∧ (v % 2 = 1 → 2 ^ v % 3 = 2) := by
  induction v with
  | zero => constructor <;> intro h <;> omega
  | succ v ih =>
    constructor <;> intro h
    · have h1 := ih.2 (by omega); rw [pow_succ, Nat.mul_mod, h1]
    · have h0 := ih.1 (by omega); rw [pow_succ, Nat.mul_mod, h0]

private lemma two_pow_mod3_ne_zero (v : ℕ) : 2 ^ v % 3 ≠ 0 := by
  by_cases h : v % 2 = 0
  · rw [(two_pow_mod3_cases v).1 h]; decide
  · rw [(two_pow_mod3_cases v).2 (by omega)]; decide

private lemma val_mod3_two_pow_mul (N a : ℕ) (y : ZMod (3 ^ (N + 1))) :
    (((2 : ZMod (3 ^ (N + 1))) ^ a * y).val) % 3 = (2 ^ a * y.val) % 3 :=
  val_mod_q_two_pow_mul 3 N a y

private lemma projMod3_mod3_eq (N : ℕ) (hN : 1 ≤ N) (u : ZMod (3 ^ (N + 1))) :
    (projMod3 N u).val % 3 = u.val % 3 := by
  have hp : projMod3 N u = (u.val : ZMod (3 ^ N)) := by
    unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val u]
    rw [map_natCast]
  rw [hp, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma projMod3_inv2Three (N : ℕ) : projMod3 N (inv2Three (N + 1)) = inv2Three N := by
  have h1 : (2 : ZMod (3 ^ N)) * projMod3 N (inv2Three (N + 1)) = 1 := by
    have h := congrArg (projMod3 N) (two_mul_inv2Three (N + 1))
    rw [map_mul, map_ofNat, map_one] at h; exact h
  have h2 : (2 : ZMod (3 ^ N)) * projMod3 N (inv2Three (N + 1)) = (2 : ZMod (3 ^ N)) * inv2Three N := by
    rw [h1, two_mul_inv2Three]
  exact (isUnit_two_zmod3 N).mul_left_cancel h2

private lemma t4Map3_mod3 (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    (t4Map3 N x).val % 3 = (x.val + 1) % 3 := by
  have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; omega

private lemma t4Map3_iterate_val (N r : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[r] y = (4 : ZMod (3 ^ N)) ^ r * y + ∑ j ∈ Finset.range r, (4 : ZMod (3 ^ N)) ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ']
    unfold t4Map3
    rw [pow_succ' (4 : ZMod (3 ^ N)) r, mul_add, ← mul_assoc, Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range r, (4 : ZMod (3 ^ N)) * (4 : ZMod (3 ^ N)) ^ k =
        ∑ k ∈ Finset.range r, (4 : ZMod (3 ^ N)) ^ (k + 1) :=
      Finset.sum_congr rfl (fun k _ => by rw [pow_succ'])
    rw [hsum, pow_zero]; ring

private lemma four_pow_three_pow_eq_one (N : ℕ) :
    (4 : ZMod (3 ^ N)) ^ (3 ^ N) = 1 := by
  rcases N with _ | N
  · rw [zmod_pow_zero_eq_zero 3 ((4 : ZMod (3 ^ 0)) ^ (3 ^ 0)), zmod_pow_zero_eq_zero 3 1]
  · have htot : Nat.totient (3 ^ (N + 1)) = 2 * 3 ^ N := by
      rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos N), show N + 1 - 1 = N by omega]; ring
    have hmod2 : (4 ^ (3 ^ (N + 1))) % 3 ^ (N + 1) = 1 % 3 ^ (N + 1) := by
      have hpow : 4 ^ (3 ^ (N + 1)) = (2 ^ (2 * 3 ^ N)) ^ 3 := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ']; ring_nf
      have h2tot : 2 ^ (2 * 3 ^ N) % 3 ^ (N + 1) = 1 % 3 ^ (N + 1) := by
        rw [← htot]; exact Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right (N + 1))
      rw [hpow, Nat.pow_mod, h2tot, ← Nat.pow_mod, one_pow]
    apply ZMod.val_injective (3 ^ (N + 1))
    rw [show ((4 : ZMod (3 ^ (N + 1))) ^ (3 ^ (N + 1))) = ((4 ^ (3 ^ (N + 1)) : ℕ) : ZMod (3 ^ (N + 1))) by push_cast; rfl,
      show (1 : ZMod (3 ^ (N + 1))) = ((1 : ℕ) : ZMod (3 ^ (N + 1))) by push_cast; rfl,
      ZMod.val_natCast, ZMod.val_natCast, hmod2]

private lemma t4Map3_iterate_period (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[3 ^ N] y = y := by
  rw [t4Map3_iterate_val, four_pow_three_pow_eq_one, one_mul]
  have hsum0 : ∑ j ∈ Finset.range (3 ^ N), (4 : ZMod (3 ^ N)) ^ j = 0 := by
    rcases N with _ | N
    · exact zmod_pow_zero_eq_zero 3 _
    · have h4N : 3 ^ (N + 2) ∣ 4 ^ (3 ^ (N + 1)) - 1 := by
        have htot : Nat.totient (3 ^ (N + 2)) = 2 * 3 ^ (N + 1) := by
          rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos (N + 1)), show N + 2 - 1 = N + 1 by omega]; ring
        have h2mod : 2 ^ (2 * 3 ^ (N + 1)) % 3 ^ (N + 2) = 1 % 3 ^ (N + 2) := by
          rw [← htot]; exact Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right (N + 2))
        have h4eq : 4 ^ (3 ^ (N + 1)) = 2 ^ (2 * 3 ^ (N + 1)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        rw [h4eq]
        have h1lt : 1 < 3 ^ (N + 2) := by
          have h3 : 3 ^ 2 ≤ 3 ^ (N + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.mod_eq_of_lt h1lt] at h2mod
        have hdm := Nat.div_add_mod (2 ^ (2 * 3 ^ (N + 1))) (3 ^ (N + 2))
        rw [h2mod] at hdm
        exact ⟨2 ^ (2 * 3 ^ (N + 1)) / 3 ^ (N + 2), by omega⟩
      have hnat : 3 * ∑ j ∈ Finset.range (3 ^ (N + 1)), 4 ^ j = 4 ^ (3 ^ (N + 1)) - 1 := by
        have htele : ∀ m : ℕ, 3 * ∑ j ∈ Finset.range m, 4 ^ j + 1 = 4 ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, mul_add, pow_succ]; omega
        have h := htele (3 ^ (N + 1)); omega
      have hdvd : 3 ^ (N + 1) ∣ ∑ j ∈ Finset.range (3 ^ (N + 1)), 4 ^ j := by
        rw [← hnat, pow_succ' 3 (N + 1)] at h4N
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h4N
      have hcast : ∑ j ∈ Finset.range (3 ^ (N + 1)), (4 : ZMod (3 ^ (N + 1))) ^ j =
          ((∑ j ∈ Finset.range (3 ^ (N + 1)), 4 ^ j : ℕ) : ZMod (3 ^ (N + 1))) := by
        push_cast; rfl
      rw [hcast, ZMod.natCast_eq_zero_iff]; exact hdvd
  rw [hsum0, add_zero]

private lemma t4Map3_bijective (N : ℕ) : Function.Bijective (t4Map3 N) := by
  have hu4 : IsUnit (4 : ZMod (3 ^ N)) := by
    convert (isUnit_two_zmod3 N).mul (isUnit_two_zmod3 N); norm_num
  let inv4 : ZMod (3 ^ N) := inv2Three N * inv2Three N
  have h4inv : (4 : ZMod (3 ^ N)) * inv4 = 1 := by
    dsimp only [inv4]; have h := two_mul_inv2Three N; linear_combination (2 * inv2Three N + 1) * h
  constructor
  · intro a b hab
    unfold t4Map3 at hab
    exact hu4.mul_left_cancel (add_right_cancel hab)
  · intro y
    refine ⟨inv4 * (y - 1), ?_⟩
    unfold t4Map3; rw [← mul_assoc, h4inv, one_mul]; ring

private lemma mem_activeUnitSet3_iff (N : ℕ) (u : ZMod (3 ^ N)) :
    u ∈ activeUnitSet3 N ↔ u.val % 3 ≠ 0 := by
  unfold activeUnitSet3 unitSetQ; simp

private lemma one_sub_q_sq_pow_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    0 < 1 - (q ^ 2) ^ (3 ^ N) := by
  have hq2_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  have hpow_lt : (q ^ 2) ^ (3 ^ N) < 1 := by
    calc (q ^ 2) ^ (3 ^ N) ≤ (q ^ 2) ^ 1 := pow_le_pow_of_le_one hq2_nonneg (le_of_lt hq2_lt1) (three_pow_pos N)
      _ = q ^ 2 := pow_one _
      _ < 1 := hq2_lt1
  linarith

private lemma resolventP3_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    resolventP3 q N f y - q ^ 2 * resolventP3 q N f (t4Map3 N y) = f y := by
  unfold resolventP3
  have hden_ne : (1 - (q ^ 2) ^ (3 ^ N)) ≠ 0 := ne_of_gt (one_sub_q_sq_pow_pos q hq0 hq1 N)
  have hshift :
      q ^ 2 * ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y)) =
        (∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] y)) -
          (1 - (q ^ 2) ^ (3 ^ N)) * f y := by
    rw [Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.range (3 ^ N),
        q ^ 2 * ((q ^ 2) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y))) =
          (q ^ 2) ^ (r + 1) * f ((t4Map3 N)^[r + 1] y) := by
      intro r _; rw [Function.iterate_succ_apply, pow_succ']; ring
    rw [Finset.sum_congr rfl hterm]
    have hs1 := Finset.sum_range_succ (fun r : ℕ => (q ^ 2) ^ r * f ((t4Map3 N)^[r] y)) (3 ^ N)
    have hs2 := Finset.sum_range_succ' (fun r : ℕ => (q ^ 2) ^ r * f ((t4Map3 N)^[r] y)) (3 ^ N)
    rw [t4Map3_iterate_period N y] at hs1
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul] at hs2
    linarith
  have hmul :
      (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
        ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] y) -
      q ^ 2 * ((1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
        ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y))) =
      (1 - (q ^ 2) ^ (3 ^ N))⁻¹ *
        ((∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] y)) -
          q ^ 2 * ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] (t4Map3 N y))) := by
    ring
  rw [hmul, hshift]; field_simp [hden_ne]; ring

private lemma resolventP3_unique (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f g : ZMod (3 ^ N) → ℝ) (h : ∀ y : ZMod (3 ^ N), g y - q ^ 2 * g (t4Map3 N y) = f y)
    (y : ZMod (3 ^ N)) : g y = resolventP3 q N f y := by
  have htele : ∀ m : ℕ, ∑ r ∈ Finset.range m, (q ^ 2) ^ r * f ((t4Map3 N)^[r] y) =
      g y - (q ^ 2) ^ m * g ((t4Map3 N)^[m] y) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← h ((t4Map3 N)^[m] y), Function.iterate_succ_apply', pow_succ]
      ring
  have hM := htele (3 ^ N)
  rw [t4Map3_iterate_period N y] at hM
  unfold resolventP3
  have hden_ne : (1 - (q ^ 2) ^ (3 ^ N)) ≠ 0 := ne_of_gt (one_sub_q_sq_pow_pos q hq0 hq1 N)
  rw [hM]; field_simp [hden_ne]

private lemma resolventP3_sub (q : ℝ) (N : ℕ) (f1 f2 : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    resolventP3 q N (fun x => f1 x - f2 x) y = resolventP3 q N f1 y - resolventP3 q N f2 y := by
  unfold resolventP3
  have hsum : ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * (f1 ((t4Map3 N)^[r] y) - f2 ((t4Map3 N)^[r] y)) =
      (∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f1 ((t4Map3 N)^[r] y)) -
      (∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f2 ((t4Map3 N)^[r] y)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [hsum, mul_sub]

private lemma liftEP3_sub (v_min : ℕ) (p : ℝ) (N : ℕ) (f1 f2 : ZMod (3 ^ N) → ℝ)
    (y : ZMod (3 ^ (N + 1))) :
    liftEP3 v_min p N (fun x => f1 x - f2 x) y = liftEP3 v_min p N f1 y - liftEP3 v_min p N f2 y := by
  unfold liftEP3
  by_cases h0 : y.val % 3 = 0
  · simp only [h0, ↓reduceIte, sub_self]
  · by_cases h1 : (2 ^ v_min * y.val) % 3 = 1
    · simp only [h0, h1, ↓reduceIte]; ring
    · simp only [h0, h1, ↓reduceIte]; ring

private lemma syrStepLP3_two_term_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    syrStepLP3 v_min p N f y - (1 - p) * syrStepLP3 v_min p N f (2 * y) =
      syrSourceQ 3 v_min p N f y := by
  unfold syrStepLP3 liftEP3 syrSourceQ
  push_cast
  by_cases hy0 : y.val % 3 = 0
  · have h2y0 : (2 * y).val % 3 = 0 := by
      have h := val_mod3_two_pow_mul N 1 y
      simp only [pow_one] at h; rw [h, Nat.mul_mod, hy0]
    have hact : (2 ^ v_min * y.val) % 3 ≠ 1 := by rw [Nat.mul_mod, hy0]; omega
    simp only [hy0, h2y0, hact, ↓reduceIte]; ring
  · have h2y_ne : (2 * y).val % 3 ≠ 0 := by
      have h := val_mod3_two_pow_mul N 1 y
      simp only [pow_one] at h; rw [h]; omega
    have h2y_mod : (2 ^ v_min * (2 * y).val) % 3 = (2 ^ (v_min + 1) * y.val) % 3 := by
      have h := val_mod3_two_pow_mul N 1 y
      simp only [pow_one] at h
      rw [Nat.mul_mod, h, ← Nat.mul_mod, ← mul_assoc, ← pow_succ]
    have h2_arg : (2 : ZMod (3 ^ (N + 1))) ^ v_min * (2 * y) =
        (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y := by
      rw [pow_succ (2 : ZMod (3 ^ (N + 1))) v_min]; ring
    by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · have h2_not : (2 ^ v_min * (2 * y).val) % 3 ≠ 1 := by
        rw [h2y_mod, pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
          Nat.mul_mod, hact]; decide
      simp only [hy0, h2y_ne, hact, h2_not, ↓reduceIte]
      have h4_arg : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1 =
          4 * ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1) + 3 := by
        rw [pow_succ (2 : ZMod (3 ^ (N + 1))) v_min]; ring
      have hdiv1 : 3 ∣ ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val := by
        have hval := val_mod3_two_pow_mul N v_min y
        have hmod1 : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val % 3 = 1 := by rw [hval, hact]
        have hpos : 1 ≤ ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val := by omega
        have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val =
            ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val - 1 := by
          have h1 : (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val - 1 : ℕ) < 3 ^ (N + 1) := by
            have := ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val_lt; omega
          have heq : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1 =
              ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
            rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt h1]
        rw [hsub]; exact Nat.dvd_of_mod_eq_zero (by omega)
      set x : ZMod (3 ^ N) := ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
      have ht4x : ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1).val / 3 : ℕ) : ZMod (3 ^ N)) =
          t4Map3 N x := by
        have hmul3 : ((3 * (4 * (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3) + 1) : ℕ) :
            ZMod (3 ^ (N + 1))) = (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1 := by
          rw [h4_arg]
          have h3q : 3 * (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3) =
              ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val := Nat.mul_div_cancel' hdiv1
          have hnat : 3 * (4 * (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3) + 1) =
              4 * ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val + 3 := by omega
          rw [hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]; norm_num
        have hval_eq := congrArg ZMod.val hmul3
        rw [ZMod.val_natCast] at hval_eq
        set b := 4 * (((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3) + 1
        have hdiv_mod : (3 * b) % (3 ^ (N + 1)) / 3 = b % 3 ^ N := by
          rw [pow_succ' 3 N, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide : 0 < 3)]
        rw [← hval_eq, hdiv_mod, ZMod.natCast_mod]
        unfold t4Map3; dsimp only [b, x]; push_cast; ring
      rw [ht4x]
      have hres := resolventP3_eq (1 - p) (by linarith) (by linarith) N f x
      have hmul3p := congrArg ((3 * p) * ·) hres
      linarith only [hmul3p]
    · have h2_act : (2 ^ v_min * (2 * y).val) % 3 = 1 := by
        have h2v_ne := two_pow_mod3_ne_zero v_min
        have h1 : (2 ^ v_min * y.val) % 3 = 2 := by
          have hnz : (2 ^ v_min * y.val) % 3 ≠ 0 := by
            intro h0
            have h3 : 3 ∣ 2 ^ v_min * y.val := Nat.dvd_of_mod_eq_zero h0
            rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3 with hd | hd
            · exact h2v_ne (Nat.mod_eq_zero_of_dvd hd)
            · exact hy0 (Nat.mod_eq_zero_of_dvd hd)
          omega
        rw [h2y_mod, pow_succ 2 v_min, show 2 ^ v_min * 2 * y.val = (2 ^ v_min * y.val) * 2 by ring,
          Nat.mul_mod, h1]
      simp only [hy0, h2y_ne, hact, h2_act, ↓reduceIte]
      rw [h2_arg]; ring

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
  unfold avgFiber3
  congr 1
  set r := (4 * x.val + 1) % 3 ^ N
  set q := (4 * x.val + 1) / 3 ^ N
  have hr : (t4Map3 N x).val = r := by
    have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
      unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
      push_cast; rfl
    rw [heq, ZMod.val_natCast]
  have hterm : ∀ j ∈ Finset.range 3,
      f (t4Map3 (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) =
        f (((r + ((q + 4 * j) % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
    intro j _
    congr 1
    unfold t4Map3
    have hdm : 4 * x.val + 1 = 3 ^ N * q + r := (Nat.div_add_mod (4 * x.val + 1) (3 ^ N)).symm
    have hnat : 4 * (x.val + j * 3 ^ N) + 1 = r + (q + 4 * j) * 3 ^ N := by linarith
    have heq1 : (4 : ZMod (3 ^ (N + 1))) * ((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) + 1 =
        ((r + (q + 4 * j) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [← hnat]; push_cast; rfl
    rw [heq1]
    apply ZMod.val_injective (3 ^ (N + 1))
    rw [ZMod.val_natCast, ZMod.val_natCast]
    have hdm3 := Nat.div_add_mod (q + 4 * j) 3
    have hdiff : r + (q + 4 * j) * 3 ^ N =
        (r + ((q + 4 * j) % 3) * 3 ^ N) + ((q + 4 * j) / 3) * 3 ^ (N + 1) := by
      have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
      rw [hp]; calc r + (q + 4 * j) * 3 ^ N
          = r + (3 * ((q + 4 * j) / 3) + (q + 4 * j) % 3) * 3 ^ N := by rw [hdm3]
        _ = (r + ((q + 4 * j) % 3) * 3 ^ N) + ((q + 4 * j) / 3) * (3 * 3 ^ N) := by ring
    rw [hdiff, Nat.add_mul_mod_self_right]
  rw [Finset.sum_congr rfl hterm, hr]
  exact sum_range_three_perm (fun j => f (((r + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) q 4 (by decide)

private lemma avgFiber3_resolventP3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ N)) :
    avgFiber3 N (resolventP3 q (N + 1) f) x = resolventP3 q N (avgFiber3 N f) x := by
  apply resolventP3_unique q hq0 hq1 N (avgFiber3 N f) (avgFiber3 N (resolventP3 q (N + 1) f))
  intro z
  rw [← avgFiber3_t4Map3 N (resolventP3 q (N + 1) f) z]
  unfold avgFiber3
  rw [← mul_assoc, mul_comm (q ^ 2) ((3 : ℝ)⁻¹), mul_assoc, ← mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact resolventP3_eq q hq0 hq1 (N + 1) f _

private lemma avgFiber3_liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ)
    (y : ZMod (3 ^ (N + 1))) :
    avgFiber3 (N + 1) (liftEP3 v_min p (N + 1) f) y = liftEP3 v_min p N (avgFiber3 N f) y := by
  have hyj_mod3 : ∀ j : ℕ, (((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 = y.val % 3 := by
    intro j
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero (N + 1))),
      Nat.add_mod, Nat.mul_mod]
    have h3 : 3 ^ (N + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero N))
    rw [h3]; omega
  have hpre_sum : ∀ (e : ℕ), (2 ^ e * y.val) % 3 = 1 →
      ∑ j ∈ Finset.range 3,
        f ((((2 : ZMod (3 ^ (N + 2))) ^ e * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) :
          ZMod (3 ^ (N + 1))) =
      ∑ j ∈ Finset.range 3,
        f ((((((2 : ZMod (3 ^ (N + 1))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)).val + j * 3 ^ N : ℕ) :
          ZMod (3 ^ (N + 1))) := by
    intro e he
    set a := 2 ^ e
    have ha_ne : a % 3 ≠ 0 := two_pow_mod3_ne_zero e
    set r0 := (a * y.val) % 3 ^ (N + 1)
    set q0 := (a * y.val) / 3 ^ (N + 1)
    have hr0_mod : r0 % 3 = 1 := by
      dsimp only [r0]; rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]; exact he
    have hr0_pos : 1 ≤ r0 := by omega
    have hr0_lt : r0 < 3 ^ (N + 1) := Nat.mod_lt _ (three_pow_pos (N + 1))
    have hbase_val : (((((2 : ZMod (3 ^ (N + 1))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))).val =
        (r0 - 1) / 3 := by
      have ha_y : (2 : ZMod (3 ^ (N + 1))) ^ e * y = ((r0 : ℕ) : ZMod (3 ^ (N + 1))) := by
        have h1 : (2 : ZMod (3 ^ (N + 1))) ^ e * y = ((a * y.val : ℕ) : ZMod (3 ^ (N + 1))) := by
          dsimp only [a]; conv_lhs => rw [← ZMod.natCast_zmod_val y]
          push_cast; rfl
        rw [h1]; apply ZMod.val_injective (3 ^ (N + 1))
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr0_lt]
      have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ e * y - 1).val = r0 - 1 := by
        rw [ha_y]
        have heq : ((r0 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((r0 - 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [Nat.cast_sub hr0_pos, Nat.cast_one]
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hdiv_lt : (r0 - 1) / 3 < 3 ^ N := by
        have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
        exact Nat.div_lt_of_lt_mul (by omega)
      rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    have hterm : ∀ j ∈ Finset.range 3,
        f ((((2 : ZMod (3 ^ (N + 2))) ^ e * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) :
          ZMod (3 ^ (N + 1))) =
        f ((((r0 - 1) / 3 + ((q0 + a * j) % 3) * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
      intro j _
      congr 1
      have hdm : a * y.val = 3 ^ (N + 1) * q0 + r0 := (Nat.div_add_mod (a * y.val) (3 ^ (N + 1))).symm
      have hsub_val : ((2 : ZMod (3 ^ (N + 2))) ^ e *
          ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val =
          (r0 - 1) + ((q0 + a * j) % 3) * 3 ^ (N + 1) := by
        have hbig : (2 : ZMod (3 ^ (N + 2))) ^ e *
            ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1 =
            (((r0 - 1) + ((q0 + a * j) % 3) * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) := by
          have hdm3 := Nat.div_add_mod (q0 + a * j) 3
          have hnat : a * (y.val + j * 3 ^ (N + 1)) =
              (r0 - 1 + ((q0 + a * j) % 3) * 3 ^ (N + 1)) + 1 + ((q0 + a * j) / 3) * 3 ^ (N + 2) := by
            have hp : 3 ^ (N + 2) = 3 * 3 ^ (N + 1) := pow_succ' 3 (N + 1)
            rw [hp]
            have hr1 : r0 - 1 + 1 = r0 := Nat.sub_add_cancel hr0_pos
            calc a * (y.val + j * 3 ^ (N + 1))
                = a * y.val + a * j * 3 ^ (N + 1) := by ring
              _ = (3 ^ (N + 1) * q0 + r0) + a * j * 3 ^ (N + 1) := by rw [hdm]
              _ = r0 + (q0 + a * j) * 3 ^ (N + 1) := by ring
              _ = (r0 - 1 + 1) + (3 * ((q0 + a * j) / 3) + (q0 + a * j) % 3) * 3 ^ (N + 1) := by
                  rw [hr1, hdm3]
              _ = (r0 - 1 + ((q0 + a * j) % 3) * 3 ^ (N + 1)) + 1 +
                    ((q0 + a * j) / 3) * (3 * 3 ^ (N + 1)) := by ring
          have hcast : (2 : ZMod (3 ^ (N + 2))) ^ e *
              ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) =
              ((a * (y.val + j * 3 ^ (N + 1)) : ℕ) : ZMod (3 ^ (N + 2))) := by
            dsimp only [a]; push_cast; rfl
          rw [hcast, hnat, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
            ZMod.natCast_self, mul_zero, add_zero]; ring
        have hlt_big : (r0 - 1) + ((q0 + a * j) % 3) * 3 ^ (N + 1) < 3 ^ (N + 2) := by
          have hlt3 : (q0 + a * j) % 3 ≤ 2 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
          have hp : 3 ^ (N + 2) = 3 * 3 ^ (N + 1) := pow_succ' 3 (N + 1)
          have hm : ((q0 + a * j) % 3) * 3 ^ (N + 1) ≤ 2 * 3 ^ (N + 1) := Nat.mul_le_mul_right _ hlt3
          omega
        rw [hbig, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_big]
      rw [hsub_val]
      have hdiv_eq : ((r0 - 1) + ((q0 + a * j) % 3) * 3 ^ (N + 1)) / 3 =
          (r0 - 1) / 3 + ((q0 + a * j) % 3) * 3 ^ N := by
        have h3 : ((q0 + a * j) % 3) * 3 ^ (N + 1) = (((q0 + a * j) % 3) * 3 ^ N) * 3 := by
          rw [pow_succ 3 N]; ring
        rw [h3, Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
      rw [hdiv_eq]
    rw [Finset.sum_congr rfl hterm, hbase_val]
    exact sum_range_three_perm
      (fun j => f ((((r0 - 1) / 3 + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) q0 a ha_ne
  unfold avgFiber3 liftEP3
  by_cases hy0 : y.val % 3 = 0
  · simp only [hy0, ↓reduceIte]
    have h0 : ∑ j ∈ Finset.range 3,
        (if ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val % 3 = 0 then (0 : ℝ)
         else if (2 ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 = 1 then
           (3 * p) * f ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))
         else
           (3 * p * (1 - p)) * f ((((2 : ZMod (3 ^ (N + 2))) ^ (v_min + 1) * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have hj0 := hyj_mod3 j; rw [hy0] at hj0; simp only [hj0, ↓reduceIte]
    rw [h0, mul_zero]
  · by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · simp only [hy0, hact, ↓reduceIte]
      have hstep : ∑ j ∈ Finset.range 3,
          (if ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val % 3 = 0 then (0 : ℝ)
           else if (2 ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 = 1 then
             (3 * p) * f ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))
           else
             (3 * p * (1 - p)) * f ((((2 : ZMod (3 ^ (N + 2))) ^ (v_min + 1) * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))) =
          (3 * p) * ∑ j ∈ Finset.range 3,
            f ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj := hyj_mod3 j
        have hja : (2 ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 = 1 := by
          rw [Nat.mul_mod, hj, ← Nat.mul_mod, hact]
        simp only [hj, hy0, hja, ↓reduceIte]
      rw [hstep, hpre_sum v_min hact]; ring
    · simp only [hy0, hact, ↓reduceIte]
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
      have hstep : ∑ j ∈ Finset.range 3,
          (if ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val % 3 = 0 then (0 : ℝ)
           else if (2 ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 = 1 then
             (3 * p) * f ((((2 : ZMod (3 ^ (N + 2))) ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))
           else
             (3 * p * (1 - p)) * f ((((2 : ZMod (3 ^ (N + 2))) ^ (v_min + 1) * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1)))) =
          (3 * p * (1 - p)) * ∑ j ∈ Finset.range 3,
            f ((((2 : ZMod (3 ^ (N + 2))) ^ (v_min + 1) * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))) - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj := hyj_mod3 j
        have hja : (2 ^ v_min * ((y.val + j * 3 ^ (N + 1) : ℕ) : ZMod (3 ^ (N + 2))).val) % 3 ≠ 1 := by
          rw [Nat.mul_mod, hj, ← Nat.mul_mod]; exact hact
        simp only [hj, hy0, hja, ↓reduceIte]
      rw [hstep, hpre_sum (v_min + 1) hact2]; ring

private lemma hP3_level_one_vals (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    hP3 v_min p 1 0 = 0 ∧
    (v_min % 2 = 1 → hP3 v_min p 1 1 = 3 * (1 - p) / (2 - p) ∧ hP3 v_min p 1 2 = 3 / (2 - p)) ∧
    (v_min % 2 = 0 → hP3 v_min p 1 1 = 3 / (2 - p) ∧ hP3 v_min p 1 2 = 3 * (1 - p) / (2 - p)) := by
  have hres0 : resolventP3 (1 - p) 0 (fun _ => 1) 0 = (p * (2 - p))⁻¹ := by
    unfold resolventP3
    simp only [pow_zero, Finset.sum_range_one, pow_one, mul_one]
    congr 1; ring
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h2p_ne : 2 - p ≠ 0 := by linarith
  have h0 : hP3 v_min p 1 0 = 0 := by
    change syrStepLP3 v_min p 0 (fun _ => 1) 0 = 0
    unfold syrStepLP3 liftEP3; simp
  refine ⟨h0, ?_, ?_⟩
  · intro hodd
    have h2v : 2 ^ v_min % 3 = 2 := (two_pow_mod3_cases v_min).2 hodd
    have h1 : hP3 v_min p 1 1 = 3 * (1 - p) / (2 - p) := by
      change syrStepLP3 v_min p 0 (fun _ => 1) 1 = _
      unfold syrStepLP3 liftEP3
      have hv1 : (1 : ZMod (3 ^ 1)).val = 1 := rfl
      have hne0 : (1 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
      have hne1 : (2 ^ v_min * (1 : ZMod (3 ^ 1)).val) % 3 ≠ 1 := by rw [hv1, mul_one, h2v]; decide
      simp only [hne0, hne1, ↓reduceIte]
      rw [zmod_pow_zero_eq_zero 3 ((((2 : ZMod (3 ^ 1)) ^ (v_min + 1) * 1 - 1).val / 3 : ℕ) : ZMod (3 ^ 0)),
        hres0]; field_simp [hp_ne, h2p_ne]
    have h2 : hP3 v_min p 1 2 = 3 / (2 - p) := by
      change syrStepLP3 v_min p 0 (fun _ => 1) 2 = _
      unfold syrStepLP3 liftEP3
      have hv2 : (2 : ZMod (3 ^ 1)).val = 2 := rfl
      have hne0 : (2 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
      have heq1 : (2 ^ v_min * (2 : ZMod (3 ^ 1)).val) % 3 = 1 := by
        rw [hv2, Nat.mul_mod, h2v]
      simp only [hne0, heq1, ↓reduceIte]
      rw [zmod_pow_zero_eq_zero 3 ((((2 : ZMod (3 ^ 1)) ^ v_min * 2 - 1).val / 3 : ℕ) : ZMod (3 ^ 0)),
        hres0]; field_simp [hp_ne, h2p_ne]
    exact ⟨h1, h2⟩
  · intro heven
    have h2v : 2 ^ v_min % 3 = 1 := (two_pow_mod3_cases v_min).1 heven
    have h1 : hP3 v_min p 1 1 = 3 / (2 - p) := by
      change syrStepLP3 v_min p 0 (fun _ => 1) 1 = _
      unfold syrStepLP3 liftEP3
      have hv1 : (1 : ZMod (3 ^ 1)).val = 1 := rfl
      have hne0 : (1 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
      have heq1 : (2 ^ v_min * (1 : ZMod (3 ^ 1)).val) % 3 = 1 := by rw [hv1, mul_one, h2v]
      simp only [hne0, heq1, ↓reduceIte]
      rw [zmod_pow_zero_eq_zero 3 ((((2 : ZMod (3 ^ 1)) ^ v_min * 1 - 1).val / 3 : ℕ) : ZMod (3 ^ 0)),
        hres0]; field_simp [hp_ne, h2p_ne]
    have h2 : hP3 v_min p 1 2 = 3 * (1 - p) / (2 - p) := by
      change syrStepLP3 v_min p 0 (fun _ => 1) 2 = _
      unfold syrStepLP3 liftEP3
      have hv2 : (2 : ZMod (3 ^ 1)).val = 2 := rfl
      have hne0 : (2 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
      have hne1 : (2 ^ v_min * (2 : ZMod (3 ^ 1)).val) % 3 ≠ 1 := by
        rw [hv2, Nat.mul_mod, h2v]; decide
      simp only [hne0, hne1, ↓reduceIte]
      rw [zmod_pow_zero_eq_zero 3 ((((2 : ZMod (3 ^ 1)) ^ (v_min + 1) * 2 - 1).val / 3 : ℕ) : ZMod (3 ^ 0)),
        hres0]; field_simp [hp_ne, h2p_ne]
    exact ⟨h1, h2⟩

private lemma avgFiber3_hP3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (N : ℕ) (x : ZMod (3 ^ N)), avgFiber3 N (hP3 v_min p (N + 1)) x = hP3 v_min p N x := by
  intro N
  induction N with
  | zero =>
    intro x
    rw [zmod_pow_zero_eq_zero 3 x]
    unfold avgFiber3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      ZMod.val_zero]
    simp only [zero_add, zero_mul, one_mul, pow_zero, Nat.cast_zero, Nat.cast_one]
    have hl1 := hP3_level_one_vals v_min p hp0 hp1
    have h2p_ne : 2 - p ≠ 0 := by linarith
    change (3 : ℝ)⁻¹ * (hP3 v_min p 1 0 + hP3 v_min p 1 1 + hP3 v_min p 1 2) = 1
    by_cases hodd : v_min % 2 = 1
    · have h := hl1.2.1 hodd
      rw [hl1.1, h.1, h.2]; field_simp [h2p_ne]; ring
    · have h := hl1.2.2 (by omega)
      rw [hl1.1, h.1, h.2]; field_simp [h2p_ne]; ring
  | succ N ih =>
    intro y
    change avgFiber3 (N + 1) (syrStepLP3 v_min p (N + 1) (hP3 v_min p (N + 1))) y =
      syrStepLP3 v_min p N (hP3 v_min p N) y
    unfold syrStepLP3
    rw [avgFiber3_liftEP3 v_min p N _ y]
    congr 1; funext x
    rw [avgFiber3_resolventP3 (1 - p) (by linarith) (by linarith) N _ x]
    congr 1; funext z; exact ih z

private lemma sum_zmod3_fiber (N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), f y =
      ∑ x : ZMod (3 ^ N), ∑ j ∈ Finset.range 3, f (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) := by
  let e : ZMod (3 ^ N) × Fin 3 → ZMod (3 ^ (N + 1)) := fun p =>
    ((p.1.val + p.2.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))
  have he_val : ∀ p : ZMod (3 ^ N) × Fin 3, (e p).val = p.1.val + p.2.val * 3 ^ N := by
    intro p; dsimp only [e]
    have hlt : p.1.val + p.2.val * 3 ^ N < 3 ^ (N + 1) := by
      have h1 := p.1.val_lt; have h2 := p.2.isLt; rw [pow_succ']; nlinarith
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have he_bij : Function.Bijective e := by
    constructor
    · intro p1 p2 h
      have hv := congrArg ZMod.val h
      rw [he_val, he_val] at hv
      have h1lt := p1.1.val_lt; have h2lt := p2.1.val_lt
      have hj : p1.2.val = p2.2.val := by
        have hq1 : (p1.1.val + p1.2.val * 3 ^ N) / 3 ^ N = p1.2.val := by
          rw [Nat.add_mul_div_right _ _ (three_pow_pos N), Nat.div_eq_of_lt h1lt, zero_add]
        have hq2 : (p2.1.val + p2.2.val * 3 ^ N) / 3 ^ N = p2.2.val := by
          rw [Nat.add_mul_div_right _ _ (three_pow_pos N), Nat.div_eq_of_lt h2lt, zero_add]
        rw [← hq1, ← hq2, hv]
      have hx : p1.1.val = p2.1.val := by rw [hj] at hv; omega
      exact Prod.ext (ZMod.val_injective (3 ^ N) hx) (Fin.ext hj)
    · intro y
      have hq : y.val / 3 ^ N < 3 := by
        have hlt := y.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
        exact Nat.div_lt_of_lt_mul (by linarith)
      refine ⟨(((y.val % 3 ^ N : ℕ) : ZMod (3 ^ N)), ⟨y.val / 3 ^ N, hq⟩), ?_⟩
      apply ZMod.val_injective (3 ^ (N + 1))
      rw [he_val, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (three_pow_pos N))]
      have hdm := Nat.div_add_mod y.val (3 ^ N); dsimp only; linarith
  rw [← Fintype.sum_bijective e he_bij _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Fin.sum_univ_three, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]; rfl

private lemma projMod3_fiber_lift (N : ℕ) (x : ZMod (3 ^ N)) (j : ℕ) :
    projMod3 N (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := by
  unfold projMod3
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
    ZMod.natCast_zmod_val]

private lemma hP3_zero_on_mul3 (v_min : ℕ) (p : ℝ) (N : ℕ) (hN : 1 ≤ N) (y : ZMod (3 ^ N))
    (hy : y.val % 3 = 0) : hP3 v_min p N y = 0 := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  change syrStepLP3 v_min p M (hP3 v_min p M) y = 0
  unfold syrStepLP3 liftEP3; simp only [hy, ↓reduceIte]

private lemma hP3_half_eq_syrDensR3 (v_min : ℕ) :
    ∀ (N : ℕ) (x : ZMod (3 ^ N)), hP3 v_min (1 / 2 : ℝ) N x = syrDensR3 v_min N x := by
  intro N; induction N with
  | zero => intro x; rfl
  | succ N ih =>
    intro x
    change liftEP3 v_min (1 / 2 : ℝ) N (resolventP3 (1 - (1 / 2 : ℝ)) N (hP3 v_min (1 / 2 : ℝ) N)) x =
      liftEP3 v_min (1 / 2 : ℝ) N (resolventP3 (1 / 2 : ℝ) N (syrDensR3 v_min N)) x
    have hfun : hP3 v_min (1 / 2 : ℝ) N = syrDensR3 v_min N := funext ih
    rw [hfun, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num]

/-- **Theorem 2.1 (`[MA1]`): Exact `p`-Deformed `3`-Adic Martingale Tower, Pythagorean ANOVA,
All-`γ` Perron Eigenvalue Equation, & Zero-Error `z_L(1) = (2/3) h_L` Reconciliation**:
1. **Exact `2`-Term Equation (`∀ v_min, p ∈ (0, 1), N, f, y`)**:
   `syrStepLP3 v_min p N f y - (1 - p) * syrStepLP3 v_min p N f (2 * y) = syrSourceQ 3 v_min p N f y`;
2. **Exact `3`-Adic Martingale Tower, Unit Mean, & Pythagorean `L^2` ANOVA (`∀ v_min, p ∈ (0, 1), N`)**:
   - `∀ x, avgFiber3 N (hP3 v_min p (N + 1)) x = hP3 v_min p N x`;
   - `(3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), hP3 v_min p N x = 1`;
   - `(3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), hP3 v_min p N x ^ 2 = 1 + ∑ k ∈ Finset.range N, shellL2P3 v_min p k`;
3. **Exact `[MA1]` Level-`1` Perron Fixed-Point Formula (`∀ p ∈ (0, 1)`)**:
   - `perronZP3 p 1 1 = 2 * (1 - p) / (2 - p)` and `perronZP3 p 1 2 = 2 / (2 - p)`,
   - with exact `γ = 1` (`p = 1/2`) values `perronZP3 (1/2) 1 1 = 2/3` and `perronZP3 (1/2) 1 2 = 4/3`;
   - Exact unit mean on `U_3(L)` for ALL `L ≥ 1`: `((2 * 3 ^ (L - 1) : ℕ) : ℝ)⁻¹ * ∑ u ∈ activeUnitSet3 L, perronZP3 p L u = 1`;
4. **Exact All-`γ` Perron Eigenvalue Equation on `U_3(L)` (`∀ γ : ℝ, ∀ L ≥ 2, ∀ u ∈ activeUnitSet3 L`)**:
   `hValQ 3 γ * perronZP3 (pWeightQ 3 γ) L u = (2 : ℝ) ^ (-γ) * perronZP3 (pWeightQ 3 γ) L (2 * u) + (if u.val % 9 = 2 ∨ u.val % 9 = 8 then ((3 : ℝ) / 2) ^ γ * avgFiber3 (L - 1) (perronZP3 (pWeightQ 3 γ) L) ((((2 : ZMod (3 ^ L)) * u - 1).val / 3 : ℕ) : ZMod (3 ^ (L - 1))) else 0)`;
5. **Exact `[MA1]` `γ = 1` Reconciliation (`∀ v_min, N`, `∀ L ≥ 1`, `∀ k ≥ 1`)**:
   - `hP3 v_min (1/2) N = syrDensR3 v_min N`;
   - `perronZP3 (1/2) L u = (2/3) * syrDensR3 1 L u`;
   - `(3/2) * unitShellL2P3 (1/2) k = shellL2P3 1 (1/2) k`! -/
theorem exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))),
      syrStepLP3 v_min p N f y - (1 - p) * syrStepLP3 v_min p N f (2 * y) =
        syrSourceQ 3 v_min p N f y) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ),
      (∀ x : ZMod (3 ^ N), avgFiber3 N (hP3 v_min p (N + 1)) x = hP3 v_min p N x) ∧
      (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), hP3 v_min p N x = 1 ∧
      (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), hP3 v_min p N x ^ 2 =
        1 + ∑ k ∈ Finset.range N, shellL2P3 v_min p k) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      perronZP3 p 1 1 = 2 * (1 - p) / (2 - p) ∧
      perronZP3 p 1 2 = 2 / (2 - p) ∧
      (∀ (L : ℕ), 1 ≤ L →
        ((2 * 3 ^ (L - 1) : ℕ) : ℝ)⁻¹ * ∑ u ∈ activeUnitSet3 L, perronZP3 p L u = 1)) ∧
    (perronZP3 (1 / 2) 1 1 = 2 / 3 ∧ perronZP3 (1 / 2) 1 2 = 4 / 3) ∧
    (∀ (γ : ℝ) (M : ℕ), ∀ u ∈ activeUnitSet3 (M + 2),
      hValQ 3 γ * perronZP3 (pWeightQ 3 γ) (M + 2) u =
        (2 : ℝ) ^ (-γ) * perronZP3 (pWeightQ 3 γ) (M + 2) (2 * u) +
        (if u.val % 9 = 2 ∨ u.val % 9 = 8 then
          ((3 : ℝ) / 2) ^ γ *
            avgFiber3 (M + 1) (perronZP3 (pWeightQ 3 γ) (M + 2))
              ((((2 : ZMod (3 ^ (M + 2))) * u - 1).val / 3 : ℕ) : ZMod (3 ^ (M + 1)))
         else 0)) ∧
    ((∀ v_min N x, hP3 v_min (1 / 2) N x = syrDensR3 v_min N x) ∧
     (∀ L u, perronZP3 (1 / 2) L u = (2 / 3 : ℝ) * syrDensR3 1 L u) ∧
     (∀ k : ℕ, 1 ≤ k → (3 / 2 : ℝ) * unitShellL2P3 (1 / 2) k = shellL2P3 1 (1 / 2) k)) := by
  have hmean : ∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ N : ℕ,
      (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), hP3 v_min p N x = 1 := by
    intro v_min p hp0 hp1 N
    induction N with
    | zero =>
      have hu : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by decide
      rw [hu, Finset.sum_singleton]; change (3 ^ 0 : ℝ)⁻¹ * 1 = 1; norm_num
    | succ N ih =>
      rw [sum_zmod3_fiber N (hP3 v_min p (N + 1))]
      have hfib : ∀ x : ZMod (3 ^ N),
          ∑ j ∈ Finset.range 3, hP3 v_min p (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
            3 * hP3 v_min p N x := by
        intro x
        have h := avgFiber3_hP3 v_min p hp0 hp1 N x
        unfold avgFiber3 at h; linarith
      rw [Finset.sum_congr rfl (fun x _ => hfib x), ← Finset.mul_sum, pow_succ' (3 : ℝ) N]
      have h3ne : (3 ^ N : ℝ) ≠ 0 := by positivity
      calc (3 * 3 ^ N : ℝ)⁻¹ * (3 * ∑ x : ZMod (3 ^ N), hP3 v_min p N x)
          = (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), hP3 v_min p N x := by field_simp [h3ne]
        _ = 1 := ih
  have hanova : ∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ N : ℕ,
      (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), hP3 v_min p N x ^ 2 =
        1 + ∑ k ∈ Finset.range N, shellL2P3 v_min p k := by
    intro v_min p hp0 hp1 N
    induction N with
    | zero =>
      have hu : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by decide
      rw [hu, Finset.sum_singleton, Finset.sum_range_zero, add_zero]
      change (3 ^ 0 : ℝ)⁻¹ * 1 ^ 2 = 1; norm_num
    | succ N ih =>
      have horth : ∑ y : ZMod (3 ^ (N + 1)), hP3 v_min p (N + 1) y ^ 2 =
          3 * ∑ x : ZMod (3 ^ N), hP3 v_min p N x ^ 2 +
          ∑ y : ZMod (3 ^ (N + 1)), deltaYP3 v_min p N y ^ 2 := by
        have hcross : ∑ y : ZMod (3 ^ (N + 1)),
            deltaYP3 v_min p N y * hP3 v_min p N (projMod3 N y) = 0 := by
          rw [sum_zmod3_fiber N]
          apply Finset.sum_eq_zero; intro x _
          have hterm : ∀ j ∈ Finset.range 3,
              deltaYP3 v_min p N (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) *
                hP3 v_min p N (projMod3 N (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) =
              (hP3 v_min p (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) - hP3 v_min p N x) *
                hP3 v_min p N x := by
            intro j _; unfold deltaYP3; rw [projMod3_fiber_lift]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_range]
          have hfib := avgFiber3_hP3 v_min p hp0 hp1 N x
          unfold avgFiber3 at hfib
          have h3 : ∑ j ∈ Finset.range 3,
              hP3 v_min p (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
              3 * hP3 v_min p N x := by linarith
          rw [h3]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
        have hproj : ∑ y : ZMod (3 ^ (N + 1)), hP3 v_min p N (projMod3 N y) ^ 2 =
            3 * ∑ x : ZMod (3 ^ N), hP3 v_min p N x ^ 2 := by
          rw [sum_zmod3_fiber N, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_congr rfl (fun j _ => by rw [projMod3_fiber_lift]),
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
        have hexp : ∀ y : ZMod (3 ^ (N + 1)),
            hP3 v_min p (N + 1) y ^ 2 =
              hP3 v_min p N (projMod3 N y) ^ 2 +
              2 * (deltaYP3 v_min p N y * hP3 v_min p N (projMod3 N y)) +
              deltaYP3 v_min p N y ^ 2 := by
          intro y; unfold deltaYP3; ring
        rw [Finset.sum_congr rfl (fun y _ => hexp y), Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, hcross, mul_zero, add_zero, hproj]
      rw [horth, mul_add, Finset.sum_range_succ, ← add_assoc, ← ih]
      unfold shellL2P3
      have h3ne : (3 ^ N : ℝ) ≠ 0 := by positivity
      rw [pow_succ' (3 : ℝ) N]
      congr 1; field_simp [h3ne]
  refine ⟨syrStepLP3_two_term_eq, fun v_min p hp0 hp1 N => ⟨avgFiber3_hP3 v_min p hp0 hp1 N,
    hmean v_min p hp0 hp1 N, hanova v_min p hp0 hp1 N⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1
    have hl1 := (hP3_level_one_vals 1 p hp0 hp1).2.1 (by decide)
    refine ⟨by unfold perronZP3; rw [hl1.1]; ring, by unfold perronZP3; rw [hl1.2]; ring, ?_⟩
    intro L hL
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, L = M + 1 := ⟨L - 1, by omega⟩
    rw [show M + 1 - 1 = M by omega]
    have hsumU : ∑ u ∈ activeUnitSet3 (M + 1), perronZP3 p (M + 1) u =
        (2 / 3 : ℝ) * ∑ u : ZMod (3 ^ (M + 1)), hP3 1 p (M + 1) u := by
      unfold perronZP3; rw [← Finset.mul_sum]; congr 1
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      have hu0 : u.val % 3 = 0 := by
        by_contra hne; exact hu ((mem_activeUnitSet3_iff (M + 1) u).mpr hne)
      exact hP3_zero_on_mul3 1 p (M + 1) (by omega) u hu0
    rw [hsumU]
    have hm := hmean 1 p hp0 hp1 (M + 1)
    have h3ne : (3 ^ M : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    rw [pow_succ' (3 : ℝ) M] at hm
    calc (2 * 3 ^ M : ℝ)⁻¹ * ((2 / 3 : ℝ) * ∑ u : ZMod (3 ^ (M + 1)), hP3 1 p (M + 1) u)
        = (3 * 3 ^ M : ℝ)⁻¹ * ∑ u : ZMod (3 ^ (M + 1)), hP3 1 p (M + 1) u := by field_simp [h3ne]
      _ = 1 := hm
  · have hl1 := (hP3_level_one_vals 1 (1 / 2) (by norm_num) (by norm_num)).2.1 (by decide)
    unfold perronZP3; rw [hl1.1, hl1.2]; norm_num
  · intro γ M u hu
    have hph := universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 3 (by decide) γ
    set p := pWeightQ 3 γ
    have hp0 : 0 < p := hph.1
    have hp1 : p < 1 := hph.2.1
    have h2term := syrStepLP3_two_term_eq 1 p hp0 hp1 (M + 1) (hP3 1 p (M + 1)) u
    change hP3 1 p (M + 2) u - (1 - p) * hP3 1 p (M + 2) (2 * u) =
      syrSourceQ 3 1 p (M + 1) (hP3 1 p (M + 1)) u at h2term
    have havg : ∀ x : ZMod (3 ^ (M + 1)),
        avgFiber3 (M + 1) (perronZP3 p (M + 2)) x = perronZP3 p (M + 1) x := by
      intro x; unfold perronZP3 avgFiber3
      rw [← Finset.mul_sum]
      have hm := avgFiber3_hP3 1 p hp0 hp1 (M + 1) x
      unfold avgFiber3 at hm; linarith
    have hh_pos : 0 < hValQ 3 γ := by
      unfold hValQ
      exact add_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num))
    have hh_ne : hValQ 3 γ ≠ 0 := ne_of_gt hh_pos
    have h1mp : hValQ 3 γ * (1 - p) = (2 : ℝ) ^ (-γ) := by
      dsimp only [p]; unfold pWeightQ hValQ
      field_simp [hh_ne]; ring
    have h3p : hValQ 3 γ * (3 * p) = ((3 : ℝ) / 2) ^ γ := by
      dsimp only [p]; unfold pWeightQ
      rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]
      field_simp [hh_ne]
    have hz_eq : hValQ 3 γ * perronZP3 p (M + 2) u =
        (2 : ℝ) ^ (-γ) * perronZP3 p (M + 2) (2 * u) +
        hValQ 3 γ * ((2 / 3 : ℝ) * syrSourceQ 3 1 p (M + 1) (hP3 1 p (M + 1)) u) := by
      unfold perronZP3
      have hmul := congrArg (fun t => hValQ 3 γ * ((2 / 3 : ℝ) * t)) h2term
      linear_combination hmul + (2 / 3 : ℝ) * hP3 1 p (M + 2) (2 * u) * h1mp
    rw [hz_eq]; congr 1
    have hu_ne0 : u.val % 3 ≠ 0 := (mem_activeUnitSet3_iff (M + 2) u).mp hu
    have hpow1 : (2 : ZMod (3 ^ (M + 2))) ^ 1 = 2 := pow_one _
    unfold syrSourceQ; simp only [pow_one, Nat.cast_ofNat, hpow1]
    by_cases hmod9 : u.val % 9 = 2 ∨ u.val % 9 = 8
    · have hact : (2 * u.val) % 3 = 1 := by rcases hmod9 with h | h <;> omega
      simp only [hmod9, hact, ↓reduceIte]
      rw [havg]; unfold perronZP3
      linear_combination (2 / 3 : ℝ) * hP3 1 p (M + 1) ((((2 * u - 1).val / 3 : ℕ) : ZMod (3 ^ (M + 1)))) * h3p
    · simp only [hmod9, ↓reduceIte]
      by_cases hact : (2 * u.val) % 3 = 1
      · simp only [hact, ↓reduceIte]
        have hu5 : u.val % 9 = 5 := by omega
        have hd9 : 9 ∣ 3 ^ (M + 2) := by
          rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
        have h2u1_mod9 : (2 * u - 1).val % 9 = 0 := by
          have h2u_mod : (2 * u).val % 9 = (2 * u.val) % 9 := by
            have heq : (2 : ZMod (3 ^ (M + 2))) * u = ((2 * u.val : ℕ) : ZMod (3 ^ (M + 2))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val u]
              push_cast; rfl
            rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd9]
          have hpos : 1 ≤ (2 * u).val := by omega
          have hsub : (2 * u - 1).val = (2 * u).val - 1 := by
            have hlt : (2 * u).val - 1 < 3 ^ (M + 2) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (2 * u).val_lt
            have heq : (2 : ZMod (3 ^ (M + 2))) * u - 1 = (((2 * u).val - 1 : ℕ) : ZMod (3 ^ (M + 2))) := by
              rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
            rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [hsub]; omega
        have hpre0 : ((((2 * u - 1).val / 3 : ℕ) : ZMod (3 ^ (M + 1))).val) % 3 = 0 := by
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero M))]; omega
        rw [hP3_zero_on_mul3 1 p (M + 1) (by omega) _ hpre0]; ring
      · simp only [hact, ↓reduceIte]; ring
  · refine ⟨hP3_half_eq_syrDensR3, fun L u => by unfold perronZP3; rw [hP3_half_eq_syrDensR3], ?_⟩
    intro k hk
    unfold unitShellL2P3 shellL2P3 perronZP3 deltaYP3
    have hsumU : ∑ x ∈ activeUnitSet3 (k + 1),
        ((2 / 3 : ℝ) * hP3 1 (1 / 2) (k + 1) x - (2 / 3 : ℝ) * hP3 1 (1 / 2) k (projMod3 k x)) ^ 2 =
        (4 / 9 : ℝ) * ∑ x : ZMod (3 ^ (k + 1)),
          (hP3 1 (1 / 2) (k + 1) x - hP3 1 (1 / 2) k (projMod3 k x)) ^ 2 := by
      have hterm : ∀ x ∈ activeUnitSet3 (k + 1),
          ((2 / 3 : ℝ) * hP3 1 (1 / 2) (k + 1) x - (2 / 3 : ℝ) * hP3 1 (1 / 2) k (projMod3 k x)) ^ 2 =
          (4 / 9 : ℝ) * (hP3 1 (1 / 2) (k + 1) x - hP3 1 (1 / 2) k (projMod3 k x)) ^ 2 := by
        intro x _; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hx0 : x.val % 3 = 0 := by
        by_contra hne; exact hx ((mem_activeUnitSet3_iff (k + 1) x).mpr hne)
      have hpx0 : (projMod3 k x).val % 3 = 0 := by rw [projMod3_mod3_eq k hk x, hx0]
      rw [hP3_zero_on_mul3 1 (1 / 2) (k + 1) (by omega) x hx0,
        hP3_zero_on_mul3 1 (1 / 2) k hk _ hpx0]; ring
    rw [hsumU, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, pow_succ' (3 : ℝ) k]
    have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
    field_simp [h3ne]; ring

/-!
## Section 3: Exact `p`-Deformed `T_4`-Resolvent `L^2` Energy Law &
## Universal All-`v_min`, All-`p` Sharp Two-Sided `shellL2P3` Sandwich & Rayleigh Envelope
-/

private lemma deltaYP3_zero_on_mul3 (v_min : ℕ) (p : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (y : ZMod (3 ^ (k + 1))) (hy : y.val % 3 = 0) : deltaYP3 v_min p k y = 0 := by
  unfold deltaYP3
  have hpy : (projMod3 k y).val % 3 = 0 := by rw [projMod3_mod3_eq k hk y, hy]
  rw [hP3_zero_on_mul3 v_min p (k + 1) (by omega) y hy,
    hP3_zero_on_mul3 v_min p k hk (projMod3 k y) hpy, sub_self]

private lemma projMod3_t4Map3 (N : ℕ) (x : ZMod (3 ^ (N + 1))) :
    projMod3 N (t4Map3 (N + 1) x) = t4Map3 N (projMod3 N x) := by
  unfold projMod3 t4Map3; rw [map_add, map_mul, map_ofNat, map_one]

private lemma projMod3_resolventP3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) :
    resolventP3 q (N + 1) (fun z => f (projMod3 N z)) y = resolventP3 q N f (projMod3 N y) := by
  symm
  apply resolventP3_unique q hq0 hq1 (N + 1) (fun z => f (projMod3 N z))
    (fun z => resolventP3 q N f (projMod3 N z))
  intro z
  rw [projMod3_t4Map3 N z]
  exact resolventP3_eq q hq0 hq1 N f (projMod3 N z)

private lemma projMod3_liftEP3 (v_min : ℕ) (p : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 2))) :
    liftEP3 v_min p (N + 1) (fun z => f (projMod3 N z)) y = liftEP3 v_min p N f (projMod3 (N + 1) y) := by
  have hpy_mod : (projMod3 (N + 1) y).val % 3 = y.val % 3 := projMod3_mod3_eq (N + 1) (by omega) y
  have hpre : ∀ e : ℕ, (2 ^ e * y.val) % 3 = 1 →
      projMod3 N ((((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
        ((((2 : ZMod (3 ^ (N + 1))) ^ e * projMod3 (N + 1) y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
    intro e he
    have hp_cast : projMod3 N ((((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ (N + 1))) =
        ((((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
      unfold projMod3; rw [map_natCast]
    rw [hp_cast]
    have hmul : projMod3 (N + 1) ((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1) =
        (2 : ZMod (3 ^ (N + 1))) ^ e * projMod3 (N + 1) y - 1 := by
      rw [map_sub, map_mul, map_pow, map_ofNat, map_one]
    have hv_eq : ((2 : ZMod (3 ^ (N + 1))) ^ e * projMod3 (N + 1) y - 1).val =
        ((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val % 3 ^ (N + 1) := by
      rw [← hmul]
      have hp : projMod3 (N + 1) ((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1) =
          ((((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val : ℕ) : ZMod (3 ^ (N + 1))) := by
        unfold projMod3
        conv_lhs => rw [← ZMod.natCast_zmod_val ((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1)]
        rw [map_natCast]
      rw [hp, ZMod.val_natCast]
    rw [hv_eq]
    apply ZMod.val_injective (3 ^ N)
    rw [ZMod.val_natCast, ZMod.val_natCast]
    set v := ((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val
    have hv3 : v % 3 = 0 := by
      dsimp only [v]
      have h1 : ((2 : ZMod (3 ^ (N + 2))) ^ e * y).val % 3 = 1 := by rw [val_mod3_two_pow_mul, he]
      have hpos : 1 ≤ ((2 : ZMod (3 ^ (N + 2))) ^ e * y).val := by omega
      have hsub : ((2 : ZMod (3 ^ (N + 2))) ^ e * y - 1).val =
          ((2 : ZMod (3 ^ (N + 2))) ^ e * y).val - 1 := by
        have hlt : ((2 : ZMod (3 ^ (N + 2))) ^ e * y).val - 1 < 3 ^ (N + 2) :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) ((2 : ZMod (3 ^ (N + 2))) ^ e * y).val_lt
        have heq : (2 : ZMod (3 ^ (N + 2))) ^ e * y - 1 =
            ((((2 : ZMod (3 ^ (N + 2))) ^ e * y).val - 1 : ℕ) : ZMod (3 ^ (N + 2))) := by
          rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hsub]; omega
    have hdm := Nat.div_add_mod v (3 ^ (N + 1))
    have hdiv_eq : v / 3 = (v % 3 ^ (N + 1)) / 3 + (v / 3 ^ (N + 1)) * 3 ^ N := by
      have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
      have h1 : v = (v % 3 ^ (N + 1)) + ((v / 3 ^ (N + 1)) * 3 ^ N) * 3 := by
        calc v = 3 ^ (N + 1) * (v / 3 ^ (N + 1)) + v % 3 ^ (N + 1) := hdm.symm
          _ = (3 * 3 ^ N) * (v / 3 ^ (N + 1)) + v % 3 ^ (N + 1) := by rw [hp]
          _ = v % 3 ^ (N + 1) + (v / 3 ^ (N + 1)) * 3 ^ N * 3 := by ring
      conv_lhs => rw [h1]
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
    rw [hdiv_eq, Nat.add_mul_mod_self_right]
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

private lemma deltaYP3_two_term_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ (k + 2))) :
    deltaYP3 v_min p (k + 1) y - (1 - p) * deltaYP3 v_min p (k + 1) (2 * y) =
      syrSourceQ 3 v_min p (k + 1) (deltaYP3 v_min p k) y := by
  have h1 := deltaYP3_eq_liftEP3_deltaUP3 v_min p hp0 hp1 k hk y
  have h2 := deltaYP3_eq_liftEP3_deltaUP3 v_min p hp0 hp1 k hk (2 * y)
  rw [h1, h2]
  exact syrStepLP3_two_term_eq v_min p hp0 hp1 (k + 1) (deltaYP3 v_min p k) y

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
    rw [← branchEmbQ_image_eq_act 3 v_min N (by decide) (by decide),
      Finset.sum_image (fun a _ b _ h => branchEmbQ_inj 3 v_min N (by decide) (by decide) h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    set y := branchEmbQ 3 v_min N (by decide) x
    have hpow : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
      dsimp only [y]; unfold branchEmbQ; rw [← mul_assoc, ← mul_pow, two_mul_inv2OddPow, one_pow, one_mul]
    have hlt : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
    have hact : (2 ^ v_min * y.val) % 3 = 1 := by
      rw [← val_mod3_two_pow_mul N v_min y, hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    have hyne0 : y.val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0] at hact; omega
    have hpre : ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) = x := by
      have heq : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
        rw [hpow, Nat.cast_add, Nat.cast_one]; ring
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide),
        ZMod.natCast_zmod_val]
    unfold liftEP3; simp only [hyne0, hact, ↓reduceIte, hpre]; ring
  have hA1 : ∑ y ∈ A1, liftEP3 v_min p N U y ^ 2 =
      (3 * p * (1 - p)) ^ 2 * ∑ x : ZMod (3 ^ N), U x ^ 2 := by
    dsimp only [A1]
    rw [← branchEmbQ_image_eq_act 3 (v_min + 1) N (by decide) (by decide),
      Finset.sum_image (fun a _ b _ h => branchEmbQ_inj 3 (v_min + 1) N (by decide) (by decide) h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    set y := branchEmbQ 3 (v_min + 1) N (by decide) x
    have hpow : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
      dsimp only [y]; unfold branchEmbQ; rw [← mul_assoc, ← mul_pow, two_mul_inv2OddPow, one_pow, one_mul]
    have hlt : 3 * x.val + 1 < 3 ^ (N + 1) := by have := x.val_lt; rw [pow_succ']; omega
    have hact1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
      rw [← val_mod3_two_pow_mul N (v_min + 1) y, hpow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    have hyne0 : y.val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0] at hact1; omega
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
    unfold liftEP3; simp only [hyne0, hnot0, ↓reduceIte, hpre]; ring
  rw [hA0, hA1]; ring

private lemma deltaYP3_inactive_eq_q_mul (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ (k + 1))) (hy : (2 ^ v_min * y.val) % 3 ≠ 1) :
    deltaYP3 v_min p k y = (1 - p) * deltaYP3 v_min p k (2 * y) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hhi := syrStepLP3_two_term_eq v_min p hp0 hp1 (m + 1) (hP3 v_min p (m + 1)) y
  have hpy : (projMod3 (m + 1) y).val % 3 = y.val % 3 := projMod3_mod3_eq (m + 1) (by omega) y
  have hin_lo : (2 ^ v_min * (projMod3 (m + 1) y).val) % 3 ≠ 1 := by
    rw [Nat.mul_mod, hpy, ← Nat.mul_mod]; exact hy
  have hlo := syrStepLP3_two_term_eq v_min p hp0 hp1 m (hP3 v_min p m) (projMod3 (m + 1) y)
  unfold syrSourceQ at hhi hlo
  simp only [hy, hin_lo, ↓reduceIte] at hhi hlo
  have hp2 : projMod3 (m + 1) (2 * y) = 2 * projMod3 (m + 1) y := by rw [map_mul, map_ofNat]
  unfold deltaYP3; rw [hp2]
  change hP3 v_min p (m + 2) y - (1 - p) * hP3 v_min p (m + 2) (2 * y) = 0 at hhi
  change hP3 v_min p (m + 1) (projMod3 (m + 1) y) -
    (1 - p) * hP3 v_min p (m + 1) (2 * projMod3 (m + 1) y) = 0 at hlo
  linarith

/-- **Theorem 3.1 (Exact `p`-Deformed `T_4`-Resolvent `L^2` Energy Law, `q^2/(1 + q^2)` Stratum Law,
Exact `ρ_2(p) = 3 p / (2 - p)` Wavelet-`L^2` Recurrence, & Geometric `L^2` Finiteness)**:
1. **Pure-`ℝ` `q`-Deformed `T_4`-Resolvent Quadratic Identity (`∀ q ∈ (0, 1), N, f`)**:
   `∑ x, resolventP3 q N f (t4Map3 N x) * f x = ((1 - q^4) / (2 * q^2)) * ∑ x, resolventP3 q N f x ^ 2 - (1 / (2 * q^2)) * ∑ x, f x ^ 2`;
2. **Exact `q^2 / (1 + q^2)` Stratum Law & `S_0` `q^4` Dead-Zone Resolvent Law (`∀ v_min, p ∈ (0, 1), k ≥ 1`, `q = 1 - p`)**:
   - `∑_{S_inact} (Δ_k h_p)^2 = q^2 * ∑_{S_act} (Δ_k h_p)^2`, where `(S_inact, S_act)` is `(S_1, S_2)` for odd `v_min`
     and `(S_2, S_1)` for even `v_min`;
   - `∑_{S_0} (deltaUP3)^2 = q^4 * ∑_{S_1} (deltaUP3)^2`;
3. **Exact `shellL2P3` Energy Law & `ρ_2(p) = 3 p / (2 - p)` Recurrence (`∀ v_min, p ∈ (0, 1), k ≥ 1`)**:
   - `shellL2P3 v_min p (k + 1) = 3 * p ^ 2 * (1 + (1 - p) ^ 2) * resolventEnergyP3 v_min p k`;
   - `shellL2P3 v_min p (k + 1) = (3 * p / (2 - p)) * shellL2P3 v_min p k + (4 * (1 - p) / (3 * (2 - p))) * waveletCrossCovP3 v_min p k`;
   - Exact Pillar-3 `U_3(L)` form:
     `unitShellL2P3 p (k + 1) = (3 * p / (2 - p)) * unitShellL2P3 p k + (2 * (1 - p) / (2 - p)) * unitActCrossCovP3 p k`;
4. **Geometric `L^2` Finiteness Theorem (`∀ v_min, p ∈ (0, 1), C ≥ 0, r ∈ [0, 1)`)**:
   If `∀ k, shellL2P3 v_min p k ≤ C * r ^ k`, then `∀ N, (3 ^ N : ℝ)⁻¹ * ∑ x, hP3 v_min p N x ^ 2 ≤ 1 + C / (1 - r)`! -/
theorem exact_p_deformed_t4_resolvent_l2_energy_and_stratum_law :
    (∀ (q : ℝ), 0 < q → q < 1 → ∀ (N : ℕ) (f : ZMod (3 ^ N) → ℝ),
      ∑ x : ZMod (3 ^ N), resolventP3 q N f (t4Map3 N x) * f x =
        ((1 - q ^ 4) / (2 * q ^ 2)) * ∑ x : ZMod (3 ^ N), resolventP3 q N f x ^ 2 -
        (1 / (2 * q ^ 2)) * ∑ x : ZMod (3 ^ N), f x ^ 2) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      (v_min % 2 = 1 →
        ∑ x ∈ stratumSet3 (k + 1) 1, deltaYP3 v_min p k x ^ 2 =
          (1 - p) ^ 2 * ∑ x ∈ stratumSet3 (k + 1) 2, deltaYP3 v_min p k x ^ 2) ∧
      (v_min % 2 = 0 →
        ∑ x ∈ stratumSet3 (k + 1) 2, deltaYP3 v_min p k x ^ 2 =
          (1 - p) ^ 2 * ∑ x ∈ stratumSet3 (k + 1) 1, deltaYP3 v_min p k x ^ 2) ∧
      ∑ x ∈ stratumSet3 (k + 1) 0, deltaUP3 v_min p k x ^ 2 =
        (1 - p) ^ 4 * ∑ x ∈ stratumSet3 (k + 1) 1, deltaUP3 v_min p k x ^ 2) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      shellL2P3 v_min p (k + 1) =
        3 * p ^ 2 * (1 + (1 - p) ^ 2) * resolventEnergyP3 v_min p k ∧
      shellL2P3 v_min p (k + 1) =
        (3 * p / (2 - p)) * shellL2P3 v_min p k +
        (4 * (1 - p) / (3 * (2 - p))) * waveletCrossCovP3 v_min p k) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      unitShellL2P3 p (k + 1) =
        (3 * p / (2 - p)) * unitShellL2P3 p k +
        (2 * (1 - p) / (2 - p)) * unitActCrossCovP3 p k) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (C r : ℝ), 0 ≤ C → 0 ≤ r → r < 1 →
      (∀ k : ℕ, shellL2P3 v_min p k ≤ C * r ^ k) →
      ∀ N : ℕ, (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), hP3 v_min p N x ^ 2 ≤ 1 + C / (1 - r)) := by
  have hquad : ∀ (q : ℝ), 0 < q → q < 1 → ∀ (N : ℕ) (f : ZMod (3 ^ N) → ℝ),
      ∑ x : ZMod (3 ^ N), resolventP3 q N f (t4Map3 N x) * f x =
        ((1 - q ^ 4) / (2 * q ^ 2)) * ∑ x : ZMod (3 ^ N), resolventP3 q N f x ^ 2 -
        (1 / (2 * q ^ 2)) * ∑ x : ZMod (3 ^ N), f x ^ 2 := by
    intro q hq0 hq1 N f
    set U := resolventP3 q N f
    have hU_t4 : ∑ x : ZMod (3 ^ N), U (t4Map3 N x) ^ 2 = ∑ x : ZMod (3 ^ N), U x ^ 2 :=
      Fintype.sum_bijective (t4Map3 N) (t4Map3_bijective N) _ _ (fun _ => rfl)
    have hpt : ∀ x : ZMod (3 ^ N),
        2 * q ^ 2 * (U (t4Map3 N x) * f x) =
          U x ^ 2 - q ^ 4 * U (t4Map3 N x) ^ 2 - f x ^ 2 := by
      intro x
      have hr := resolventP3_eq q hq0 hq1 N f x
      change U x - q ^ 2 * U (t4Map3 N x) = f x at hr
      rw [← hr]; ring
    have hsum := Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) => hpt x)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hU_t4] at hsum
    have hq2ne : 2 * q ^ 2 ≠ 0 := by positivity
    field_simp [hq2ne]; linarith only [hsum]
  have hstr : ∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      (v_min % 2 = 1 →
        ∑ x ∈ stratumSet3 (k + 1) 1, deltaYP3 v_min p k x ^ 2 =
          (1 - p) ^ 2 * ∑ x ∈ stratumSet3 (k + 1) 2, deltaYP3 v_min p k x ^ 2) ∧
      (v_min % 2 = 0 →
        ∑ x ∈ stratumSet3 (k + 1) 2, deltaYP3 v_min p k x ^ 2 =
          (1 - p) ^ 2 * ∑ x ∈ stratumSet3 (k + 1) 1, deltaYP3 v_min p k x ^ 2) ∧
      ∑ x ∈ stratumSet3 (k + 1) 0, deltaUP3 v_min p k x ^ 2 =
        (1 - p) ^ 4 * ∑ x ∈ stratumSet3 (k + 1) 1, deltaUP3 v_min p k x ^ 2 := by
    intro v_min p hp0 hp1 k hk
    have h2_inj : Function.Injective (fun x : ZMod (3 ^ (k + 1)) => (2 : ZMod (3 ^ (k + 1))) * x) :=
      fun a b h => (isUnit_two_zmod3 (k + 1)).mul_left_cancel h
    have him12 : (stratumSet3 (k + 1) 1).image (fun x => (2 : ZMod (3 ^ (k + 1))) * x) =
        stratumSet3 (k + 1) 2 := by
      ext y; simp only [Finset.mem_image, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx1, rfl⟩
        have hv := val_mod3_two_pow_mul k 1 x; simp only [pow_one] at hv; rw [hv, Nat.mul_mod, hx1]
      · intro hy2
        refine ⟨inv2Three (k + 1) * y, ?_, by rw [← mul_assoc, two_mul_inv2Three, one_mul]⟩
        have hv := val_mod3_two_pow_mul k 1 (inv2Three (k + 1) * y)
        simp only [pow_one] at hv
        rw [← mul_assoc, two_mul_inv2Three, one_mul, hy2] at hv; omega
    have him21 : (stratumSet3 (k + 1) 2).image (fun x => (2 : ZMod (3 ^ (k + 1))) * x) =
        stratumSet3 (k + 1) 1 := by
      ext y; simp only [Finset.mem_image, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx2, rfl⟩
        have hv := val_mod3_two_pow_mul k 1 x; simp only [pow_one] at hv; rw [hv, Nat.mul_mod, hx2]
      · intro hy1
        refine ⟨inv2Three (k + 1) * y, ?_, by rw [← mul_assoc, two_mul_inv2Three, one_mul]⟩
        have hv := val_mod3_two_pow_mul k 1 (inv2Three (k + 1) * y)
        simp only [pow_one] at hv
        rw [← mul_assoc, two_mul_inv2Three, one_mul, hy1] at hv; omega
    have ht4_im01 : (stratumSet3 (k + 1) 0).image (t4Map3 (k + 1)) = stratumSet3 (k + 1) 1 := by
      ext y; simp only [Finset.mem_image, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx0, rfl⟩; rw [t4Map3_mod3 (k + 1) (by omega) x, Nat.add_mod, hx0]
      · intro hy1
        rcases (t4Map3_bijective (k + 1)).2 y with ⟨x, hx⟩
        refine ⟨x, ?_, hx⟩
        have hm := t4Map3_mod3 (k + 1) (by omega) x; rw [hx, hy1] at hm; omega
    refine ⟨?_, ?_, ?_⟩
    · intro hodd
      rw [← him12, Finset.sum_image (fun a _ b _ h => h2_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hx1 : x.val % 3 = 1 := (Finset.mem_filter.mp hx).2
      have hin : (2 ^ v_min * x.val) % 3 ≠ 1 := by
        rw [Nat.mul_mod, (two_pow_mod3_cases v_min).2 hodd, hx1]; decide
      rw [deltaYP3_inactive_eq_q_mul v_min p hp0 hp1 k hk x hin]; ring
    · intro heven
      rw [← him21, Finset.sum_image (fun a _ b _ h => h2_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
      have hin : (2 ^ v_min * x.val) % 3 ≠ 1 := by
        rw [Nat.mul_mod, (two_pow_mod3_cases v_min).1 heven, hx2]; decide
      rw [deltaYP3_inactive_eq_q_mul v_min p hp0 hp1 k hk x hin]; ring
    · rw [← ht4_im01, Finset.sum_image (fun a _ b _ h => (t4Map3_bijective (k + 1)).1 h), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hx0 : x.val % 3 = 0 := (Finset.mem_filter.mp hx).2
      have hr := resolventP3_eq (1 - p) (by linarith) (by linarith) (k + 1) (deltaYP3 v_min p k) x
      rw [deltaYP3_zero_on_mul3 v_min p k hk x hx0] at hr
      have hu : deltaUP3 v_min p k x = (1 - p) ^ 2 * deltaUP3 v_min p k (t4Map3 (k + 1) x) := by
        unfold deltaUP3; linarith
      rw [hu]; ring
  have hrec : ∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      shellL2P3 v_min p (k + 1) =
        3 * p ^ 2 * (1 + (1 - p) ^ 2) * resolventEnergyP3 v_min p k ∧
      shellL2P3 v_min p (k + 1) =
        (3 * p / (2 - p)) * shellL2P3 v_min p k +
        (4 * (1 - p) / (3 * (2 - p))) * waveletCrossCovP3 v_min p k := by
    intro v_min p hp0 hp1 k hk
    have hE : shellL2P3 v_min p (k + 1) =
        3 * p ^ 2 * (1 + (1 - p) ^ 2) * resolventEnergyP3 v_min p k := by
      unfold shellL2P3 resolventEnergyP3
      rw [Finset.sum_congr rfl (fun y _ => by rw [deltaYP3_eq_liftEP3_deltaUP3 v_min p hp0 hp1 k hk y]),
        sum_liftEP3_sq v_min p (k + 1) (deltaUP3 v_min p k), pow_succ' (3 : ℝ) (k + 1)]
      have h3ne : (3 ^ (k + 1) : ℝ) ≠ 0 := by positivity
      field_simp [h3ne]; ring
    have hq := (universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.1 3 v_min k
      (by decide) (by decide) p hp0 hp1 (deltaYP3 v_min p k) (deltaYP3 v_min p (k + 1))
      (deltaYP3_two_term_eq v_min p hp0 hp1 k hk)).1
    have hcc : ∑ x : ZMod (3 ^ (k + 1)),
        deltaYP3 v_min p (k + 1) (2 * branchEmbQ 3 v_min (k + 1) (by decide) x) *
          deltaYP3 v_min p k x =
        ∑ x ∈ activeUnitSet3 (k + 1), deltaXP3 v_min p k x * deltaYP3 v_min p k x := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have hx0 : x.val % 3 = 0 := by
        by_contra hne; exact hx ((mem_activeUnitSet3_iff (k + 1) x).mpr hne)
      rw [deltaYP3_zero_on_mul3 v_min p k hk x hx0, mul_zero]
    refine ⟨hE, ?_⟩
    unfold shellL2P3 waveletCrossCovP3
    simp only [Nat.cast_ofNat] at hq
    change ((3 : ℝ) ^ (k + 2))⁻¹ * ∑ y : ZMod (3 ^ (k + 2)), deltaYP3 v_min p (k + 1) y ^ 2 = _
    rw [hq, hcc]
    have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
    have h2p_ne : 2 - p ≠ 0 := by linarith
    push_cast
    rw [pow_succ' (3 : ℝ) k]
    field_simp [h3ne, h2p_ne]; ring
  refine ⟨hquad, hstr, hrec, ?_, ?_⟩
  · intro p hp0 hp1 k hk
    have h1 := (universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.1 3 1 k
      (by decide) (by decide) p hp0 hp1
      (fun x => perronZP3 p (k + 1) x - perronZP3 p k (projMod3 k x))
      (fun y => perronZP3 p (k + 2) y - perronZP3 p (k + 1) (projMod3 (k + 1) y))
      (fun y => by
        have h := deltaYP3_two_term_eq 1 p hp0 hp1 k hk y
        unfold perronZP3 deltaYP3 syrSourceQ at *
        split_ifs at h ⊢ <;> linarith)).2
      (fun x hx0 => by
        unfold perronZP3
        have hpx : (projMod3 k x).val % 3 = 0 := by rw [projMod3_mod3_eq k hk x, hx0]
        rw [hP3_zero_on_mul3 1 p (k + 1) (by omega) x hx0, hP3_zero_on_mul3 1 p k hk _ hpx]; ring)
      (fun y hy0 => by
        unfold perronZP3
        have hpy : (projMod3 (k + 1) y).val % 3 = 0 := by rw [projMod3_mod3_eq (k + 1) (by omega) y, hy0]
        rw [hP3_zero_on_mul3 1 p (k + 2) (by omega) y hy0, hP3_zero_on_mul3 1 p (k + 1) (by omega) _ hpy]; ring)
    simpa only [unitShellL2P3, unitActCrossCovP3, activeUnitSet3, branchEmbThree,
      show 3 - 1 = 2 by decide, Nat.cast_ofNat] using h1
  · intro v_min p hp0 hp1 C r hC hr0 hr1 hbd N
    rw [(exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 v_min p hp0 hp1 N).2.2]
    have hgeom : ∀ M : ℕ, (1 - r) * ∑ k ∈ Finset.range M, r ^ k = 1 - r ^ M := by
      intro M; induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hsum_le : ∑ k ∈ Finset.range N, shellL2P3 v_min p k ≤ C * ∑ k ∈ Finset.range N, r ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun k _ => hbd k)
    have hrn : 0 ≤ r ^ N := pow_nonneg hr0 N
    have h1r_pos : 0 < 1 - r := by linarith
    have hsum_r : ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ h1r_pos, mul_comm, hgeom N]; linarith
    have hCmul : C * ∑ k ∈ Finset.range N, r ^ k ≤ C / (1 - r) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hsum_r hC
    linarith

/-! ### Pure-`ℝ` Cauchy-Schwarz & `2 × 2` Triangular Sandwich Helpers -/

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
      have hterm : ∀ y ∈ s, (a x * b y - a y * b x) ^ 2 =
          a x ^ 2 * b y ^ 2 - 2 * (a x * b x) * (a y * b y) + b x ^ 2 * a y ^ 2 := by
        intro y _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have hmid : ∑ x ∈ s, 2 * (a x * b x) = 2 * ∑ x ∈ s, a x * b x := by rw [Finset.mul_sum]
    rw [hmid]; ring
  linarith

private lemma l2_norm_sub_bounds {α : Type*} (s : Finset α) (a b : α → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    let X := Real.sqrt (∑ x ∈ s, a x ^ 2)
    let Y := Real.sqrt (∑ x ∈ s, b x ^ 2)
    let F := Real.sqrt (∑ x ∈ s, (a x - c * b x) ^ 2)
    X - c * Y ≤ F ∧ F ≤ X + c * Y := by
  dsimp only
  set Sx := ∑ x ∈ s, a x ^ 2
  set Sy := ∑ x ∈ s, b x ^ 2
  set Sf := ∑ x ∈ s, (a x - c * b x) ^ 2
  have hSx : 0 ≤ Sx := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSy : 0 ≤ Sy := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSf : 0 ≤ Sf := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := finset_cauchy_schwarz s a b
  have hX : Real.sqrt Sx ^ 2 = Sx := Real.sq_sqrt hSx
  have hY : Real.sqrt Sy ^ 2 = Sy := Real.sq_sqrt hSy
  have hF : Real.sqrt Sf ^ 2 = Sf := Real.sq_sqrt hSf
  have hXY_nonneg : 0 ≤ Real.sqrt Sx * Real.sqrt Sy := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hprod_sq : (Real.sqrt Sx * Real.sqrt Sy) ^ 2 = Sx * Sy := by
    rw [mul_pow, hX, hY]
  have hab_le : ∑ x ∈ s, a x * b x ≤ Real.sqrt Sx * Real.sqrt Sy := by
    nlinarith [sq_nonneg (∑ x ∈ s, a x * b x - Real.sqrt Sx * Real.sqrt Sy)]
  have hab_ge : -(Real.sqrt Sx * Real.sqrt Sy) ≤ ∑ x ∈ s, a x * b x := by
    nlinarith [sq_nonneg (∑ x ∈ s, a x * b x + Real.sqrt Sx * Real.sqrt Sy)]
  have hexp : Sf = Sx - 2 * c * (∑ x ∈ s, a x * b x) + c ^ 2 * Sy := by
    dsimp only [Sf, Sx, Sy]
    have ht : ∀ x ∈ s, (a x - c * b x) ^ 2 = a x ^ 2 - 2 * c * (a x * b x) + c ^ 2 * b x ^ 2 := by
      intro x _; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hlo_sq : (Real.sqrt Sx - c * Real.sqrt Sy) ^ 2 ≤ Sf := by
    have : (Real.sqrt Sx - c * Real.sqrt Sy) ^ 2 =
        Sx - 2 * c * (Real.sqrt Sx * Real.sqrt Sy) + c ^ 2 * Sy := by
      calc (Real.sqrt Sx - c * Real.sqrt Sy) ^ 2
          = Real.sqrt Sx ^ 2 - 2 * c * (Real.sqrt Sx * Real.sqrt Sy) + c ^ 2 * Real.sqrt Sy ^ 2 := by ring
        _ = Sx - 2 * c * (Real.sqrt Sx * Real.sqrt Sy) + c ^ 2 * Sy := by rw [hX, hY]
    rw [this, hexp]; nlinarith
  have hhi_sq : Sf ≤ (Real.sqrt Sx + c * Real.sqrt Sy) ^ 2 := by
    have : (Real.sqrt Sx + c * Real.sqrt Sy) ^ 2 =
        Sx + 2 * c * (Real.sqrt Sx * Real.sqrt Sy) + c ^ 2 * Sy := by
      calc (Real.sqrt Sx + c * Real.sqrt Sy) ^ 2
          = Real.sqrt Sx ^ 2 + 2 * c * (Real.sqrt Sx * Real.sqrt Sy) + c ^ 2 * Real.sqrt Sy ^ 2 := by ring
        _ = Sx + 2 * c * (Real.sqrt Sx * Real.sqrt Sy) + c ^ 2 * Sy := by rw [hX, hY]
    rw [this, hexp]; nlinarith
  constructor
  · have hFn := Real.sqrt_nonneg Sf
    by_cases hneg : Real.sqrt Sx - c * Real.sqrt Sy ≤ 0
    · linarith
    · nlinarith [hF, hlo_sq]
  · have hFn := Real.sqrt_nonneg Sf
    have hpos : 0 ≤ Real.sqrt Sx + c * Real.sqrt Sy :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))
    nlinarith [hF, hhi_sq]

private lemma sq_le_sq_of_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

private lemma resolvent_two_sided_pure_real (q X Y F1 F2 F : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hF1 : 0 ≤ F1) (hF2 : 0 ≤ F2) (_hF : 0 ≤ F)
    (h1_lo : X - q ^ 2 * Y ≤ F1) (h1_hi : F1 ≤ X + q ^ 2 * Y)
    (h2_lo : Y - q ^ 4 * X ≤ F2) (h2_hi : F2 ≤ Y + q ^ 4 * X)
    (hFsq : F1 ^ 2 + F2 ^ 2 = F ^ 2)
    (hstr : F1 = q * F2 ∨ F2 = q * F1) :
    let S := (1 + q ^ 4) * X ^ 2 + Y ^ 2
    S ≤ ((1 + q ^ 2 + q ^ 4) / ((1 - q ^ 3) ^ 2 * (1 + q ^ 2))) * F ^ 2 ∧
    ((1 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 4 + q ^ 8))) * F ^ 2 ≤ S ∧
    (q + q ^ 5 ≤ 1 → ((1 + q ^ 2 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 3) ^ 2)) * F ^ 2 ≤ S) := by
  dsimp only
  set S := (1 + q ^ 4) * X ^ 2 + Y ^ 2
  have h1q2 : 0 < 1 + q ^ 2 := by positivity
  have h1q4 : 0 < 1 + q ^ 4 := by positivity
  have h1q3 : 0 < 1 - q ^ 3 := by
    have hq2 : q ^ 2 < 1 := by nlinarith only [hq0, hq1]
    have hq3 : q ^ 3 < 1 := by
      have : q ^ 3 = q ^ 2 * q := by ring
      rw [this]; nlinarith only [hq0, hq1, hq2]
    linarith only [hq3]
  have h1q6 : 0 < 1 - q ^ 6 := by
    have : 1 - q ^ 6 = (1 - q ^ 3) * (1 + q ^ 3) := by ring
    rw [this]; exact mul_pos h1q3 (by positivity)
  have hq4_nonneg : 0 ≤ q ^ 4 := by positivity
  have hq2_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
  -- (A) Universal upper bound
  have hX_ub : (1 - q ^ 6) * X ≤ F1 + q ^ 2 * F2 := by
    have h := mul_le_mul_of_nonneg_left h2_lo hq2_nonneg
    have hid : (X - q ^ 2 * Y) + q ^ 2 * (Y - q ^ 4 * X) = (1 - q ^ 6) * X := by ring
    linarith only [h1_lo, h, hid]
  have hY_ub : (1 - q ^ 6) * Y ≤ F2 + q ^ 4 * F1 := by
    have h := mul_le_mul_of_nonneg_left h1_lo hq4_nonneg
    have hid : (Y - q ^ 4 * X) + q ^ 4 * (X - q ^ 2 * Y) = (1 - q ^ 6) * Y := by ring
    linarith only [h2_lo, h, hid]
  have hX_sq : (1 - q ^ 6) ^ 2 * X ^ 2 ≤ (F1 + q ^ 2 * F2) ^ 2 := by
    have h := sq_le_sq_of_nn (mul_nonneg (le_of_lt h1q6) hX) hX_ub
    have hid : ((1 - q ^ 6) * X) ^ 2 = (1 - q ^ 6) ^ 2 * X ^ 2 := by ring
    linarith only [h, hid]
  have hY_sq : (1 - q ^ 6) ^ 2 * Y ^ 2 ≤ (F2 + q ^ 4 * F1) ^ 2 := by
    have h := sq_le_sq_of_nn (mul_nonneg (le_of_lt h1q6) hY) hY_ub
    have hid : ((1 - q ^ 6) * Y) ^ 2 = (1 - q ^ 6) ^ 2 * Y ^ 2 := by ring
    linarith only [h, hid]
  have hS_ub_raw : (1 - q ^ 6) ^ 2 * S ≤
      (1 + q ^ 4) * (F1 + q ^ 2 * F2) ^ 2 + (F2 + q ^ 4 * F1) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hX_sq (le_of_lt h1q4)
    have hid : (1 - q ^ 6) ^ 2 * S = (1 + q ^ 4) * ((1 - q ^ 6) ^ 2 * X ^ 2) + (1 - q ^ 6) ^ 2 * Y ^ 2 := by
      dsimp only [S]; ring
    linarith only [h1, hY_sq, hid]
  have hS_ub : S ≤ ((1 + q ^ 2 + q ^ 4) / ((1 - q ^ 3) ^ 2 * (1 + q ^ 2))) * F ^ 2 := by
    have hpoly : (1 + q ^ 4) * (F1 + q ^ 2 * F2) ^ 2 + (F2 + q ^ 4 * F1) ^ 2 =
        ((1 + q ^ 3) ^ 2 * (1 + q ^ 2 + q ^ 4) / (1 + q ^ 2)) * F ^ 2 := by
      rcases hstr with h1 | h2
      · have hF2 : (1 + q ^ 2) * F2 ^ 2 = F ^ 2 := by rw [← hFsq, h1]; ring
        rw [h1]; field_simp [ne_of_gt h1q2]; rw [← hF2]; ring
      · have hF1 : (1 + q ^ 2) * F1 ^ 2 = F ^ 2 := by rw [← hFsq, h2]; ring
        rw [h2]; field_simp [ne_of_gt h1q2]; rw [← hF1]; ring
    rw [hpoly] at hS_ub_raw
    have hfac : (1 - q ^ 6) ^ 2 = (1 - q ^ 3) ^ 2 * (1 + q ^ 3) ^ 2 := by ring
    rw [hfac] at hS_ub_raw
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (pow_pos h1q3 2) h1q2)]
    have hmul : (1 + q ^ 3) ^ 2 * (S * ((1 - q ^ 3) ^ 2 * (1 + q ^ 2))) ≤
        (1 + q ^ 3) ^ 2 * ((1 + q ^ 2 + q ^ 4) * F ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hS_ub_raw (le_of_lt h1q2)
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt h1q2)] at h1
      linarith only [h1]
    exact le_of_mul_le_mul_left hmul (by positivity)
  -- (B) Universal all-q lower bound
  have hS_lb_all : ((1 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 4 + q ^ 8))) * F ^ 2 ≤ S := by
    have hden_pos : 0 < (1 + q ^ 2) * (1 + q ^ 4 + q ^ 8) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    rcases hstr with h1 | h2
    · have hF2sq : (1 + q ^ 2) * F2 ^ 2 = F ^ 2 := by rw [← hFsq, h1]; ring
      have hsq : F2 ^ 2 ≤ (Y + q ^ 4 * X) ^ 2 := sq_le_sq_of_nn hF2 h2_hi
      have hcs : (1 + q ^ 4) * (Y + q ^ 4 * X) ^ 2 ≤ (1 + q ^ 4 + q ^ 8) * S := by
        have hid : (1 + q ^ 4 + q ^ 8) * S - (1 + q ^ 4) * (Y + q ^ 4 * X) ^ 2 =
            ((1 + q ^ 4) * X - q ^ 4 * Y) ^ 2 := by dsimp only [S]; ring
        linarith only [hid, sq_nonneg ((1 + q ^ 4) * X - q ^ 4 * Y)]
      have h1' : (1 + q ^ 4) * F2 ^ 2 ≤ (1 + q ^ 4 + q ^ 8) * S :=
        le_trans (mul_le_mul_of_nonneg_left hsq (le_of_lt h1q4)) hcs
      have h2' := mul_le_mul_of_nonneg_left h1' (le_of_lt h1q2)
      have hlhs : (1 + q ^ 2) * ((1 + q ^ 4) * F2 ^ 2) = (1 + q ^ 4) * F ^ 2 := by
        rw [← hF2sq]; ring
      linarith only [h2', hlhs]
    · have hF1sq : (1 + q ^ 2) * F1 ^ 2 = F ^ 2 := by rw [← hFsq, h2]; ring
      have hsq : F1 ^ 2 ≤ (X + q ^ 2 * Y) ^ 2 := sq_le_sq_of_nn hF1 h1_hi
      have hcs : (1 + q ^ 4) * (X + q ^ 2 * Y) ^ 2 ≤ (1 + q ^ 4 + q ^ 8) * S := by
        have hid : (1 + q ^ 4 + q ^ 8) * S - (1 + q ^ 4) * (X + q ^ 2 * Y) ^ 2 =
            (q ^ 2 * (1 + q ^ 4) * X - Y) ^ 2 := by dsimp only [S]; ring
        linarith only [hid, sq_nonneg (q ^ 2 * (1 + q ^ 4) * X - Y)]
      have h1' : (1 + q ^ 4) * F1 ^ 2 ≤ (1 + q ^ 4 + q ^ 8) * S :=
        le_trans (mul_le_mul_of_nonneg_left hsq (le_of_lt h1q4)) hcs
      have h2' := mul_le_mul_of_nonneg_left h1' (le_of_lt h1q2)
      have hlhs : (1 + q ^ 2) * ((1 + q ^ 4) * F1 ^ 2) = (1 + q ^ 4) * F ^ 2 := by
        rw [← hF1sq]; ring
      linarith only [h2', hlhs]
  -- (C) Sharp physical-regime lower bound (q + q^5 <= 1)
  have hS_lb_sharp : q + q ^ 5 ≤ 1 →
      ((1 + q ^ 2 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 3) ^ 2)) * F ^ 2 ≤ S := by
    intro hq5
    set c1 := q - q ^ 2 - q ^ 6
    set c2 := 1 + q ^ 4 - q ^ 5
    have hc1 : 0 ≤ c1 := by
      have h := mul_le_mul_of_nonneg_left hq5 (le_of_lt hq0)
      have hid : c1 = q * 1 - q * (q + q ^ 5) := by dsimp only [c1]; ring
      linarith only [h, hid]
    have hc2 : 0 < c2 := by
      have hq45 : q ^ 5 ≤ q ^ 4 := by
        have h := mul_le_mul_of_nonneg_left (le_of_lt hq1) hq4_nonneg
        have hid : q ^ 5 = q ^ 4 * q := by ring
        linarith only [h, hid]
      dsimp only [c2]; linarith only [hq45]
    have hden_pos : 0 < (1 + q ^ 2) * (1 + q ^ 3) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hcs_gen : ∀ u v : ℝ,
        (1 + q ^ 4) * (u * X + v * Y) ^ 2 ≤ (u ^ 2 + (1 + q ^ 4) * v ^ 2) * S := by
      intro u v
      have hid : (u ^ 2 + (1 + q ^ 4) * v ^ 2) * S - (1 + q ^ 4) * (u * X + v * Y) ^ 2 =
          (u * Y - (1 + q ^ 4) * v * X) ^ 2 := by dsimp only [S]; ring
      linarith only [hid, sq_nonneg (u * Y - (1 + q ^ 4) * v * X)]
    have hc_pos : 0 < c1 * q + c2 := add_pos_of_nonneg_of_pos (mul_nonneg hc1 (le_of_lt hq0)) hc2
    rcases hstr with h1 | h2
    · have hF2sq : (1 + q ^ 2) * F2 ^ 2 = F ^ 2 := by rw [← hFsq, h1]; ring
      have hlin : (c1 * q + c2) * F2 ≤ (c1 + c2 * q ^ 4) * X + (c1 * q ^ 2 + c2) * Y := by
        have ha := mul_le_mul_of_nonneg_left h1_hi hc1
        have hb := mul_le_mul_of_nonneg_left h2_hi (le_of_lt hc2)
        have hcomb : c1 * F1 + c2 * F2 ≤ c1 * (X + q ^ 2 * Y) + c2 * (Y + q ^ 4 * X) := by
          linarith only [ha, hb]
        rw [h1] at hcomb
        have hid1 : c1 * (q * F2) + c2 * F2 = (c1 * q + c2) * F2 := by ring
        have hid2 : c1 * (X + q ^ 2 * Y) + c2 * (Y + q ^ 4 * X) =
            (c1 + c2 * q ^ 4) * X + (c1 * q ^ 2 + c2) * Y := by ring
        linarith only [hcomb, hid1, hid2]
      have hsq := sq_le_sq_of_nn (mul_nonneg (le_of_lt hc_pos) hF2) hlin
      have hcs := hcs_gen (c1 + c2 * q ^ 4) (c1 * q ^ 2 + c2)
      have hchain : (1 + q ^ 4) * ((c1 * q + c2) ^ 2 * F2 ^ 2) ≤
          ((c1 + c2 * q ^ 4) ^ 2 + (1 + q ^ 4) * (c1 * q ^ 2 + c2) ^ 2) * S := by
        have h1' := mul_le_mul_of_nonneg_left hsq (le_of_lt h1q4)
        have hid : ((c1 * q + c2) * F2) ^ 2 = (c1 * q + c2) ^ 2 * F2 ^ 2 := by ring
        rw [hid] at h1'; exact le_trans h1' hcs
      have hpoly : ((c1 + c2 * q ^ 4) ^ 2 + (1 + q ^ 4) * (c1 * q ^ 2 + c2) ^ 2) * (1 + q ^ 2 + q ^ 4) =
          (c1 * q + c2) ^ 2 * (1 + q ^ 4) * (1 + q ^ 3) ^ 2 := by
        dsimp only [c1, c2]; ring
      have hpos_fac : 0 < (c1 * q + c2) ^ 2 * (1 + q ^ 4) := mul_pos (pow_pos hc_pos 2) h1q4
      have hstep1 := mul_le_mul_of_nonneg_right hchain (by positivity : 0 ≤ (1 + q ^ 2 + q ^ 4) * (1 + q ^ 2))
      have hstep2 : ((c1 * q + c2) ^ 2 * (1 + q ^ 4)) * ((1 + q ^ 2 + q ^ 4) * F ^ 2) ≤
          ((c1 * q + c2) ^ 2 * (1 + q ^ 4)) * (S * ((1 + q ^ 2) * (1 + q ^ 3) ^ 2)) := by
        calc ((c1 * q + c2) ^ 2 * (1 + q ^ 4)) * ((1 + q ^ 2 + q ^ 4) * F ^ 2)
            = (1 + q ^ 4) * ((c1 * q + c2) ^ 2 * F2 ^ 2) * ((1 + q ^ 2 + q ^ 4) * (1 + q ^ 2)) := by
              rw [← hF2sq]; ring
          _ ≤ ((c1 + c2 * q ^ 4) ^ 2 + (1 + q ^ 4) * (c1 * q ^ 2 + c2) ^ 2) * S *
                ((1 + q ^ 2 + q ^ 4) * (1 + q ^ 2)) := hstep1
          _ = (((c1 + c2 * q ^ 4) ^ 2 + (1 + q ^ 4) * (c1 * q ^ 2 + c2) ^ 2) * (1 + q ^ 2 + q ^ 4)) *
                (S * (1 + q ^ 2)) := by ring
          _ = ((c1 * q + c2) ^ 2 * (1 + q ^ 4)) * (S * ((1 + q ^ 2) * (1 + q ^ 3) ^ 2)) := by
              rw [hpoly]; ring
      exact le_of_mul_le_mul_left hstep2 hpos_fac
    · have hF1sq : (1 + q ^ 2) * F1 ^ 2 = F ^ 2 := by rw [← hFsq, h2]; ring
      have hlin : (c2 + c1 * q) * F1 ≤ (c2 + c1 * q ^ 4) * X + (c2 * q ^ 2 + c1) * Y := by
        have ha := mul_le_mul_of_nonneg_left h1_hi (le_of_lt hc2)
        have hb := mul_le_mul_of_nonneg_left h2_hi hc1
        have hcomb : c2 * F1 + c1 * F2 ≤ c2 * (X + q ^ 2 * Y) + c1 * (Y + q ^ 4 * X) := by
          linarith only [ha, hb]
        rw [h2] at hcomb
        have hid1 : c2 * F1 + c1 * (q * F1) = (c2 + c1 * q) * F1 := by ring
        have hid2 : c2 * (X + q ^ 2 * Y) + c1 * (Y + q ^ 4 * X) =
            (c2 + c1 * q ^ 4) * X + (c2 * q ^ 2 + c1) * Y := by ring
        linarith only [hcomb, hid1, hid2]
      have hsq := sq_le_sq_of_nn (mul_nonneg (by linarith only [hc_pos]) hF1) hlin
      have hcs := hcs_gen (c2 + c1 * q ^ 4) (c2 * q ^ 2 + c1)
      have hchain : (1 + q ^ 4) * ((c2 + c1 * q) ^ 2 * F1 ^ 2) ≤
          ((c2 + c1 * q ^ 4) ^ 2 + (1 + q ^ 4) * (c2 * q ^ 2 + c1) ^ 2) * S := by
        have h1' := mul_le_mul_of_nonneg_left hsq (le_of_lt h1q4)
        have hid : ((c2 + c1 * q) * F1) ^ 2 = (c2 + c1 * q) ^ 2 * F1 ^ 2 := by ring
        rw [hid] at h1'; exact le_trans h1' hcs
      have hpoly : ((c2 + c1 * q ^ 4) ^ 2 + (1 + q ^ 4) * (c2 * q ^ 2 + c1) ^ 2) * (1 + q ^ 2 + q ^ 4) =
          (c2 + c1 * q) ^ 2 * (1 + q ^ 4) * (1 + q ^ 3) ^ 2 := by
        dsimp only [c1, c2]; ring
      have hpos_fac : 0 < (c2 + c1 * q) ^ 2 * (1 + q ^ 4) := by
        have hc21 : 0 < c2 + c1 * q := by linarith only [hc_pos]
        exact mul_pos (pow_pos hc21 2) h1q4
      have hstep1 := mul_le_mul_of_nonneg_right hchain (by positivity : 0 ≤ (1 + q ^ 2 + q ^ 4) * (1 + q ^ 2))
      have hstep2 : ((c2 + c1 * q) ^ 2 * (1 + q ^ 4)) * ((1 + q ^ 2 + q ^ 4) * F ^ 2) ≤
          ((c2 + c1 * q) ^ 2 * (1 + q ^ 4)) * (S * ((1 + q ^ 2) * (1 + q ^ 3) ^ 2)) := by
        calc ((c2 + c1 * q) ^ 2 * (1 + q ^ 4)) * ((1 + q ^ 2 + q ^ 4) * F ^ 2)
            = (1 + q ^ 4) * ((c2 + c1 * q) ^ 2 * F1 ^ 2) * ((1 + q ^ 2 + q ^ 4) * (1 + q ^ 2)) := by
              rw [← hF1sq]; ring
          _ ≤ ((c2 + c1 * q ^ 4) ^ 2 + (1 + q ^ 4) * (c2 * q ^ 2 + c1) ^ 2) * S *
                ((1 + q ^ 2 + q ^ 4) * (1 + q ^ 2)) := hstep1
          _ = (((c2 + c1 * q ^ 4) ^ 2 + (1 + q ^ 4) * (c2 * q ^ 2 + c1) ^ 2) * (1 + q ^ 2 + q ^ 4)) *
                (S * (1 + q ^ 2)) := by ring
          _ = ((c2 + c1 * q) ^ 2 * (1 + q ^ 4)) * (S * ((1 + q ^ 2) * (1 + q ^ 3) ^ 2)) := by
              rw [hpoly]; ring
      exact le_of_mul_le_mul_left hstep2 hpos_fac
  exact ⟨hS_ub, hS_lb_all, hS_lb_sharp⟩

private lemma all_vmin_all_p_shellL2_sandwich_core (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    let q := 1 - p
    shellL2P3 v_min p (k + 1) ≤
      (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) * shellL2P3 v_min p k ∧
    waveletCrossCovP3 v_min p k ≤
      (9 * q ^ 2 / (2 * (1 + q + q ^ 2))) * shellL2P3 v_min p k ∧
    (3 * (1 - q) ^ 2 * (1 + q ^ 4) / (1 + q ^ 4 + q ^ 8)) * shellL2P3 v_min p k ≤
      shellL2P3 v_min p (k + 1) ∧
    (q + q ^ 5 ≤ 1 →
      (3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤
        shellL2P3 v_min p (k + 1) ∧
      -(9 * q ^ 2 * (1 - q) / (2 * (1 + q) * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤
        waveletCrossCovP3 v_min p k) := by
  dsimp only
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  set U := deltaUP3 v_min p k
  set f := deltaYP3 v_min p k
  set S1 := stratumSet3 (k + 1) 1
  set S2 := stratumSet3 (k + 1) 2
  set S0 := stratumSet3 (k + 1) 0
  have hpart_all : ∀ g : ZMod (3 ^ (k + 1)) → ℝ,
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
      simp only [S0, S1, S2, stratumSet3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h01 h2; omega
    rw [hu, Finset.sum_union hd012, Finset.sum_union hd01]
  have ht4_im12 : S1.image (t4Map3 (k + 1)) = S2 := by
    ext y; simp only [S1, S2, stratumSet3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx1, rfl⟩; rw [t4Map3_mod3 (k + 1) (by omega) x, Nat.add_mod, hx1]
    · intro hy2
      rcases (t4Map3_bijective (k + 1)).2 y with ⟨x, hx⟩
      refine ⟨x, ?_, hx⟩
      have hm := t4Map3_mod3 (k + 1) (by omega) x; rw [hx, hy2] at hm; omega
  have ht4_2_im21 : S2.image (fun x => t4Map3 (k + 1) (t4Map3 (k + 1) x)) = S1 := by
    ext y; simp only [S1, S2, stratumSet3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx2, rfl⟩
      rw [t4Map3_mod3 (k + 1) (by omega), Nat.add_mod, t4Map3_mod3 (k + 1) (by omega),
        Nat.add_mod x.val 1 3, hx2]
    · intro hy1
      rcases (t4Map3_bijective (k + 1)).2 y with ⟨z, hz⟩
      rcases (t4Map3_bijective (k + 1)).2 z with ⟨x, hx⟩
      refine ⟨x, ?_, by rw [hx, hz]⟩
      have hm1 := t4Map3_mod3 (k + 1) (by omega) z; rw [hz, hy1] at hm1
      have hm2 := t4Map3_mod3 (k + 1) (by omega) x; rw [hx] at hm2
      omega
  set X := Real.sqrt (∑ x ∈ S1, U x ^ 2)
  set Y := Real.sqrt (∑ x ∈ S2, U x ^ 2)
  set F1 := Real.sqrt (∑ x ∈ S1, f x ^ 2)
  set F2 := Real.sqrt (∑ x ∈ S2, f x ^ 2)
  set F := Real.sqrt (∑ x : ZMod (3 ^ (k + 1)), f x ^ 2)
  have hsumU_t4 : ∑ x ∈ S1, U (t4Map3 (k + 1) x) ^ 2 = ∑ y ∈ S2, U y ^ 2 := by
    rw [← ht4_im12, Finset.sum_image (fun a _ b _ h => (t4Map3_bijective (k + 1)).1 h)]
  have hsumU_t42 : ∑ x ∈ S2, U (t4Map3 (k + 1) (t4Map3 (k + 1) x)) ^ 2 = ∑ y ∈ S1, U y ^ 2 := by
    have hinj2 : Function.Injective (fun x => t4Map3 (k + 1) (t4Map3 (k + 1) x)) :=
      (t4Map3_bijective (k + 1)).1.comp (t4Map3_bijective (k + 1)).1
    rw [← ht4_2_im21, Finset.sum_image (fun a _ b _ h => hinj2 h)]
  have hb1 := l2_norm_sub_bounds S1 U (fun x => U (t4Map3 (k + 1) x)) (q ^ 2) (sq_nonneg q)
  dsimp only at hb1
  have hf1_eq : ∑ x ∈ S1, (U x - q ^ 2 * U (t4Map3 (k + 1) x)) ^ 2 = ∑ x ∈ S1, f x ^ 2 := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hr := resolventP3_eq q hq0 hq1 (k + 1) f x
    change U x - q ^ 2 * U (t4Map3 (k + 1) x) = f x at hr
    rw [hr]
  rw [hsumU_t4, hf1_eq] at hb1
  have hb2 := l2_norm_sub_bounds S2 U (fun x => U (t4Map3 (k + 1) (t4Map3 (k + 1) x))) (q ^ 4) (by positivity)
  dsimp only at hb2
  have hf2_eq : ∑ x ∈ S2, (U x - q ^ 4 * U (t4Map3 (k + 1) (t4Map3 (k + 1) x))) ^ 2 = ∑ x ∈ S2, f x ^ 2 := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
    have ht0 : (t4Map3 (k + 1) x).val % 3 = 0 := by
      rw [t4Map3_mod3 (k + 1) (by omega) x, Nat.add_mod, hx2]
    have hr1 := resolventP3_eq q hq0 hq1 (k + 1) f x
    have hr2 := resolventP3_eq q hq0 hq1 (k + 1) f (t4Map3 (k + 1) x)
    have hfz : f (t4Map3 (k + 1) x) = 0 := deltaYP3_zero_on_mul3 v_min p k hk _ ht0
    rw [hfz] at hr2
    change U x - q ^ 2 * U (t4Map3 (k + 1) x) = f x at hr1
    change U (t4Map3 (k + 1) x) - q ^ 2 * U (t4Map3 (k + 1) (t4Map3 (k + 1) x)) = 0 at hr2
    have hcomb : U x - q ^ 4 * U (t4Map3 (k + 1) (t4Map3 (k + 1) x)) = f x := by
      linear_combination hr1 + q ^ 2 * hr2
    rw [hcomb]
  rw [hsumU_t42, hf2_eq] at hb2
  have hf0_sum : ∑ x ∈ S0, f x ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hfx : f x = 0 := deltaYP3_zero_on_mul3 v_min p k hk x (Finset.mem_filter.mp hx).2
    rw [hfx]; ring
  have hFsq : F1 ^ 2 + F2 ^ 2 = F ^ 2 := by
    dsimp only [F1, F2, F]
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      hpart_all (fun x => f x ^ 2), hf0_sum, zero_add]
  have hstr_law := exact_p_deformed_t4_resolvent_l2_energy_and_stratum_law.2.1 v_min p hp0 hp1 k hk
  have hstr_eq : F1 = q * F2 ∨ F2 = q * F1 := by
    by_cases hodd : v_min % 2 = 1
    · left
      have h := hstr_law.1 hodd
      dsimp only [F1, F2]
      rw [h, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq (le_of_lt hq0)]
    · right
      have h := hstr_law.2.1 (by omega)
      dsimp only [F1, F2]
      rw [h, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq (le_of_lt hq0)]
  have hS_eq : (1 + q ^ 4) * X ^ 2 + Y ^ 2 = ∑ x : ZMod (3 ^ (k + 1)), U x ^ 2 := by
    dsimp only [X, Y]
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
      hpart_all (fun x => U x ^ 2), hstr_law.2.2]
    ring
  have hF2_eq : F ^ 2 = ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h2s := resolvent_two_sided_pure_real q X Y F1 F2 F hq0 hq1
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hb1.1 hb1.2 hb2.1 hb2.2 hFsq hstr_eq
  dsimp only at h2s
  rw [hS_eq, hF2_eq] at h2s
  have hrec := exact_p_deformed_t4_resolvent_l2_energy_and_stratum_law.2.2.1 v_min p hp0 hp1 k hk
  have hsh_eq : shellL2P3 v_min p (k + 1) =
      3 * (1 - q) ^ 2 * (1 + q ^ 2) * ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (k + 1)), U x ^ 2) := by
    rw [hrec.1]
    unfold resolventEnergyP3
    dsimp only [U]
    have hcoef : 3 * p ^ 2 * (1 + (1 - p) ^ 2) = 3 * (1 - q) ^ 2 * (1 + q ^ 2) := by
      dsimp only [q]; ring
    rw [hcoef]
  have hshk_eq : shellL2P3 v_min p k = (3 ^ (k + 1) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2 := rfl
  have hfac_nn : 0 ≤ 3 * (1 - q) ^ 2 * (1 + q ^ 2) * (3 ^ (k + 1) : ℝ)⁻¹ := by positivity
  have h1q3_ne : 1 - q ^ 3 ≠ 0 := by
    have : q ^ 3 < 1 := by nlinarith [sq_nonneg q]
    linarith
  have h1q2_ne : 1 + q ^ 2 ≠ 0 := by positivity
  have h1qq_ne : 1 + q + q ^ 2 ≠ 0 := by positivity
  have h1mqq_pos : 0 < 1 - q + q ^ 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have h1mqq_ne : 1 - q + q ^ 2 ≠ 0 := ne_of_gt h1mqq_pos
  have h1pq_ne : 1 + q ≠ 0 := by positivity
  have h1q3p_ne : 1 + q ^ 3 ≠ 0 := by positivity
  have h1q48_ne : 1 + q ^ 4 + q ^ 8 ≠ 0 := by positivity
  have hrec2 : shellL2P3 v_min p (k + 1) =
      (3 * (1 - q) / (1 + q)) * shellL2P3 v_min p k +
      (4 * q / (3 * (1 + q))) * waveletCrossCovP3 v_min p k := by
    rw [hrec.2]
    have hc1 : 3 * p / (2 - p) = 3 * (1 - q) / (1 + q) := by dsimp only [q]; congr 1 <;> ring
    have hc2 : 4 * (1 - p) / (3 * (2 - p)) = 4 * q / (3 * (1 + q)) := by
      dsimp only [q]; congr 1; ring
    rw [hc1, hc2]
  have h4q_pos : 0 < 4 * q / (3 * (1 + q)) := by positivity
  -- (1) Universal upper bound on shellL2P3
  have hub_sh : shellL2P3 v_min p (k + 1) ≤
      (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) * shellL2P3 v_min p k := by
    rw [hsh_eq, hshk_eq]
    have h1 := mul_le_mul_of_nonneg_left h2s.1 hfac_nn
    have hcoef : 3 * (1 - q) ^ 2 * (1 + q ^ 2) *
        ((1 + q ^ 2 + q ^ 4) / ((1 - q ^ 3) ^ 2 * (1 + q ^ 2))) =
        3 * (1 - q + q ^ 2) / (1 + q + q ^ 2) := by
      have h3 : 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
      have h4 : 1 + q ^ 2 + q ^ 4 = (1 - q + q ^ 2) * (1 + q + q ^ 2) := by ring
      field_simp [h1q3_ne, h1q2_ne, h1qq_ne]; rw [h3, h4]; ring
    calc 3 * (1 - q) ^ 2 * (1 + q ^ 2) * ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, U x ^ 2)
        = 3 * (1 - q) ^ 2 * (1 + q ^ 2) * (3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, U x ^ 2 := by ring
      _ ≤ 3 * (1 - q) ^ 2 * (1 + q ^ 2) * (3 ^ (k + 1) : ℝ)⁻¹ *
            (((1 + q ^ 2 + q ^ 4) / ((1 - q ^ 3) ^ 2 * (1 + q ^ 2))) * ∑ x, f x ^ 2) := h1
      _ = (3 * (1 - q) ^ 2 * (1 + q ^ 2) *
            ((1 + q ^ 2 + q ^ 4) / ((1 - q ^ 3) ^ 2 * (1 + q ^ 2)))) *
            ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, f x ^ 2) := by ring
      _ = (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) *
            ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, f x ^ 2) := by rw [hcoef]
  -- (2) Upper bound on waveletCrossCovP3
  have hub_cc : waveletCrossCovP3 v_min p k ≤
      (9 * q ^ 2 / (2 * (1 + q + q ^ 2))) * shellL2P3 v_min p k := by
    have hdiff : (4 * q / (3 * (1 + q))) * waveletCrossCovP3 v_min p k ≤
        (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2) - 3 * (1 - q) / (1 + q)) * shellL2P3 v_min p k := by
      linarith only [hub_sh, hrec2]
    have hcoef : 3 * (1 - q + q ^ 2) / (1 + q + q ^ 2) - 3 * (1 - q) / (1 + q) =
        (4 * q / (3 * (1 + q))) * (9 * q ^ 2 / (2 * (1 + q + q ^ 2))) := by
      field_simp [h1qq_ne, h1pq_ne]; ring
    rw [hcoef, mul_assoc] at hdiff
    exact le_of_mul_le_mul_left hdiff h4q_pos
  -- (3) Universal all-q lower bound on shellL2P3
  have hlb_all : (3 * (1 - q) ^ 2 * (1 + q ^ 4) / (1 + q ^ 4 + q ^ 8)) * shellL2P3 v_min p k ≤
      shellL2P3 v_min p (k + 1) := by
    rw [hsh_eq, hshk_eq]
    have h1 := mul_le_mul_of_nonneg_left h2s.2.1 hfac_nn
    have hcoef : 3 * (1 - q) ^ 2 * (1 + q ^ 2) *
        ((1 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 4 + q ^ 8))) =
        3 * (1 - q) ^ 2 * (1 + q ^ 4) / (1 + q ^ 4 + q ^ 8) := by
      field_simp [h1q2_ne, h1q48_ne]
    calc (3 * (1 - q) ^ 2 * (1 + q ^ 4) / (1 + q ^ 4 + q ^ 8)) *
            ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, f x ^ 2)
        = (3 * (1 - q) ^ 2 * (1 + q ^ 2) *
            ((1 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 4 + q ^ 8)))) *
            ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, f x ^ 2) := by rw [hcoef]
      _ = 3 * (1 - q) ^ 2 * (1 + q ^ 2) * (3 ^ (k + 1) : ℝ)⁻¹ *
            (((1 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 4 + q ^ 8))) * ∑ x, f x ^ 2) := by ring
      _ ≤ 3 * (1 - q) ^ 2 * (1 + q ^ 2) * (3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, U x ^ 2 := h1
      _ = 3 * (1 - q) ^ 2 * (1 + q ^ 2) * ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, U x ^ 2) := by ring
  -- (4) Sharp physical-regime lower bound (q + q^5 <= 1)
  have hlb_sharp : q + q ^ 5 ≤ 1 →
      (3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤
        shellL2P3 v_min p (k + 1) ∧
      -(9 * q ^ 2 * (1 - q) / (2 * (1 + q) * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤
        waveletCrossCovP3 v_min p k := by
    intro hq5
    have hlb_sh : (3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2))) *
          shellL2P3 v_min p k ≤ shellL2P3 v_min p (k + 1) := by
      rw [hsh_eq, hshk_eq]
      have h1 := mul_le_mul_of_nonneg_left (h2s.2.2 hq5) hfac_nn
      have hcoef : 3 * (1 - q) ^ 2 * (1 + q ^ 2) *
          ((1 + q ^ 2 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 3) ^ 2)) =
          3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2)) := by
        have h3 : 1 + q ^ 3 = (1 + q) * (1 - q + q ^ 2) := by ring
        have h4 : 1 + q ^ 2 + q ^ 4 = (1 - q + q ^ 2) * (1 + q + q ^ 2) := by ring
        field_simp [h1q2_ne, h1q3p_ne, h1pq_ne, h1mqq_ne]; rw [h3, h4]; ring
      calc (3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2))) *
              ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, f x ^ 2)
          = (3 * (1 - q) ^ 2 * (1 + q ^ 2) *
              ((1 + q ^ 2 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 3) ^ 2))) *
              ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, f x ^ 2) := by rw [hcoef]
        _ = 3 * (1 - q) ^ 2 * (1 + q ^ 2) * (3 ^ (k + 1) : ℝ)⁻¹ *
              (((1 + q ^ 2 + q ^ 4) / ((1 + q ^ 2) * (1 + q ^ 3) ^ 2)) * ∑ x, f x ^ 2) := by ring
        _ ≤ 3 * (1 - q) ^ 2 * (1 + q ^ 2) * (3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, U x ^ 2 := h1
        _ = 3 * (1 - q) ^ 2 * (1 + q ^ 2) * ((3 ^ (k + 1) : ℝ)⁻¹ * ∑ x, U x ^ 2) := by ring
    have hlb_cc : -(9 * q ^ 2 * (1 - q) / (2 * (1 + q) * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤
        waveletCrossCovP3 v_min p k := by
      have hdiff : (3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2)) -
          3 * (1 - q) / (1 + q)) * shellL2P3 v_min p k ≤
          (4 * q / (3 * (1 + q))) * waveletCrossCovP3 v_min p k := by
        linarith only [hlb_sh, hrec2]
      have hcoef : 3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2)) -
          3 * (1 - q) / (1 + q) =
          (4 * q / (3 * (1 + q))) * (-(9 * q ^ 2 * (1 - q) / (2 * (1 + q) * (1 - q + q ^ 2)))) := by
        field_simp [h1pq_ne, h1mqq_ne]; ring
      rw [hcoef, mul_assoc] at hdiff
      exact le_of_mul_le_mul_left hdiff h4q_pos
    exact ⟨hlb_sh, hlb_cc⟩
  exact ⟨hub_sh, hub_cc, hlb_all, hlb_sharp⟩

/-- **Theorem 3.2 (Universal All-`v_min`, All-`p ∈ (0, 1)` Sharp Two-Sided `shellL2P3` Sandwich &
Rayleigh-Quotient Envelope, Generalizing Wave 27's `(7/9, 9/7)` to ALL `γ : ℝ`)**:
For EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)` (`q = 1 - p`), and EVERY `k ≥ 1`:
1. **Universal Upper Bound (`∀ p ∈ (0, 1)`)**:
   - `shellL2P3 v_min p (k + 1) ≤ (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) * shellL2P3 v_min p k`;
   - `waveletCrossCovP3 v_min p k ≤ (9 * q ^ 2 / (2 * (1 + q + q ^ 2))) * shellL2P3 v_min p k`;
2. **Universal Lower Bound (`∀ p ∈ (0, 1)`)**:
   - `(3 * (1 - q) ^ 2 * (1 + q ^ 4) / (1 + q ^ 4 + q ^ 8)) * shellL2P3 v_min p k ≤ shellL2P3 v_min p (k + 1)`;
3. **Sharp Physical-Regime Lower Bound (`∀ p ∈ (0, 1)` with `q + q ^ 5 ≤ 1`, covering ALL `γ ≥ 0`, i.e., `q ≤ 3/4`!)**:
   - `(3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤ shellL2P3 v_min p (k + 1)`;
   - `-(9 * q ^ 2 * (1 - q) / (2 * (1 + q) * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤ waveletCrossCovP3 v_min p k`;
4. **Exact `γ = 1` (`p = q = 1/2`) Specialization**:
   - `(7 / 9 : ℝ) * shellL2P3 v_min (1 / 2) k ≤ shellL2P3 v_min (1 / 2) (k + 1) ≤ (9 / 7 : ℝ) * shellL2P3 v_min (1 / 2) k`,
   - `-(1 / 2 : ℝ) * shellL2P3 v_min (1 / 2) k ≤ waveletCrossCovP3 v_min (1 / 2) k ≤ (9 / 14 : ℝ) * shellL2P3 v_min (1 / 2) k`. -/
theorem exact_all_vmin_all_p_sharp_two_sided_shellL2_sandwich_and_rayleigh_envelope :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      let q := 1 - p
      shellL2P3 v_min p (k + 1) ≤
        (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) * shellL2P3 v_min p k ∧
      waveletCrossCovP3 v_min p k ≤
        (9 * q ^ 2 / (2 * (1 + q + q ^ 2))) * shellL2P3 v_min p k ∧
      (3 * (1 - q) ^ 2 * (1 + q ^ 4) / (1 + q ^ 4 + q ^ 8)) * shellL2P3 v_min p k ≤
        shellL2P3 v_min p (k + 1) ∧
      (q + q ^ 5 ≤ 1 →
        (3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤
          shellL2P3 v_min p (k + 1) ∧
        -(9 * q ^ 2 * (1 - q) / (2 * (1 + q) * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤
          waveletCrossCovP3 v_min p k)) ∧
    (∀ (v_min k : ℕ), 1 ≤ k →
      (7 / 9 : ℝ) * shellL2P3 v_min (1 / 2) k ≤ shellL2P3 v_min (1 / 2) (k + 1) ∧
      shellL2P3 v_min (1 / 2) (k + 1) ≤ (9 / 7 : ℝ) * shellL2P3 v_min (1 / 2) k ∧
      -(1 / 2 : ℝ) * shellL2P3 v_min (1 / 2) k ≤ waveletCrossCovP3 v_min (1 / 2) k ∧
      waveletCrossCovP3 v_min (1 / 2) k ≤ (9 / 14 : ℝ) * shellL2P3 v_min (1 / 2) k) := by
  refine ⟨all_vmin_all_p_shellL2_sandwich_core, ?_⟩
  intro v_min k hk
  have h := all_vmin_all_p_shellL2_sandwich_core v_min (1 / 2) (by norm_num) (by norm_num) k hk
  dsimp only at h
  have hq5 : (1 - (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ)) ^ 5 ≤ 1 := by norm_num
  have hsh := h.2.2.2 hq5
  have c_ub : 3 * (1 - (1 - (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ)) ^ 2) /
      (1 + (1 - (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ)) ^ 2) = 9 / 7 := by norm_num
  have c_lb : 3 * (1 - (1 - (1 / 2 : ℝ))) ^ 2 * (1 + (1 - (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ)) ^ 2) /
      ((1 + (1 - (1 / 2 : ℝ))) ^ 2 * (1 - (1 - (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ)) ^ 2)) = 7 / 9 := by norm_num
  have c_cc_ub : 9 * (1 - (1 / 2 : ℝ)) ^ 2 / (2 * (1 + (1 - (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ)) ^ 2)) =
      9 / 14 := by norm_num
  have c_cc_lb : -(9 * (1 - (1 / 2 : ℝ)) ^ 2 * (1 - (1 - (1 / 2 : ℝ))) /
      (2 * (1 + (1 - (1 / 2 : ℝ))) * (1 - (1 - (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ)) ^ 2))) = -(1 / 2) := by norm_num
  rw [c_ub] at h; rw [c_cc_ub] at h; rw [c_lb, c_cc_lb] at hsh
  exact ⟨hsh.1, h.1, hsh.2, h.2.1⟩

/-!
## Section 4: Exact `p`-Deformed `(3 p)^N` Spike Transition, `3 p^2` RG Wave, & `q^3` Dead Zone
-/

private lemma mul3Lift_val (N : ℕ) (t : ZMod (3 ^ N)) :
    (mul3Lift N t).val = 3 * t.val := by
  unfold mul3Lift
  have hlt : 3 * t.val < 3 ^ (N + 1) := by have := t.val_lt; rw [pow_succ']; omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma mul3Lift_val_mod3 (N : ℕ) (t : ZMod (3 ^ N)) : (mul3Lift N t).val % 3 = 0 := by
  rw [mul3Lift_val]; omega

private lemma mul3Lift_val_mod9 (N : ℕ) (t : ZMod (3 ^ N)) : (mul3Lift N t).val % 9 = 3 * (t.val % 3) := by
  rw [mul3Lift_val]; omega

private lemma mul3Lift_zero (N : ℕ) : mul3Lift N 0 = 0 := by unfold mul3Lift; simp

private lemma mul3Lift_add (N : ℕ) (a b : ZMod (3 ^ N)) :
    mul3Lift N (a + b) = mul3Lift N a + mul3Lift N b := by
  unfold mul3Lift
  have h1 : (a + b).val = (a.val + b.val) % 3 ^ N := ZMod.val_add a b
  rw [h1, ← Nat.cast_add]
  have hmod : (3 * ((a.val + b.val) % 3 ^ N)) % 3 ^ (N + 1) =
      (3 * a.val + 3 * b.val) % 3 ^ (N + 1) := by
    rw [pow_succ' 3 N, ← Nat.mul_add, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left]
  apply ZMod.val_injective (3 ^ (N + 1))
  rw [ZMod.val_natCast, ZMod.val_natCast, hmod]

private lemma mul3Lift_neg (N : ℕ) (a : ZMod (3 ^ N)) :
    mul3Lift N (-a) = -mul3Lift N a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mul3Lift_add, neg_add_cancel, mul3Lift_zero]

private lemma mul3Lift_nsmul (N m : ℕ) (a : ZMod (3 ^ N)) :
    mul3Lift N ((m : ZMod (3 ^ N)) * a) = (m : ZMod (3 ^ (N + 1))) * mul3Lift N a := by
  induction m with
  | zero => simp [mul3Lift_zero]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, mul3Lift_add, ih, Nat.cast_succ, add_mul, one_mul]

private lemma mul3Lift_natCast (N m : ℕ) :
    mul3Lift N (m : ZMod (3 ^ N)) = ((3 * m : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold mul3Lift
  apply ZMod.val_injective (3 ^ (N + 1))
  rw [ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast, pow_succ' 3 N,
    Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left]

private lemma mul3Lift_inj (N : ℕ) {a b : ZMod (3 ^ N)} (h : mul3Lift N a = mul3Lift N b) : a = b := by
  have hv := congrArg ZMod.val h
  rw [mul3Lift_val, mul3Lift_val] at hv
  exact ZMod.val_injective (3 ^ N) (by omega)

private lemma exists_mul3Lift_of_mod3_zero (N : ℕ) (z : ZMod (3 ^ (N + 1))) (hz : z.val % 3 = 0) :
    ∃ t : ZMod (3 ^ N), mul3Lift N t = z := by
  have hq : z.val / 3 < 3 ^ N := by
    have hlt := z.val_lt; have hp : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
    exact Nat.div_lt_of_lt_mul (by omega)
  refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩
  apply ZMod.val_injective (3 ^ (N + 1))
  rw [mul3Lift_val, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  have hdm := Nat.div_add_mod z.val 3; omega

private lemma branchEmbThree_eq_mul3Lift (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    branchEmbThree v_min N x = (inv2Three (N + 1)) ^ v_min * (mul3Lift N x + 1) := by
  unfold branchEmbThree branchEmbQ mul3Lift inv2Three; push_cast; rfl

private lemma two_mul_branchEmbThree_one (N : ℕ) (x : ZMod (3 ^ N)) :
    2 * branchEmbThree 1 N x = mul3Lift N x + 1 := by
  rw [branchEmbThree_eq_mul3Lift, pow_one, ← mul_assoc, two_mul_inv2Three, one_mul]

private lemma projMod3_branchEmbThree (v_min m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    projMod3 (m + 1) (branchEmbThree v_min (m + 1) x) =
      branchEmbThree v_min m (projMod3 m x) := by
  rw [branchEmbThree_eq_mul3Lift, branchEmbThree_eq_mul3Lift]
  rw [map_mul, map_pow, projMod3_inv2Three, map_add, map_one]
  congr 2
  unfold mul3Lift
  have hpx : projMod3 m x = (x.val : ZMod (3 ^ m)) := by
    unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [hpx, ZMod.val_natCast]
  have hcast : projMod3 (m + 1) ((3 * x.val : ℕ) : ZMod (3 ^ (m + 2))) =
      ((3 * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    unfold projMod3; rw [map_natCast]
  rw [hcast]
  apply ZMod.val_injective (3 ^ (m + 1))
  rw [ZMod.val_natCast, ZMod.val_natCast]
  set v := x.val
  rw [pow_succ' 3 m, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

private lemma hP3_branchEmbThree_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (x : ZMod (3 ^ N)) :
    hP3 v_min p (N + 1) (branchEmbThree v_min N x) =
      (3 * p) * hP3 v_min p N x + (1 - p) * hP3 v_min p (N + 1) (2 * branchEmbThree v_min N x) := by
  have h := syrStepLP3_two_term_eq v_min p hp0 hp1 N (hP3 v_min p N) (branchEmbThree v_min N x)
  have hs := syrSourceQ_branchEmbQ 3 v_min N (by decide) (by decide) p (hP3 v_min p N) x
  unfold branchEmbThree at h ⊢
  rw [hs] at h; push_cast at h
  change hP3 v_min p (N + 1) _ - (1 - p) * hP3 v_min p (N + 1) _ = 3 * p * hP3 v_min p N x at h
  linarith

private lemma deltaYP3_branchEmbThree_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    deltaYP3 v_min p (m + 1) (branchEmbThree v_min (m + 1) x) =
      (3 * p) * deltaYP3 v_min p m x +
      (1 - p) * deltaYP3 v_min p (m + 1) (2 * branchEmbThree v_min (m + 1) x) := by
  have hhi := hP3_branchEmbThree_eq v_min p hp0 hp1 (m + 1) x
  have hlo := hP3_branchEmbThree_eq v_min p hp0 hp1 m (projMod3 m x)
  have hp1' := projMod3_branchEmbThree v_min m x
  have hp2' : projMod3 (m + 1) (2 * branchEmbThree v_min (m + 1) x) =
      2 * branchEmbThree v_min m (projMod3 m x) := by
    rw [map_mul, map_ofNat, hp1']
  unfold deltaYP3; rw [hp1', hp2']; linarith

private lemma hP3_nonneg (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (N : ℕ) (y : ZMod (3 ^ N)), 0 ≤ hP3 v_min p N y := by
  intro N; induction N with
  | zero => intro _; change (0 : ℝ) ≤ 1; norm_num
  | succ N ih =>
    intro y
    change 0 ≤ liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N)) y
    have hres_nn : ∀ z : ZMod (3 ^ N), 0 ≤ resolventP3 (1 - p) N (hP3 v_min p N) z := by
      intro z; unfold resolventP3
      have hden := one_sub_q_sq_pow_pos (1 - p) (by linarith) (by linarith) N
      refine mul_nonneg (le_of_lt (inv_pos.mpr hden)) ?_
      exact Finset.sum_nonneg (fun r _ => mul_nonneg (pow_nonneg (sq_nonneg _) _) (ih _))
    unfold liftEP3
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by linarith) (hres_nn _)
    · exact mul_nonneg (by nlinarith) (hres_nn _)

private lemma branchEmbThree_uFix3 (v_min N : ℕ) :
    branchEmbThree v_min N (uFix3 v_min N) = uFix3 v_min (N + 1) := by
  have hmul : ∀ M : ℕ, ((2 : ZMod (3 ^ M)) ^ v_min - 3) * uFix3 v_min M = 1 := by
    intro M; unfold uFix3
    have h := (isUnit_two_pow_sub_three v_min M).unit.val_inv
    rwa [(isUnit_two_pow_sub_three v_min M).unit_spec] at h
  have hproj : projMod3 N (uFix3 v_min (N + 1)) = uFix3 v_min N := by
    have h1 := congrArg (projMod3 N) (hmul (N + 1))
    rw [map_mul, map_sub, map_pow, map_ofNat, map_ofNat, map_one] at h1
    have h2 : ((2 : ZMod (3 ^ N)) ^ v_min - 3) * projMod3 N (uFix3 v_min (N + 1)) =
        ((2 : ZMod (3 ^ N)) ^ v_min - 3) * uFix3 v_min N := by rw [h1, hmul N]
    exact (isUnit_two_pow_sub_three v_min N).mul_left_cancel h2
  have h3lift : mul3Lift N (uFix3 v_min N) = 3 * uFix3 v_min (N + 1) := by
    rw [← hproj]
    have hp : projMod3 N (uFix3 v_min (N + 1)) =
        ((uFix3 v_min (N + 1)).val : ZMod (3 ^ N)) := by
      unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val (uFix3 v_min (N + 1))]
      rw [map_natCast]
    rw [hp]; unfold mul3Lift
    apply ZMod.val_injective (3 ^ (N + 1))
    have h3u : 3 * uFix3 v_min (N + 1) =
        ((3 * (uFix3 v_min (N + 1)).val : ℕ) : ZMod (3 ^ (N + 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (uFix3 v_min (N + 1))]
      push_cast; rfl
    rw [h3u, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast]
    set v := (uFix3 v_min (N + 1)).val
    rw [pow_succ' 3 N, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left]
  have hu2v : IsUnit ((2 : ZMod (3 ^ (N + 1))) ^ v_min) := (isUnit_two_zmod3 (N + 1)).pow v_min
  apply hu2v.mul_left_cancel
  rw [branchEmbThree_eq_mul3Lift, ← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul,
    h3lift]
  have h := hmul (N + 1)
  linear_combination -h

private lemma neg_nat_add_mod3 (N c : ℕ) (hN : 1 ≤ N) (z : ZMod (3 ^ N)) :
    ((-(c : ZMod (3 ^ N)) + z).val) % 3 = ((3 - c % 3) + z.val % 3) % 3 := by
  have hneg : ((-(c : ZMod (3 ^ N))).val) % 3 = (3 - c % 3) % 3 := by
    have h0 : (((-(c : ZMod (3 ^ N))).val + c : ℕ) : ZMod (3 ^ N)) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, neg_add_cancel]
    have hv := congrArg (fun u : ZMod (3 ^ N) => u.val % 3) h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at hv
    omega
  have heq : -(c : ZMod (3 ^ N)) + z =
      (((-(c : ZMod (3 ^ N))).val + z.val : ℕ) : ZMod (3 ^ N)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), Nat.add_mod, hneg]
  omega

private lemma two_mul_rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    2 * rgMap3 k w = -1 + mul3Lift (k + 1) (w + inv2Three (k + 1)) := by
  unfold rgMap3
  have h2a := two_mul_inv2Three (k + 2)
  have h2b := mul3Lift_nsmul (k + 1) 2 (inv2Three (k + 1) * (w + inv2Three (k + 1)))
  simp only [Nat.cast_ofNat] at h2b
  rw [mul_add, ← h2b, ← mul_assoc, two_mul_inv2Three, one_mul]
  linear_combination -h2a

private lemma t4Map3_rgMap3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    t4Map3 (k + 2) (rgMap3 k w) = -1 + 2 * mul3Lift (k + 1) (w + inv2Three (k + 1)) := by
  unfold t4Map3
  have h := two_mul_rgMap3 k w
  calc (4 : ZMod (3 ^ (k + 2))) * rgMap3 k w + 1
      = 2 * (2 * rgMap3 k w) + 1 := by ring
    _ = 2 * (-1 + mul3Lift (k + 1) (w + inv2Three (k + 1))) + 1 := by rw [h]
    _ = -1 + 2 * mul3Lift (k + 1) (w + inv2Three (k + 1)) := by ring

private lemma rgMap3_mod3 (k : ℕ) (w : ZMod (3 ^ (k + 1))) : (rgMap3 k w).val % 3 = 1 := by
  have h2w : (2 * rgMap3 k w).val % 3 = 2 := by
    rw [two_mul_rgMap3]
    have h := neg_nat_add_mod3 (k + 2) 1 (by omega) (mul3Lift (k + 1) (w + inv2Three (k + 1)))
    rw [Nat.cast_one, mul3Lift_val_mod3] at h; exact h
  have hv := val_mod3_two_pow_mul (k + 1) 1 (rgMap3 k w)
  simp only [pow_one] at hv; rw [h2w] at hv; omega

private lemma div_three_pow_mul_two_iff (N d : ℕ) (hd : d ≤ N) (z : ZMod (3 ^ N)) :
    3 ^ d ∣ (2 * z).val ↔ 3 ^ d ∣ z.val := by
  have heq : (2 : ZMod (3 ^ N)) * z = ((2 * z.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.dvd_mod_iff (Nat.pow_dvd_pow 3 hd)]
  exact ((by decide : Nat.Coprime 3 2).pow_left d).dvd_mul_left

private lemma four_mul_w_add_two_eq (N : ℕ) (w : ZMod (3 ^ N)) :
    (4 : ZMod (3 ^ N)) * w + 2 = 4 * (w + inv2Three N) := by
  have h := two_mul_inv2Three N; linear_combination -2 * h

private lemma two_mul_four_rgMap3_add_two (k : ℕ) (w : ZMod (3 ^ (k + 1))) :
    2 * ((4 : ZMod (3 ^ (k + 2))) * rgMap3 k w + 2) =
      mul3Lift (k + 1) ((4 : ZMod (3 ^ (k + 1))) * w + 2) := by
  have h1 : (4 : ZMod (3 ^ (k + 2))) * rgMap3 k w + 2 =
      2 * mul3Lift (k + 1) (w + inv2Three (k + 1)) := by
    have h := two_mul_rgMap3 k w
    calc (4 : ZMod (3 ^ (k + 2))) * rgMap3 k w + 2
        = 2 * (2 * rgMap3 k w) + 2 := by ring
      _ = 2 * (-1 + mul3Lift (k + 1) (w + inv2Three (k + 1))) + 2 := by rw [h]
      _ = 2 * mul3Lift (k + 1) (w + inv2Three (k + 1)) := by ring
  rw [h1, ← mul_assoc]
  have h4 := mul3Lift_nsmul (k + 1) 4 (w + inv2Three (k + 1))
  simp only [Nat.cast_ofNat] at h4
  rw [show (2 : ZMod (3 ^ (k + 2))) * 2 = 4 by norm_num, ← h4, ← four_mul_w_add_two_eq]

private lemma rgMap3_inj (k : ℕ) {w1 w2 : ZMod (3 ^ (k + 1))}
    (h : rgMap3 k w1 = rgMap3 k w2) : w1 = w2 := by
  unfold rgMap3 at h
  have h1 := add_left_cancel h
  have h2 := mul3Lift_inj (k + 1) h1
  have h3 : (2 : ZMod (3 ^ (k + 1))) * (inv2Three (k + 1) * (w1 + inv2Three (k + 1))) =
      2 * (inv2Three (k + 1) * (w2 + inv2Three (k + 1))) := congrArg (2 * ·) h2
  rw [← mul_assoc, ← mul_assoc, two_mul_inv2Three, one_mul, one_mul] at h3
  exact add_right_cancel h3

private lemma rgMap3_image_wstarShell3 (k v : ℕ) (hv1 : 1 ≤ v) (hvk : v ≤ k) :
    (wstarShell3 k v).image (rgMap3 k) = wstarShell3 (k + 1) (v + 1) := by
  have hiff : ∀ w : ZMod (3 ^ (k + 1)), rgMap3 k w ∈ wstarShell3 (k + 1) (v + 1) ↔ w ∈ wstarShell3 k v := by
    intro w
    have hdvd_shift : ∀ d : ℕ, d ≤ k + 1 →
        (3 ^ (d + 1) ∣ (4 * rgMap3 k w + 2).val ↔ 3 ^ d ∣ (4 * w + 2).val) := by
      intro d hd
      rw [← div_three_pow_mul_two_iff (k + 2) (d + 1) (by omega), two_mul_four_rgMap3_add_two,
        mul3Lift_val, pow_succ' 3 d]
      exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)
    simp only [wstarShell3, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hdvd_shift v (by omega), hdvd_shift (v + 1) (by omega)]
  ext w'
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact (hiff w).mpr hw
  · intro hw'
    have hdvd_v1 : 3 ^ (v + 1) ∣ (4 * w' + 2).val := (Finset.mem_filter.mp hw').2.1
    have hdvd3 : 3 ^ 1 ∣ (4 * w' + 2).val := dvd_trans (Nat.pow_dvd_pow 3 (by omega)) hdvd_v1
    have h4eq : (4 : ZMod (3 ^ (k + 2))) * w' + 2 = 2 * (2 * (w' + inv2Three (k + 2))) := by
      rw [four_mul_w_add_two_eq]; ring
    rw [h4eq, div_three_pow_mul_two_iff (k + 2) 1 (by omega),
      div_three_pow_mul_two_iff (k + 2) 1 (by omega), pow_one] at hdvd3
    rcases exists_mul3Lift_of_mod3_zero (k + 1) (w' + inv2Three (k + 2))
      (Nat.mod_eq_zero_of_dvd hdvd3) with ⟨t, ht⟩
    set w : ZMod (3 ^ (k + 1)) := -inv2Three (k + 1) + 2 * t
    have hrg : rgMap3 k w = w' := by
      unfold rgMap3
      have hts : inv2Three (k + 1) * (w + inv2Three (k + 1)) = t := by
        dsimp only [w]; have h2 := inv2Three_mul_two (k + 1); linear_combination t * h2
      rw [hts, ht]; ring
    refine ⟨w, (hiff w).mp (by rwa [hrg]), hrg⟩

private lemma wstarShell3_mod3_one (k v : ℕ) (hv1 : 1 ≤ v) (w : ZMod (3 ^ (k + 1)))
    (hw : w ∈ wstarShell3 k v) : w.val % 3 = 1 := by
  have hd : 3 ^ 1 ∣ (4 * w + 2).val := dvd_trans (Nat.pow_dvd_pow 3 hv1) (Finset.mem_filter.mp hw).2.1
  have h0 : (4 * w + 2).val % 3 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hd)
  have hcast : (4 : ZMod (3 ^ (k + 1))) * w + 2 = ((4 * w.val + 2 : ℕ) : ZMod (3 ^ (k + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val w]
    push_cast; rfl
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero k))] at h0
  omega

/-- **Theorem 4.1 (Exact `p`-Deformed `(3 p)^N` Spike Transition at `γ = 1 - log_3 2`,
Exact `(3 p^2)` RG Traveling-Wave Recurrence, Universal `deltaXP3` Identity, & `q^3` Dead-Zone Collapse)**:
1. **Unconditional Nonnegativity & `(3 p)^N` Spike Lower Bound (`∀ v_min, p ∈ (0, 1), N`)**:
   - `∀ y, 0 ≤ hP3 v_min p N y`;
   - `hP3 v_min p (N + 1) (uFix3 v_min (N + 1)) = (3 * p) * hP3 v_min p N (uFix3 v_min N) + (1 - p) * hP3 v_min p (N + 1) (2 * uFix3 v_min (N + 1))`;
   - `(3 * p) ^ N ≤ hP3 v_min p N (uFix3 v_min N)`;
   - Exact spike-divergence threshold: `1 < 3 * pWeightQ 3 γ ↔ 1 - Real.log 2 / Real.log 3 < γ`
     (exponential `L^∞` spike blowup coexisting with `ρ_2(γ) < 1` on `(1 - log_3 2, 1)`!);
2. **Exact `p`-Deformed `TRUE` Local Wavelet RG Law, Universal `deltaXP3`, & `(3 p^2)` Traveling Wave (`∀ p ∈ (0, 1)`)**:
   - `∀ k t, deltaYP3 1 p (k + 1) (-1 + mul3Lift (k + 1) t) = (3 * p) * deltaYP3 1 p k (-1 + 2 * t) + (1 - p) * deltaYP3 1 p (k + 1) (-2 + 2 * mul3Lift (k + 1) t)`;
   - `∀ k ≥ 1, ∀ w, deltaXP3 1 p k w = (1 - p) * deltaYP3 1 p (k + 1) (t4Map3 (k + 2) (rgMap3 k w))`;
   - `∀ k v, 1 ≤ v → v ≤ k → shellAutoCorrP3 p (k + 1) (v + 1) = (3 * p ^ 2) * shellAutoCorrP3 p k v + rgShellDefectP3 p k v`;
3. **Exact `p`-Deformed `q^3 = (1 - p)^3` Triple-Doubling Dead-Zone Collapse (`∀ p ∈ (0, 1), k ≥ 2`)**:
   For EVERY `w : ZMod (3 ^ (k + 1))` with `w.val % 9 = 7`:
   `deltaYP3 1 p k w = (1 - p) ^ 3 * deltaYP3 1 p k (8 * w)`! -/
theorem exact_p_deformed_spike_transition_rg_wave_and_q_cubed_dead_zone :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ),
      (∀ y : ZMod (3 ^ N), 0 ≤ hP3 v_min p N y) ∧
      hP3 v_min p (N + 1) (uFix3 v_min (N + 1)) =
        (3 * p) * hP3 v_min p N (uFix3 v_min N) +
        (1 - p) * hP3 v_min p (N + 1) (2 * uFix3 v_min (N + 1)) ∧
      (3 * p) ^ N ≤ hP3 v_min p N (uFix3 v_min N)) ∧
    (∀ γ : ℝ, 1 < 3 * pWeightQ 3 γ ↔ 1 - Real.log 2 / Real.log 3 < γ) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      (∀ (k : ℕ) (t : ZMod (3 ^ (k + 1))),
        deltaYP3 1 p (k + 1) (-1 + mul3Lift (k + 1) t) =
          (3 * p) * deltaYP3 1 p k (-1 + 2 * t) +
          (1 - p) * deltaYP3 1 p (k + 1) (-2 + 2 * mul3Lift (k + 1) t)) ∧
      (∀ (k : ℕ), 1 ≤ k → ∀ w : ZMod (3 ^ (k + 1)),
        deltaXP3 1 p k w = (1 - p) * deltaYP3 1 p (k + 1) (t4Map3 (k + 2) (rgMap3 k w))) ∧
      (∀ (k v : ℕ), 1 ≤ v → v ≤ k →
        shellAutoCorrP3 p (k + 1) (v + 1) =
          (3 * p ^ 2) * shellAutoCorrP3 p k v + rgShellDefectP3 p k v)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 7 →
      deltaYP3 1 p k w = (1 - p) ^ 3 * deltaYP3 1 p k (8 * w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v_min p hp0 hp1 N
    have hrec : ∀ M : ℕ, hP3 v_min p (M + 1) (uFix3 v_min (M + 1)) =
        (3 * p) * hP3 v_min p M (uFix3 v_min M) +
        (1 - p) * hP3 v_min p (M + 1) (2 * uFix3 v_min (M + 1)) := by
      intro M
      have h := hP3_branchEmbThree_eq v_min p hp0 hp1 M (uFix3 v_min M)
      rwa [branchEmbThree_uFix3 v_min M] at h
    have hlb : ∀ M : ℕ, (3 * p) ^ M ≤ hP3 v_min p M (uFix3 v_min M) := by
      intro M; induction M with
      | zero => change (3 * p) ^ 0 ≤ 1; norm_num
      | succ M ih =>
        rw [hrec M, pow_succ']
        have hnn := hP3_nonneg v_min p hp0 hp1 (M + 1) (2 * uFix3 v_min (M + 1))
        have hstep : (3 * p) * (3 * p) ^ M ≤ (3 * p) * hP3 v_min p M (uFix3 v_min M) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        nlinarith
    exact ⟨hP3_nonneg v_min p hp0 hp1 N, hrec N, hlb N⟩
  · intro γ
    have hp := (universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 3 (by decide) γ).2.2.1
    rw [hp, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos (by norm_num) _
    have hden_pos : (0 : ℝ) < 1 + (3 : ℝ) ^ (1 - γ) := by linarith
    rw [← div_eq_mul_inv, one_lt_div hden_pos]
    have h1 : 1 + (3 : ℝ) ^ (1 - γ) < 3 ↔ (3 : ℝ) ^ (1 - γ) < 2 := by
      constructor <;> intro h <;> linarith
    rw [h1]
    have h2 : (3 : ℝ) ^ (1 - γ) < 2 ↔ Real.log ((3 : ℝ) ^ (1 - γ)) < Real.log 2 :=
      (Real.log_lt_log_iff h3_pos (by norm_num)).symm
    rw [h2, Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    constructor
    · intro h
      have hdiv : 1 - γ < Real.log 2 / Real.log 3 := (lt_div_iff₀ hlog3).mpr h
      linarith
    · intro h
      have hdiv : 1 - γ < Real.log 2 / Real.log 3 := by linarith
      exact (lt_div_iff₀ hlog3).mp hdiv
  · intro p hp0 hp1
    have hloc : ∀ (k : ℕ) (t : ZMod (3 ^ (k + 1))),
        deltaYP3 1 p (k + 1) (-1 + mul3Lift (k + 1) t) =
          (3 * p) * deltaYP3 1 p k (-1 + 2 * t) +
          (1 - p) * deltaYP3 1 p (k + 1) (-2 + 2 * mul3Lift (k + 1) t) := by
      intro k t
      have hb : branchEmbThree 1 (k + 1) (-1 + 2 * t) = -1 + mul3Lift (k + 1) t := by
        apply (isUnit_two_zmod3 (k + 2)).mul_left_cancel
        rw [two_mul_branchEmbThree_one, mul3Lift_add, mul3Lift_neg,
          show (1 : ZMod (3 ^ (k + 1))) = ((1 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
          mul3Lift_natCast, show (2 : ZMod (3 ^ (k + 1))) = ((2 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
          mul3Lift_nsmul]
        norm_num; ring
      have h := deltaYP3_branchEmbThree_eq 1 p hp0 hp1 k (-1 + 2 * t)
      rw [hb, show (2 : ZMod (3 ^ (k + 2))) * (-1 + mul3Lift (k + 1) t) =
        -2 + 2 * mul3Lift (k + 1) t by ring] at h
      exact h
    have hdx : ∀ (k : ℕ), 1 ≤ k → ∀ w : ZMod (3 ^ (k + 1)),
        deltaXP3 1 p k w = (1 - p) * deltaYP3 1 p (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) := by
      intro k hk w
      have h2eq : 2 * (2 * branchEmbThree 1 (k + 1) w) = t4Map3 (k + 2) (rgMap3 k w) := by
        rw [two_mul_branchEmbThree_one, t4Map3_rgMap3, mul3Lift_add, mul_add, mul_add]
        have hm2 : (2 : ZMod (3 ^ (k + 2))) * mul3Lift (k + 1) (inv2Three (k + 1)) = 3 := by
          have h := mul3Lift_nsmul (k + 1) 2 (inv2Three (k + 1))
          simp only [Nat.cast_ofNat] at h
          rw [← h, two_mul_inv2Three,
            show (1 : ZMod (3 ^ (k + 1))) = ((1 : ℕ) : ZMod (3 ^ (k + 1))) by norm_num,
            mul3Lift_natCast]; norm_num
        rw [hm2]; ring
      have hmod1 : (2 * branchEmbThree 1 (k + 1) w).val % 3 = 1 := by
        rw [two_mul_branchEmbThree_one]
        have hcast : mul3Lift (k + 1) w + 1 = ((3 * w.val + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
          unfold mul3Lift; push_cast; rfl
        rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero (k + 1)))]; omega
      have hin : (2 ^ 1 * (2 * branchEmbThree 1 (k + 1) w).val) % 3 ≠ 1 := by
        rw [pow_one, Nat.mul_mod, hmod1]; decide
      have hh := deltaYP3_inactive_eq_q_mul 1 p hp0 hp1 (k + 1) (by omega)
        (2 * branchEmbThree 1 (k + 1) w) hin
      rw [h2eq] at hh; exact hh
    refine ⟨hloc, hdx, ?_⟩
    intro k v hv1 hvk
    have hk : 1 ≤ k := le_trans hv1 hvk
    unfold shellAutoCorrP3 rgShellDefectP3
    rw [← rgMap3_image_wstarShell3 k v hv1 hvk, Finset.sum_image (fun a _ b _ h => rgMap3_inj k h)]
    have hpt : ∀ w ∈ wstarShell3 k v,
        deltaYP3 1 p (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) * deltaYP3 1 p (k + 1) (rgMap3 k w) =
          (9 * p ^ 2) * (deltaYP3 1 p k (t4Map3 (k + 1) w) * deltaYP3 1 p k w) +
          ((3 * p * (1 - p)) * deltaYP3 1 p k w *
              deltaYP3 1 p (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) +
           (3 * p * (1 - p) ^ 2) * deltaYP3 1 p k (t4Map3 (k + 1) w) *
              deltaYP3 1 p (k + 1) (4 * rgMap3 k w) +
           ((1 - p) ^ 3) * deltaYP3 1 p (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) *
              deltaYP3 1 p (k + 1) (4 * rgMap3 k w)) := by
      intro w hw
      have hw1 : w.val % 3 = 1 := wstarShell3_mod3_one k v hv1 w hw
      set s := w + inv2Three (k + 1)
      have h2w : (2 : ZMod (3 ^ (k + 1))) * w = -1 + 2 * s := by
        dsimp only [s]; have h := two_mul_inv2Three (k + 1); linear_combination -h
      have ht4w : t4Map3 (k + 1) w = -1 + 2 * (2 * s) := by
        unfold t4Map3; dsimp only [s]; have h := two_mul_inv2Three (k + 1); linear_combination -2 * h
      have hrg1 : deltaYP3 1 p (k + 1) (rgMap3 k w) =
          (3 * p) * deltaYP3 1 p k w + (1 - p) ^ 2 * deltaYP3 1 p (k + 1) (4 * rgMap3 k w) := by
        have hl := hloc k s
        have h4eq : -2 + 2 * mul3Lift (k + 1) s = 4 * rgMap3 k w := by
          have h := two_mul_rgMap3 k w; dsimp only [s]
          calc (-2 : ZMod (3 ^ (k + 2))) + 2 * mul3Lift (k + 1) (w + inv2Three (k + 1))
              = 2 * (-1 + mul3Lift (k + 1) (w + inv2Three (k + 1))) := by ring
            _ = 2 * (2 * rgMap3 k w) := by rw [← h]
            _ = 4 * rgMap3 k w := by ring
        rw [← two_mul_rgMap3 k w, ← h2w, h4eq] at hl
        have hin_hi : (2 ^ 1 * (rgMap3 k w).val) % 3 ≠ 1 := by
          rw [pow_one, Nat.mul_mod, rgMap3_mod3 k w]; decide
        have hin_lo : (2 ^ 1 * w.val) % 3 ≠ 1 := by rw [pow_one, Nat.mul_mod, hw1]; decide
        have hh_hi := deltaYP3_inactive_eq_q_mul 1 p hp0 hp1 (k + 1) (by omega) (rgMap3 k w) hin_hi
        have hh_lo := deltaYP3_inactive_eq_q_mul 1 p hp0 hp1 k hk w hin_lo
        rw [hh_hi, hh_lo]
        linear_combination (1 - p) * hl
      have hrg2 : deltaYP3 1 p (k + 1) (t4Map3 (k + 2) (rgMap3 k w)) =
          (3 * p) * deltaYP3 1 p k (t4Map3 (k + 1) w) +
          (1 - p) * deltaYP3 1 p (k + 1) (2 * t4Map3 (k + 2) (rgMap3 k w)) := by
        have hl := hloc k (2 * s)
        have hm2 : mul3Lift (k + 1) (2 * s) = 2 * mul3Lift (k + 1) s := by
          have h := mul3Lift_nsmul (k + 1) 2 s; simp only [Nat.cast_ofNat] at h; exact h
        rw [hm2] at hl
        have h2t4 : -2 + 2 * (2 * mul3Lift (k + 1) s) = 2 * t4Map3 (k + 2) (rgMap3 k w) := by
          rw [t4Map3_rgMap3]; dsimp only [s]; ring
        rw [← t4Map3_rgMap3 k w, ← ht4w, h2t4] at hl; exact hl
      rw [hrg1, hrg2]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    congr 1
    have h3ne : (3 ^ k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      pow_succ' (3 : ℝ) k]
    field_simp [h3ne]; ring
  · intro p hp0 hp1 k hk w hw7
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hd9 : 9 ∣ 3 ^ (m + 2) := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
    have hw2_mod9 : (w + 2).val % 9 = 0 := by
      have hcast : w + 2 = ((w.val + 2 : ℕ) : ZMod (3 ^ (m + 2))) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val w]
        push_cast; rfl
      rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd9]; omega
    rcases exists_mul3Lift_of_mod3_zero (m + 1) (w + 2) (by omega) with ⟨t, ht⟩
    have ht0 : t.val % 3 = 0 := by
      have hm9 := mul3Lift_val_mod9 (m + 1) t; rw [ht, hw2_mod9] at hm9; omega
    have hw_eq : w = -2 + mul3Lift (m + 1) t := by linear_combination -ht
    rw [hw_eq]
    have hm1 : ((-2 : ZMod (3 ^ (m + 2))) + mul3Lift (m + 1) t).val % 3 = 1 := by
      have h := neg_nat_add_mod3 (m + 2) 2 (by omega) (mul3Lift (m + 1) t)
      rw [Nat.cast_ofNat, mul3Lift_val_mod3] at h; exact h
    have hin1 : (2 ^ 1 * ((-2 : ZMod (3 ^ (m + 2))) + mul3Lift (m + 1) t).val) % 3 ≠ 1 := by
      rw [pow_one, Nat.mul_mod, hm1]; decide
    have h1 := deltaYP3_inactive_eq_q_mul 1 p hp0 hp1 (m + 1) (by omega) (-2 + mul3Lift (m + 1) t) hin1
    have hb : branchEmbThree 1 (m + 1) (-3 + 4 * t) = 2 * (-2 + mul3Lift (m + 1) t) := by
      apply (isUnit_two_zmod3 (m + 2)).mul_left_cancel
      rw [two_mul_branchEmbThree_one, mul3Lift_add, mul3Lift_neg,
        show (3 : ZMod (3 ^ (m + 1))) = ((3 : ℕ) : ZMod (3 ^ (m + 1))) by norm_num,
        mul3Lift_natCast, show (4 : ZMod (3 ^ (m + 1))) = ((4 : ℕ) : ZMod (3 ^ (m + 1))) by norm_num,
        mul3Lift_nsmul]
      norm_num; ring
    have hact := deltaYP3_branchEmbThree_eq 1 p hp0 hp1 m (-3 + 4 * t)
    have h4t_mod : ((4 : ZMod (3 ^ (m + 1))) * t).val % 3 = 0 := by
      have h := val_mod3_two_pow_mul m 2 t
      rw [show (2 : ZMod (3 ^ (m + 1))) ^ 2 = 4 by norm_num] at h
      rw [h, Nat.mul_mod, ht0]; decide
    have hneg3_mod : ((-3 : ZMod (3 ^ (m + 1))) + 4 * t).val % 3 = 0 := by
      have h := neg_nat_add_mod3 (m + 1) 3 (by omega) (4 * t)
      rw [Nat.cast_ofNat, h4t_mod] at h; exact h
    rw [hb, deltaYP3_zero_on_mul3 1 p m (by omega) (-3 + 4 * t) hneg3_mod, mul_zero, zero_add] at hact
    have h4eq : 2 * (2 * ((-2 : ZMod (3 ^ (m + 2))) + mul3Lift (m + 1) t)) =
        -8 + mul3Lift (m + 1) (4 * t) := by
      have hm4 := mul3Lift_nsmul (m + 1) 4 t; simp only [Nat.cast_ofNat] at hm4
      rw [hm4]; ring
    have hm8 : (2 * (2 * ((-2 : ZMod (3 ^ (m + 2))) + mul3Lift (m + 1) t))).val % 3 = 1 := by
      rw [h4eq]
      have h := neg_nat_add_mod3 (m + 2) 8 (by omega) (mul3Lift (m + 1) (4 * t))
      rw [Nat.cast_ofNat, mul3Lift_val_mod3] at h; exact h
    have hin2 : (2 ^ 1 * (2 * (2 * ((-2 : ZMod (3 ^ (m + 2))) + mul3Lift (m + 1) t))).val) % 3 ≠ 1 := by
      rw [pow_one, Nat.mul_mod, hm8]; decide
    have h2 := deltaYP3_inactive_eq_q_mul 1 p hp0 hp1 (m + 1) (by omega)
      (2 * (2 * (-2 + mul3Lift (m + 1) t))) hin2
    have h8eq : 2 * (2 * (2 * ((-2 : ZMod (3 ^ (m + 2))) + mul3Lift (m + 1) t))) =
        8 * (-2 + mul3Lift (m + 1) t) := by ring
    rw [h8eq] at h2
    rw [h1, hact, h2]; ring

/-!
## Section 5: Unified Phase 25 Pillar 1 Wave 29 Master Capstone
-/

/-- **Master Theorem (Phase 25 Pillar 1 Wave 29 Capstone)**:
Unifies ALL FOUR Wave 29 pure Wall-1 ↔ Pillar-3 breakthroughs into one self-contained theorem:
1. `[LY3]` Universal all-odd-`q` wavelet-`L^2` phase-transition law `ρ_2^{(q)}(γ) = q / (1 + 2 q^{1 - γ}) < 1 ↔ γ < γ_crit^{(q)}`
   (unifying `q = 3` [`γ_crit = 1`, Tao Wall-1 criticality], `q = 5` [`5/9 < γ_crit < 4/7`, `5x + 1` falsification], & `q = 7`);
2. `[MA1]` Exact `p`-deformed `3`-adic martingale tower, Pythagorean ANOVA, level-`1` Perron fixed point
   `perronZP3 p 1 = [2(1-p)/(2-p), 2/(2-p)]`, all-`γ` Perron eigenvalue equation, & zero-error `γ = 1`
   reconciliation `perronZP3 (1/2) L = (2/3) syrDensR3 1 L` & `(3/2) unitShellL2P3 (1/2) k = shellL2P3 1 (1/2) k`;
3. Exact `p`-deformed `T_4`-resolvent `L^2` energy law (`shellL2P3 (k+1) = (3p/(2-p)) shellL2P3 k + (4(1-p)/(3(2-p))) waveletCrossCovP3 k`),
   geometric `L^2` finiteness, & universal all-`v_min` all-`p` sharp two-sided `shellL2` sandwich generalizing Wave 27's `(7/9, 9/7)` to ALL `γ : ℝ`;
4. Exact `p`-deformed `(3 p)^N` spike transition at `γ = 1 - log_3 2`, `(3 p^2)` RG traveling-wave law, & `q^3` dead-zone collapse! -/
theorem wall_one_wave29_p_deformed_all_q_phase_law_perron_reconciliation_and_sandwich_master :
    -- (1) [LY3] Universal all-odd-q phase transition law (q = 3, 5, 7 + 5x + 1 falsification)
    ((∀ (q : ℕ), 3 ≤ q → ∀ γ : ℝ,
        rho2Q q γ = (q : ℝ) / (1 + 2 * (q : ℝ) ^ (1 - γ)) ∧
        (rho2Q q γ < 1 ↔ γ < gammaCritQ q)) ∧
     (gammaCritQ 3 = 1 ∧ rho2Q 3 1 = 1 ∧ pWeightQ 3 1 = 1 / 2) ∧
     (rho2Q 5 (45 / 100) < 1 ∧ 1 < rho2Q 5 (60 / 100))) ∧
    -- (2) [MA1] Exact p-deformed martingale, level-1 Perron fixed point, & zero-error z_L(1) = (2/3) h_L reconciliation
    ((∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ N : ℕ,
        (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), hP3 v_min p N x ^ 2 =
          1 + ∑ k ∈ Finset.range N, shellL2P3 v_min p k) ∧
     (∀ (p : ℝ), 0 < p → p < 1 →
        perronZP3 p 1 1 = 2 * (1 - p) / (2 - p) ∧ perronZP3 p 1 2 = 2 / (2 - p)) ∧
     (∀ L u, perronZP3 (1 / 2) L u = (2 / 3 : ℝ) * syrDensR3 1 L u) ∧
     (∀ k : ℕ, 1 ≤ k → (3 / 2 : ℝ) * unitShellL2P3 (1 / 2) k = shellL2P3 1 (1 / 2) k)) ∧
    -- (3) Exact p-deformed wavelet-L^2 recurrence & all-v_min all-p sharp two-sided sandwich
    ((∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ k : ℕ, 1 ≤ k →
        let q := 1 - p
        shellL2P3 v_min p (k + 1) =
          (3 * p / (2 - p)) * shellL2P3 v_min p k +
          (4 * q / (3 * (2 - p))) * waveletCrossCovP3 v_min p k ∧
        shellL2P3 v_min p (k + 1) ≤ (3 * (1 - q + q ^ 2) / (1 + q + q ^ 2)) * shellL2P3 v_min p k ∧
        (q + q ^ 5 ≤ 1 →
          (3 * (1 - q) ^ 2 * (1 + q + q ^ 2) / ((1 + q) ^ 2 * (1 - q + q ^ 2))) * shellL2P3 v_min p k ≤
            shellL2P3 v_min p (k + 1))) ∧
     (∀ (p : ℝ), 0 < p → p < 1 → ∀ k : ℕ, 1 ≤ k →
        unitShellL2P3 p (k + 1) =
          (3 * p / (2 - p)) * unitShellL2P3 p k +
          (2 * (1 - p) / (2 - p)) * unitActCrossCovP3 p k)) ∧
    -- (4) Exact p-deformed (3 p)^N spike transition, (3 p^2) RG wave, & q^3 dead-zone collapse
    ((∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ N : ℕ,
        (3 * p) ^ N ≤ hP3 v_min p N (uFix3 v_min N)) ∧
     (∀ γ : ℝ, 1 < 3 * pWeightQ 3 γ ↔ 1 - Real.log 2 / Real.log 3 < γ) ∧
     (∀ (p : ℝ), 0 < p → p < 1 → ∀ (k v : ℕ), 1 ≤ v → v ≤ k →
        shellAutoCorrP3 p (k + 1) (v + 1) = (3 * p ^ 2) * shellAutoCorrP3 p k v + rgShellDefectP3 p k v) ∧
     (∀ (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 2 ≤ k → ∀ w : ZMod (3 ^ (k + 1)), w.val % 9 = 7 →
        deltaYP3 1 p k w = (1 - p) ^ 3 * deltaYP3 1 p k (8 * w))) := by
  have h1 := universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law
  have h2 := exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation
  have h3 := exact_p_deformed_t4_resolvent_l2_energy_and_stratum_law
  have h4 := exact_all_vmin_all_p_sharp_two_sided_shellL2_sandwich_and_rayleigh_envelope
  have h5 := exact_p_deformed_spike_transition_rg_wave_and_q_cubed_dead_zone
  exact ⟨⟨fun q hq γ => ⟨(h1.2.1 q hq γ).2.2.2.1, (h1.2.1 q hq γ).2.2.2.2⟩,
          ⟨h1.2.2.1.1, h1.2.2.1.2.2.1, h1.2.2.1.2.2.2⟩,
          ⟨h1.2.2.2.1.2.2.1, h1.2.2.2.1.2.2.2⟩⟩,
    ⟨fun v_min p hp0 hp1 N => (h2.2.1 v_min p hp0 hp1 N).2.2,
     fun p hp0 hp1 => ⟨(h2.2.2.1 p hp0 hp1).1, (h2.2.2.1 p hp0 hp1).2.1⟩,
     h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩,
    ⟨fun v_min p hp0 hp1 k hk =>
      ⟨(h3.2.2.1 v_min p hp0 hp1 k hk).2,
       (h4.1 v_min p hp0 hp1 k hk).1,
       fun hq5 => ((h4.1 v_min p hp0 hp1 k hk).2.2.2 hq5).1⟩,
     h3.2.2.2.1⟩,
    ⟨fun v_min p hp0 hp1 N => (h5.1 v_min p hp0 hp1 N).2.2,
     h5.2.1, fun p hp0 hp1 => (h5.2.2.1 p hp0 hp1).2.2, h5.2.2.2⟩⟩

end WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich

end
