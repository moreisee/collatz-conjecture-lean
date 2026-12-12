module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
# Phase 25 Pillar 1 Milestone Wave 31: Exact All-`v_min` All-`p` `L log L(ℤ_3)` Entropy Bridge &
# `L^s` Phase Transition (`[MF1]`), Exact `3`-Jump Defect Sharp Limit for Formal Barrier `#51` (`[ME1]`),
# Unified All-`L^s` (`s ∈ (1, ∞]`) Formal Barrier `#52` (`[MG3]`), & Exact Bulk `u ≡ 7 (mod 9)`
# `(4w, 2w)` Doubling-Resonance Separation of `SHIFT` vs `TRUE` / `V ≥ 2` (`[MG1]`)

100% pure deep Wall-1 spectral, entropic, and `3`-adic operator theory (ZERO `ℂ`, ZERO measure-theoretic
imports, ZERO `Collatz/` deps, ZERO finite tables, targeted non-deprecated pure Mathlib):

1. **Section 1 (`[MF1]` Exact All-`v_min`, All-`p ∈ (0, 1)` `L log L(ℤ_3)` Entropy Bridge, `fwdKL3`
   Telescoping, `L log L ≤ log(L^2) ≤ χ^2` Bloch-to-Entropy Knockout, & `L^s` Integrability Transition)**:
   - Exact universal bridge `shannonHZ3 v_min p L = shannonHU3 v_min p L + Real.log (3 / 2)` for
     ALL `v_min : ℕ` (`SHIFT`, `TRUE`, `V ≥ 2`, ...), ALL `p ∈ (0, 1)` (`∀ γ : ℝ`), and ALL `L ≥ 1`;
   - Exact level-1 closed form (`shannonHZ3 v_min (1/2) 1 = (2/3) log 2`,
     `shannonHU3 v_min (1/2) 1 = (5/3) log 2 - log 3`);
   - Exact martingale `3`-fiber forward-KL identity `shannonHU3 (L + 1) - shannonHU3 L = fwdKL3 L`
     (and identically for `shannonHZ3`), nonnegativity `0 ≤ fwdKL3 v_min p L`, strict positivity
     `0 < fwdKL3 1 p L` (`∀ L ≥ 1, p ∈ (0, 1)`), and exact telescoping;
   - Exact `L log L ≤ log(L^2) ≤ χ^2` bridge (`shannonHU3 v_min p N ≤ Real.log (unitL2P3 v_min p N) ≤
     unitL2P3 v_min p N - 1`), exact Pythagorean `unitL2P3` sum, and direct geometric `shellL2P3`
     contraction ⇒ uniform `shannonHU3` bound (feeding Stage 639's pure-entropy global descent knockout!);
   - Exact `3`-model fixed-point spike `(3 p)^N ≤ hP3 v_min p N (uFix3 v_min N)` (`v_min ∈ {0, 1, 2}`),
     unconditional `L^s` moment blow-up `(3^(s - 1) p^s)^N ≤ E[h_N^s]` (`s = 3, p = 1/2 ⇒ (9/8)^N → ∞`),
     contrasted with `p^N · (N log(3 p)) → 0` for the spike's `L log L` contribution (`∀ p ∈ (0, 1)`).

2. **Section 2 (`[ME1]` FORMAL BARRIER `#51` — Exact `3`-Jump Defect Sharp All-`p` `L^2_0` Limit
   `‖T_k|_{L^2_0}‖_2^2 → 3(1 + q^2)(1 + q^4)/((1 + q)^2(1 + q^2 + q^4)) > 1` & All-`r` `L^2_0`-Invariance / Full-Space Expansion)**:
   - Exact `3`-fiber averaging intertwining `avgFiber3 (N + r) (stepOp3IterSucc p N r f) = stepOp3Iter p N r (avgFiber3 N f)`
     and `L^2_0`-invariance (`∀ r ≥ 1, N ≥ 1, p ∈ (0, 1)`), plus exact coarse pullback intertwining `projMod3`;
   - Exact universal sum-of-two-squares upper bound `E[(stepOp3 p N f)^2] ≤ Λ_1(p) * E[f^2]` on EVERY
     `S_0`-vanishing `f : ZMod (3 ^ N) → ℝ` (`∀ N ≥ 1, p ∈ (0, 1)`), where
     `Λ_1(p) = 3(1 + q^2)(1 + q^4) / ((1 + q)^2 (1 + q^2 + q^4)) = 1 + p^2 (2 + 2q + 3q^2 + 2q^3 + 2q^4) / ((1+q)^2(1+q^2+q^4)) > 1`;
   - Explicit `p`-independent zero-`ℂ` `T_4`-cycle witness `barrier51Witness k = 1_{S_1 ∪ S_2} · sigT4 k ∈ L^2_0(ZMod (3 ^ (k + 1)))`
     and **Exact `3`-Jump Defect Identity** proving `√(E[(stepOp3 f_k)^2] / E[f_k^2]) ≥ √(Λ_1(p)) - C(p) / √(3 ^ k)`;
   - **Exact `k → ∞` Sharp Limit on `L^2_0`**: matches `Λ_1(p) > 1` from below to arbitrary `ε > 0` for
     EVERY `p ∈ (0, 1)` (killing ALL `1`-step signed `L^2_0` operator-norm bounds `≤ 1` for EVERY `γ ∈ ℝ`,
     with explicit finite witness `5/4 < E[(stepOp3 (1/2) 5 (barrier51Witness 4))^2] / E[(barrier51Witness 4)^2] ≤ 85/63`!);
   - **Exact All-`r`, All-`p` Full-Space Expansion**: `E[(stepOp3Iter p L r (h_1 ∘ π))^2] / E[(h_1 ∘ π)^2] =
     1 + (∑_{j=1}^r shellL2P3 1 p j) / E[h_1^2] > 1` strictly for EVERY `r ≥ 1, p ∈ (0, 1), L ≥ 1`.

3. **Section 3 (`[MG3]` FORMAL BARRIER `#52` — Unified All-`L^s` (`s ∈ (1, ∞]`, Including `L^∞`!)
   Zero-Table Positivity Obstruction)**:
   - Elementary `Real.log`-only proof of strict `1 + s (x - 1) < x ^ s` (`∀ s > 1, x > 0, x ≠ 1`) ⇒
     strict `amTriple < powerMeanTriple s` AND `amTriple < maxTriple` on non-constant positive triples;
   - Exact `mod 3^k` `L^s` (`phiLs k p s`) and `L^∞` (`phiMax k p`) coarse-profile operators (nonnegative,
     `1`-homogeneous, order-monotone, `phiLs ≤ phiMax`) + exact unconditional `L^∞` fiber-max dominance
     `maxProfile m (d + 1) p u ≤ phiMax (m + 2) p (maxProfile m d p) u`;
   - **Universal All-`k ≥ 2`, All-`p ∈ (0, 1)`, All-`s ∈ (1, ∞]` Positivity No-Go**: strict pointwise
     expansion `z < Φ(z)`, uniform margin `ε > 0`, exponential growth `(1 + ε)^n`, universal
     Collatz–Wielandt No-Go (`1 + ε ≤ λ`, `1 < λ` strictly), and universal `L^s`-norm / `L^∞`-norm
     No-Go (`1 < C` strictly) — proving ANY zero-table proof of `H(z_L(γ)) ≤ C_H` MUST exploit signed cancellation!

4. **Section 4 (`[MG1]` Exact `3`-Line Bulk `u ≡ 7 (mod 9)` `(4w, 2w)` Doubling-Resonance Theorem
   Separating `SHIFT (v_min = 0)` vs `TRUE (v_min = 1)` & `V ≥ 2 (v_min = 2)`)**:
   - **`SHIFT (v_min = 0)` Bulk `u ≡ 7 (mod 9)` `(4w, 2w)` Collapse (`∀ N ≥ 2`)**: `T_4(y_1) ≡ 0 (mod 3)`
     hits the dead zone (`w = T_4(y_1) / 3`), `pre_0(T_4^2(y_1)) = 4 w`, and `pre_0(pre_0^{pas}(T_4 u)) = 2 w`
     (exact homogeneous `2`-doubling collapse `p_1 = 2 p_2`!), plus exact pointwise doubling lock
     `deltaYP3 0 p k (2 w) = (1 - p) * deltaYP3 0 p k (4 w)` on the entire `u ≡ 16 (mod 27)` bulk subclass!
   - **`TRUE (v_min = 1)` Non-Homogeneous Separation (`∀ N ≥ 2`)**: `y_2 = 2 y_1 + 1` for ALL `u ≡ 1 (mod 3)`,
     and on the dead-zone class `u ≡ 4 (mod 9)`: `p_1 = 16 w + 1` vs `p_2 = w` (`p_1 - 16 p_2 = 1 ≠ 0`);
   - **`V ≥ 2 (v_min = 2)` Double Dead-Zone Separation (`∀ N ≥ 2`)**: `y_2 = 8 y_1 + 5` for ALL `u ≡ 1 (mod 3)`,
     and on `u ≡ 4 (mod 9)`: `y_2 ≡ 0 (mod 3)` hits the dead zone directly (`deltaYP3 2 p k y_2 = 0`!),
     shifting to `p_2 = 32 w + 17` vs `p_1 = 16 w + 1` (`p_2 - 2 p_1 = 15 ≠ 0`)!

5. **Section 5 (Unified Milestone Wave 31 Master Capstone)**.
-/

@[expose] public section

namespace WallOneLlogLEntropyBridgeBarriers51And52AndShiftBulkDoublingResonance

open scoped BigOperators

/-!
## Section 0: Self-Contained `3`-Adic `T_4`-Resolvent, `hP3`, `zP3`, `deltaYP3`, & `unitDblRes` Core
-/

/-- Exact `3`-adic projection `ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N)`. -/
def projMod3 (N : ℕ) : ZMod (3 ^ (N + 1)) →+* ZMod (3 ^ N) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ N)) (ZMod (3 ^ N))

/-- Exact multi-step `3`-adic projection `ZMod (3 ^ M) →+* ZMod (3 ^ N)` for `N ≤ M`. -/
def projMod3Le {N M : ℕ} (h : N ≤ M) : ZMod (3 ^ M) →+* ZMod (3 ^ N) :=
  ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ N))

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

/-- Exact generalized `U_3`-normalized density `zP3 v_min p L u = (2/3) hP3 v_min p L u`. -/
noncomputable def zP3 (v_min : ℕ) (p : ℝ) (L : ℕ) (u : ZMod (3 ^ L)) : ℝ :=
  (2 / 3 : ℝ) * hP3 v_min p L u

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

/-- Exact `U_3(L)` normalized `L^2` moment `unitL2P3 v_min p L = E_{U_3(L)}[zP3^2]`. -/
noncomputable def unitL2P3 (v_min : ℕ) (p : ℝ) (L : ℕ) : ℝ :=
  ((2 * 3 ^ (L - 1) : ℕ) : ℝ)⁻¹ * ∑ u ∈ unitSet3 L, zP3 v_min p L u ^ 2

/-- Exact `ZMod (3 ^ L)` Shannon `L log L` entropy `shannonHZ3 v_min p L`. -/
noncomputable def shannonHZ3 (v_min : ℕ) (p : ℝ) (L : ℕ) : ℝ :=
  ((3 ^ L : ℝ)⁻¹) * ∑ x : ZMod (3 ^ L), hP3 v_min p L x * Real.log (hP3 v_min p L x)

/-- Exact `U_3(L)` Shannon `L log L` entropy `shannonHU3 v_min p L`. -/
noncomputable def shannonHU3 (v_min : ℕ) (p : ℝ) (L : ℕ) : ℝ :=
  ((2 * 3 ^ (L - 1) : ℕ) : ℝ)⁻¹ *
    ∑ u ∈ unitSet3 L, zP3 v_min p L u * Real.log (zP3 v_min p L u)

/-- Exact level-`L` `3`-fiber forward-KL increment `fwdKL3 v_min p L`. -/
noncomputable def fwdKL3 (v_min : ℕ) (p : ℝ) (L : ℕ) : ℝ :=
  ((3 ^ (L + 1) : ℝ)⁻¹) *
    ∑ y : ZMod (3 ^ (L + 1)),
      hP3 v_min p (L + 1) y * Real.log (hP3 v_min p (L + 1) y / hP3 v_min p L (projMod3 L y))

/-- Exact unit-doubling resolvent `(I - q S_2)^{-1} g` on `U_3(k)` (`k ≥ 1`). -/
noncomputable def unitDblRes (k : ℕ) (q : ℝ) (g : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) : ℝ :=
  (1 - q ^ (2 * 3 ^ (k - 1)))⁻¹ *
    ∑ t ∈ Finset.range (2 * 3 ^ (k - 1)), q ^ t * g ((2 : ZMod (3 ^ k)) ^ t * u)

/-- Exact `3`-model fixed-point spike residue `uFix3 v_min N` for `v_min ∈ {0, 1, 2}`:
`v_min = 0 ⇒ (3^N - 1)/2` (`-1/2`), `v_min = 1 ⇒ 3^N - 1` (`-1`), `v_min = 2 ⇒ 1`. -/
def uFix3 (v_min N : ℕ) : ZMod (3 ^ N) :=
  match v_min with
  | 0 => (((3 ^ N - 1) / 2 : ℕ) : ZMod (3 ^ N))
  | 1 => ((3 ^ N - 1 : ℕ) : ZMod (3 ^ N))
  | _ => 1

/-! ### Self-Contained Core Arithmetic, LTE, Full-Cycle, & Martingale Lemmas -/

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

private lemma mem_unitSet3_iff (L : ℕ) (u : ZMod (3 ^ L)) :
    u ∈ unitSet3 L ↔ u.val % 3 ≠ 0 := by
  simp only [unitSet3, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma projMod3_mod3_eq (N : ℕ) (hN : 1 ≤ N) (y : ZMod (3 ^ (N + 1))) :
    (projMod3 N y).val % 3 = y.val % 3 := by
  have heq : projMod3 N y = (y.val : ZMod (3 ^ N)) := by
    unfold projMod3; conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma val_mod3_mul_two (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    ((2 : ZMod (3 ^ N)) * x).val % 3 = (2 * x.val) % 3 := by
  have heq : (2 : ZMod (3 ^ N)) * x = ((2 * x.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma val_mod3_two_pow_mul (N e : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    ((2 : ZMod (3 ^ N)) ^ e * x).val % 3 = (2 ^ e * x.val) % 3 := by
  have heq : (2 : ZMod (3 ^ N)) ^ e * x = ((2 ^ e * x.val : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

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
    apply ZMod.val_injective 1
    have h1 : (t4Iter3 0 (3 ^ 0) x).val < 1 := (t4Iter3 0 (3 ^ 0) x).val_lt
    have h2 : x.val < 1 := x.val_lt
    omega
  | succ k =>
    have h := t4Iter3_mul_three_pow k 3 x
    have h3 : 3 * 3 ^ k = 3 ^ (k + 1) := (pow_succ' 3 k).symm
    rw [h3, ZMod.natCast_self, add_zero] at h
    exact h

private lemma t4Iter3_mod_period (N n : ℕ) (x : ZMod (3 ^ N)) :
    t4Iter3 N n x = t4Iter3 N (n % 3 ^ N) x := by
  have hmul : ∀ q : ℕ, t4Iter3 N (q * 3 ^ N) x = x := by
    intro q; induction q with
    | zero => simp [t4Iter3]
    | succ q ih => rw [Nat.succ_mul, add_comm, t4Iter3_add, ih, t4Iter3_period]
  have hdm : n = n % 3 ^ N + (n / 3 ^ N) * 3 ^ N := by
    have := Nat.div_add_mod n (3 ^ N); linarith
  conv_lhs => rw [hdm]
  rw [t4Iter3_add, hmul]

private lemma projMod3_t4Map3 (N : ℕ) (x : ZMod (3 ^ (N + 1))) :
    projMod3 N (t4Map3 (N + 1) x) = t4Map3 N (projMod3 N x) := by
  unfold t4Map3; simp only [map_add, map_mul, map_ofNat, map_one]

private lemma projMod3_t4Iter3 (N n : ℕ) (x : ZMod (3 ^ (N + 1))) :
    projMod3 N (t4Iter3 (N + 1) n x) = t4Iter3 N n (projMod3 N x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold t4Iter3 at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', projMod3_t4Map3, ih]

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

lemma t4Iter3_zero_bijective (N : ℕ) :
    Function.Bijective (fun n : Fin (3 ^ N) => t4Iter3 N n.val 0) := by
  have hinj : ∀ k : ℕ, Function.Injective (fun n : Fin (3 ^ k) => t4Iter3 k n.val 0) := by
    intro k; induction k with
    | zero => intro a b _; apply Fin.ext; have := a.isLt; have := b.isLt; omega
    | succ k ih =>
      intro a b hab
      dsimp only at hab
      have hproj := congrArg (projMod3 k) hab
      rw [projMod3_t4Iter3, projMod3_t4Iter3, map_zero,
        t4Iter3_mod_period k a.val 0, t4Iter3_mod_period k b.val 0] at hproj
      have hpos : 0 < 3 ^ k := pow_pos (by decide) k
      have hfin : (⟨a.val % 3 ^ k, Nat.mod_lt _ hpos⟩ : Fin (3 ^ k)) =
          ⟨b.val % 3 ^ k, Nat.mod_lt _ hpos⟩ := ih hproj
      have hrem : a.val % 3 ^ k = b.val % 3 ^ k := congrArg Fin.val hfin
      have ha_eq : a.val = a.val % 3 ^ k + (a.val / 3 ^ k) * 3 ^ k := by
        have := Nat.div_add_mod a.val (3 ^ k); linarith
      have hb_eq : b.val = b.val % 3 ^ k + (b.val / 3 ^ k) * 3 ^ k := by
        have := Nat.div_add_mod b.val (3 ^ k); linarith
      rw [ha_eq, hb_eq, hrem, t4Iter3_add, t4Iter3_add,
        t4Iter3_mul_three_pow, t4Iter3_mul_three_pow] at hab
      have hinj_iter := (t4Iter3_bijective (k + 1) (b.val % 3 ^ k)).1 hab
      rw [zero_add, zero_add] at hinj_iter
      have ha_qlt : a.val / 3 ^ k < 3 := by
        have h1 : a.val < 3 * 3 ^ k := by rw [← pow_succ' 3 k]; exact a.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hb_qlt : b.val / 3 ^ k < 3 := by
        have h1 : b.val < 3 * 3 ^ k := by rw [← pow_succ' 3 k]; exact b.isLt
        exact Nat.div_lt_of_lt_mul (by linarith)
      have ha_lt : a.val / 3 ^ k * 3 ^ k < 3 ^ (k + 1) :=
        calc a.val / 3 ^ k * 3 ^ k < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_right ha_qlt hpos
          _ = 3 ^ (k + 1) := (pow_succ' 3 k).symm
      have hb_lt : b.val / 3 ^ k * 3 ^ k < 3 ^ (k + 1) :=
        calc b.val / 3 ^ k * 3 ^ k < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_right hb_qlt hpos
          _ = 3 ^ (k + 1) := (pow_succ' 3 k).symm
      have hv := congrArg ZMod.val hinj_iter
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hv
      have hq_eq : a.val / 3 ^ k = b.val / 3 ^ k := Nat.eq_of_mul_eq_mul_right hpos hv
      apply Fin.ext; rw [ha_eq, hb_eq, hrem, hq_eq]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj N, by simp [ZMod.card]⟩

private lemma two_pow_two_mul_three_pow_lte (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : ℕ, 2 ^ (2 * 3 ^ (k - 1)) = 1 + 3 ^ k + 3 ^ (k + 1) * t := by
  rcases four_pow_three_pow_lte (k - 1) with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have h1 : k - 1 + 1 = k := by omega
  have h2 : k - 1 + 2 = k + 1 := by omega
  rw [h1, h2] at hm
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, hm]

private lemma two_pow_period_zmod3 (k : ℕ) (hk : 1 ≤ k) :
    (2 : ZMod (3 ^ k)) ^ (2 * 3 ^ (k - 1)) = 1 := by
  rcases two_pow_two_mul_three_pow_lte k hk with ⟨t, ht⟩
  have hnat : ((2 ^ (2 * 3 ^ (k - 1)) : ℕ) : ZMod (3 ^ k)) = 1 := by
    rw [ht, pow_succ 3 k, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self]
    ring
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat

private lemma two_pow_mem_unitSet3 (k t : ℕ) (hk : 1 ≤ k) :
    (2 : ZMod (3 ^ k)) ^ t ∈ unitSet3 k := by
  rw [mem_unitSet3_iff]
  have hcast : ((2 : ZMod (3 ^ k)) ^ t).val % 3 = (2 ^ t) % 3 := by
    have heq : (2 : ZMod (3 ^ k)) ^ t = ((2 ^ t : ℕ) : ZMod (3 ^ k)) := by push_cast; rfl
    rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
  rw [hcast]; exact two_pow_mod3_ne_zero t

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
      _ = ((2 : ZMod (3 ^ k)) ^ P) ^ (n / P) * (2 : ZMod (3 ^ k)) ^ (n % P) := by
            rw [pow_add (2 : ZMod (3 ^ k)), pow_mul (2 : ZMod (3 ^ k)) P]
      _ = (2 : ZMod (3 ^ k)) ^ (n % P) := by rw [two_pow_period_zmod3 k hk, one_pow, one_mul]
  rw [hpow_mod (t + tu.val), hmod, ← hpow_mod tv.val]

private lemma unitDblRes_unique (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (g Y : ZMod (3 ^ k) → ℝ)
    (hY : ∀ u ∈ unitSet3 k, Y u - q * Y (2 * u) = g u) :
    ∀ u ∈ unitSet3 k, Y u = unitDblRes k q g u := by
  set P := 2 * 3 ^ (k - 1)
  have hP_pos : 0 < P := by positivity
  have hqP_lt : q ^ P < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
  have hden_ne : 1 - q ^ P ≠ 0 := by linarith
  have hmem_mul2 : ∀ u ∈ unitSet3 k, (2 : ZMod (3 ^ k)) * u ∈ unitSet3 k := by
    intro u hu; rw [mem_unitSet3_iff] at hu ⊢; rw [val_mod3_mul_two k hk u]; omega
  have hmem_pow : ∀ (t : ℕ) (u : ZMod (3 ^ k)), u ∈ unitSet3 k →
      (2 : ZMod (3 ^ k)) ^ t * u ∈ unitSet3 k := by
    intro t; induction t with
    | zero => intro u hu; simpa only [pow_zero, one_mul] using hu
    | succ t ih => intro u hu; rw [pow_succ', mul_assoc]; exact hmem_mul2 _ (ih u hu)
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
      rw [h2n] at hstep; rw [pow_succ q n]; linear_combination q ^ n * hstep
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
  intro u hu; unfold unitDblRes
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
  unfold unitDblRes; refine mul_pos hinv_pos ?_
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
    rw [hnext] at hstep; rw [pow_succ (q ^ 2) m]; linear_combination (q ^ 2) ^ m * hstep

private lemma t4Map3_mod3 (N : ℕ) (hN : 1 ≤ N) (x : ZMod (3 ^ N)) :
    (t4Map3 N x).val % 3 = (x.val + 1) % 3 := by
  have heq : t4Map3 N x = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ N)) := by
    unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast; rfl
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
  omega

private lemma projMod3_resolventP3 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ (N + 1))) :
    resolventP3 q (N + 1) (fun y => f (projMod3 N y)) x = resolventP3 q N f (projMod3 N x) := by
  symm
  exact resolventP3_unique q hq0 hq1 (N + 1) (fun y => f (projMod3 N y))
    (fun y => resolventP3 q N f (projMod3 N y))
    (fun y => by rw [projMod3_t4Map3]; exact resolventP3_eq q hq0 hq1 N f (projMod3 N y)) x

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
    have hnot : (2 ^ v_min * y.val) % 3 ≠ 1 := by
      rw [Nat.mul_mod, hy0, mul_zero]; decide
    simp only [hy0, h2y0, hnot, ↓reduceIte]; ring
  · have h2y_ne : ((2 : ZMod (3 ^ (N + 1))) * y).val % 3 ≠ 0 := by rw [h2y_mod]; omega
    by_cases hact : (2 ^ v_min * y.val) % 3 = 1
    · have h2_not : (2 ^ v_min * ((2 : ZMod (3 ^ (N + 1))) * y).val) % 3 ≠ 1 := by
        have hmul_eq : 2 ^ v_min * (2 * y.val) = (2 ^ v_min * y.val) * 2 := by ring
        rw [Nat.mul_mod, h2y_mod, ← Nat.mul_mod, hmul_eq, Nat.mul_mod, hact]; decide
      have h2_arg : ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1).val / 3 : ℕ) : ZMod (3 ^ N)) =
          t4Map3 N ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N)) := by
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
        set w := z.val / 3
        have hz_eq : z = ((3 * w : ℕ) : ZMod (3 ^ (N + 1))) := by
          have h3w : 3 * w = z.val := by dsimp only [w]; omega
          rw [h3w, ZMod.natCast_zmod_val]
        have hbig : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1 =
            ((3 * (4 * w + 1) : ℕ) : ZMod (3 ^ (N + 1))) := by
          have h4z : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1 = 4 * z + 3 := by
            dsimp only [z]; rw [pow_succ (2 : ZMod (3 ^ (N + 1))) v_min]; ring
          rw [h4z, hz_eq]; push_cast; ring
        have hval_big : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * (2 * y) - 1).val / 3 =
            (4 * w + 1) % 3 ^ N := by
          rw [hbig, ZMod.val_natCast, pow_succ' 3 N, Nat.mul_mod_mul_left,
            Nat.mul_div_right _ (by decide)]
        rw [hval_big]; unfold t4Map3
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

private lemma hP3_zero_on_mul3 (v_min : ℕ) (p : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (y : ZMod (3 ^ N)) (hy : y.val % 3 = 0) : hP3 v_min p N y = 0 := by
  cases N with
  | zero => omega
  | succ m => unfold hP3 liftEP3; simp only [hy, ↓reduceIte]

private lemma deltaYP3_zero_on_mul3 (v_min : ℕ) (p : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (y : ZMod (3 ^ (k + 1))) (hy : y.val % 3 = 0) : deltaYP3 v_min p k y = 0 := by
  unfold deltaYP3
  rw [hP3_zero_on_mul3 v_min p (k + 1) (by omega) y hy,
    hP3_zero_on_mul3 v_min p k hk (projMod3 k y) (by rw [projMod3_mod3_eq k hk y]; exact hy), sub_self]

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
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    unfold branchEmbThree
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
    refine ⟨((z.val / 3 : ℕ) : ZMod (3 ^ N)), ?_⟩
    unfold branchEmbThree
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
      rw [h3m, Nat.cast_sub hpos]
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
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
      simp only [hy0, hm3, hact, ha', ↓reduceIte]
      rw [hpre_proj v_min hact]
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
      simp only [hy0, hm3, hact, hn', ↓reduceIte]
      rw [hpre_proj (v_min + 1) hact1]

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
      unfold t4Map3; conv_lhs => rw [← ZMod.natCast_zmod_val x]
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
    have haux : ∀ a : ℕ, (a + j * 3 ^ (N + 1)) % 3 = a % 3 := by
      intro a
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
        have hz : (2 : ZMod (3 ^ (N + 1))) ^ e * y - 1 = ((3 * m : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [h3m, Nat.cast_sub hpos_z]; conv_lhs => rw [← ZMod.natCast_zmod_val y]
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
    rw [h0]; unfold avgFiber3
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
      have h10 : (1 : ZMod 3).val % 3 ≠ 0 := by decide
      have h20 : (2 : ZMod 3).val % 3 ≠ 0 := by decide
      have h1v : (1 : ZMod 3).val = 1 := by decide
      have h2v : (2 : ZMod 3).val = 2 := by decide
      simp only [h10, h20, ↓reduceIte]; simp only [h1v, h2v]
      have hres_sub : ∀ z : ZMod 1, resolventP3 q 0 (hP3 v_min p 0) z = (1 - q ^ 2)⁻¹ := fun z => by
        have hz0 : z = 0 := ZMod.val_injective 1 (by have := z.val_lt; have h0' : (0 : ZMod 1).val = 0 := rfl; omega)
        rw [hz0, hres0]
      simp only [hres_sub]
      have hne : 1 - q ^ 2 ≠ 0 := by dsimp only [q]; nlinarith
      have h2p : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by have := two_pow_mod3_ne_zero v_min; omega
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
    Finset.sum_range_zero, zero_add]
  rfl

private lemma projMod3_fiber_lift (N : ℕ) (x : ZMod (3 ^ N)) (j : ℕ) :
    projMod3 N (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = x := by
  unfold projMod3
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
    ZMod.natCast_zmod_val]

private lemma hP3_nonneg_and_unit_pos (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ N : ℕ, (∀ x : ZMod (3 ^ N), 0 ≤ hP3 v_min p N x) ∧
      (1 ≤ N → ∀ u ∈ unitSet3 N, 0 < hP3 v_min p N u) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  intro N; induction N with
  | zero => exact ⟨fun _ => by change (0 : ℝ) ≤ 1; norm_num, fun h => by omega⟩
  | succ N ih =>
    have hex_pos : ∃ x : ZMod (3 ^ N), 0 < hP3 v_min p N x := by
      cases N with
      | zero => exact ⟨0, by change (0 : ℝ) < 1; norm_num⟩
      | succ m =>
        have h1 : (1 : ZMod (3 ^ (m + 1))) ∈ unitSet3 (m + 1) := by
          have := two_pow_mem_unitSet3 (m + 1) 0 (by omega); simpa only [pow_zero] using this
        exact ⟨1, ih.2 (by omega) 1 h1⟩
    have hres_pos : ∀ z : ZMod (3 ^ N), 0 < resolventP3 q N (hP3 v_min p N) z := by
      rcases hex_pos with ⟨x0, hx0⟩
      intro z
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
          have h2 : (ix.val + 3 ^ N - iz.val) + iz.val = ix.val + 3 ^ N := by have := iz.isLt; omega
          rw [h2] at h1; change (r0 + iz.val) % 3 ^ N = (ix.val + 3 ^ N) % 3 ^ N at h1
          rw [h1, Nat.add_mod_right]
        rw [hmod, ← t4Iter3_mod_period N ix.val 0, hix]
      unfold resolventP3
      refine mul_pos (inv_pos.mpr (one_sub_q_sq_pow_pos q hq0 hq1 N)) ?_
      have hterm : 0 < (q ^ 2) ^ r0 * hP3 v_min p N (t4Iter3 N r0 z) := by
        rw [hr0_eq]; exact mul_pos (pow_pos (sq_pos_of_pos hq0) r0) hx0
      have hle : (q ^ 2) ^ r0 * hP3 v_min p N (t4Iter3 N r0 z) ≤
          ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * hP3 v_min p N (t4Iter3 N r z) :=
        Finset.single_le_sum (f := fun r => (q ^ 2) ^ r * hP3 v_min p N (t4Iter3 N r z))
          (fun r _ => mul_nonneg (pow_nonneg (sq_nonneg q) r) (ih.1 _))
          (Finset.mem_range.mpr hr0_lt)
      linarith
    have hunit : ∀ u ∈ unitSet3 (N + 1), 0 < hP3 v_min p (N + 1) u := by
      intro u hu
      have hu0 : u.val % 3 ≠ 0 := (mem_unitSet3_iff (N + 1) u).mp hu
      change 0 < liftEP3 v_min p N (resolventP3 q N (hP3 v_min p N)) u
      unfold liftEP3; simp only [hu0, ↓reduceIte]
      split_ifs
      · exact mul_pos (by linarith) (hres_pos _)
      · exact mul_pos (by nlinarith) (hres_pos _)
    refine ⟨?_, fun _ => hunit⟩
    intro x
    by_cases hx0 : x.val % 3 = 0
    · rw [hP3_zero_on_mul3 v_min p (N + 1) (by omega) x hx0]
    · exact le_of_lt (hunit x ((mem_unitSet3_iff (N + 1) x).mpr hx0))

private lemma shellL2P3_pos_all_k (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ m : ℕ, 0 < shellL2P3 1 p (m + 1) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  intro m; induction m with
  | zero =>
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
      have h70 : deltaYP3 1 p 1 (7 : ZMod 9) = 0 := by by_contra h; exact hall (Or.inl h)
      have h10 : deltaYP3 1 p 1 (1 : ZMod 9) = 0 := by by_contra h; exact hall (Or.inr h)
      unfold deltaYP3 at h70 h10; rw [hproj_eq] at h70; linarith
    unfold shellL2P3; refine mul_pos (by positivity) ?_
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
    unfold shellL2P3
    rw [Finset.sum_congr rfl (fun y _ => by rw [deltaYP3_eq_liftEP3_deltaUP3 1 p hp0 hp1 (m + 1) (by omega) y]),
      sum_liftEP3_sq]
    refine mul_pos (by positivity) (mul_pos (by positivity) ?_)
    by_contra hle
    have hsum0 : ∑ x : ZMod (3 ^ (m + 2)), deltaUP3 1 p (m + 1) x ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hU0 : ∀ x : ZMod (3 ^ (m + 2)), deltaUP3 1 p (m + 1) x = 0 := fun x =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 x (Finset.mem_univ _))
    have hf0 : ∀ x : ZMod (3 ^ (m + 2)), deltaYP3 1 p (m + 1) x = 0 := fun x => by
      have hr := resolventP3_eq q hq0 hq1 (m + 2) (deltaYP3 1 p (m + 1)) x
      change deltaUP3 1 p (m + 1) x - q ^ 2 * deltaUP3 1 p (m + 1) (t4Map3 (m + 2) x) =
        deltaYP3 1 p (m + 1) x at hr
      rw [hU0 x, hU0 _] at hr; linarith
    have hsh0 : shellL2P3 1 p (m + 1) = 0 := by
      unfold shellL2P3; rw [Finset.sum_eq_zero (fun x _ => by rw [hf0 x]; ring), mul_zero]
    linarith

private lemma sum_hP3_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ N : ℕ, ∑ x : ZMod (3 ^ N), hP3 v_min p N x = (3 ^ N : ℝ) := by
  intro N; induction N with
  | zero =>
    have h1 : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact ZMod.val_injective 1 (by have := x.val_lt; have h0 : (0 : ZMod 1).val = 0 := rfl; omega)
    rw [h1, Finset.sum_singleton]; change (1 : ℝ) = 3 ^ 0; norm_num
  | succ N ih =>
    rw [sum_zmod_eq_sum_fiber]
    have hfib : ∀ x : ZMod (3 ^ N),
        ∑ j ∈ Finset.range 3, hP3 v_min p (N + 1) (((x.val + j * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
        3 * hP3 v_min p N x := fun x => by
      have h := avgFiber3_hP3 v_min p hp0 hp1 N x
      unfold avgFiber3 at h; linarith
    rw [Finset.sum_congr rfl (fun x _ => hfib x), ← Finset.mul_sum, ih, pow_succ' (3 : ℝ) N]

private lemma sum_zP3_unit_eq (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) (hL : 1 ≤ L) :
    ∑ u ∈ unitSet3 L, zP3 v_min p L u = ((2 * 3 ^ (L - 1) : ℕ) : ℝ) := by
  have hsub : ∑ u ∈ unitSet3 L, hP3 v_min p L u = ∑ x : ZMod (3 ^ L), hP3 v_min p L x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hx0 : x.val % 3 = 0 := by by_contra hne; exact hx ((mem_unitSet3_iff L x).mpr hne)
    exact hP3_zero_on_mul3 v_min p L hL x hx0
  unfold zP3
  rw [← Finset.mul_sum, hsub, sum_hP3_eq v_min p hp0 hp1 L]
  have h3L : (3 : ℝ) ^ L = 3 * (3 : ℝ) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ' (3 : ℝ) (L - 1)]
  rw [h3L]; push_cast; ring

/-!
## Section 1: Exact All-`v_min`, All-`p` `L log L(ℤ_3)` Entropy Bridge, `fwdKL3` Telescoping,
## `L log L ≤ log(L^2) ≤ χ^2` Bloch-to-Entropy Knockout, & Exact All-`s > 1` `L^s` Phase Transition (`[MF1]`)
-/

private lemma sum_hP3_sq_pythagoras (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 1)), hP3 v_min p (k + 1) y ^ 2 =
      ((3 ^ k : ℝ)⁻¹) * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2 + shellL2P3 v_min p k := by
  have hcross : ∑ y : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k y * hP3 v_min p k (projMod3 k y) = 0 := by
    rw [sum_zmod_eq_sum_fiber]
    apply Finset.sum_eq_zero; intro x _
    have hpt : ∀ j ∈ Finset.range 3,
        deltaYP3 v_min p k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) *
          hP3 v_min p k (projMod3 k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))) =
        (hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) - hP3 v_min p k x) *
          hP3 v_min p k x := fun j _ => by unfold deltaYP3; rw [projMod3_fiber_lift]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, Finset.sum_sub_distrib]
    have havg := avgFiber3_hP3 v_min p hp0 hp1 k x
    unfold avgFiber3 at havg
    have hsum3 : ∑ _j ∈ Finset.range 3, hP3 v_min p k x = 3 * hP3 v_min p k x := by
      simp [Finset.sum_const, Finset.card_range]
    rw [hsum3]; have h1 : ∑ j ∈ Finset.range 3, hP3 v_min p (k + 1) (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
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
  unfold shellL2P3
  rw [hexp, hcross, mul_zero, add_zero, hlift_sq, mul_add, pow_succ' (3 : ℝ) k]
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h3k]

private lemma unitL2P3_eq_two_thirds_hL2 (v_min : ℕ) (p : ℝ) (L : ℕ) (hL : 1 ≤ L) :
    unitL2P3 v_min p L = (2 / 3 : ℝ) * (((3 ^ L : ℝ)⁻¹) * ∑ x : ZMod (3 ^ L), hP3 v_min p L x ^ 2) := by
  unfold unitL2P3 zP3
  have hsub : ∑ u ∈ unitSet3 L, ((2 / 3 : ℝ) * hP3 v_min p L u) ^ 2 =
      (4 / 9 : ℝ) * ∑ x : ZMod (3 ^ L), hP3 v_min p L x ^ 2 := by
    rw [Finset.sum_congr rfl (fun u _ => by ring : ∀ u ∈ unitSet3 L,
      ((2 / 3 : ℝ) * hP3 v_min p L u) ^ 2 = (4 / 9 : ℝ) * hP3 v_min p L u ^ 2), ← Finset.mul_sum]
    congr 1; apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hx0 : x.val % 3 = 0 := by by_contra hne; exact hx ((mem_unitSet3_iff L x).mpr hne)
    rw [hP3_zero_on_mul3 v_min p L hL x hx0]; ring
  rw [hsub]
  have h3L : (3 : ℝ) ^ L = 3 * (3 : ℝ) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ' (3 : ℝ) (L - 1)]
  rw [h3L]; push_cast
  have hne : (3 : ℝ) ^ (L - 1) ≠ 0 := by positivity
  field_simp [hne]; ring

private lemma unitL2P3_telescoping (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    unitL2P3 v_min p N =
      unitL2P3 v_min p 1 + (2 / 3 : ℝ) * ∑ k ∈ Finset.Ico 1 N, shellL2P3 v_min p k := by
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      rw [Finset.sum_Ico_succ_top hm1, mul_add, ← add_assoc, ← ih hm1]
      rw [unitL2P3_eq_two_thirds_hL2 v_min p (m + 2) (by omega),
        unitL2P3_eq_two_thirds_hL2 v_min p (m + 1) hm1,
        sum_hP3_sq_pythagoras v_min p hp0 hp1 (m + 1)]
      ring

private lemma shannonHZ3_eq_shannonHU3_add_log (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) (hL : 1 ≤ L) :
    shannonHZ3 v_min p L = shannonHU3 v_min p L + Real.log (3 / 2) := by
  unfold shannonHZ3 shannonHU3
  have hsub : ∑ x : ZMod (3 ^ L), hP3 v_min p L x * Real.log (hP3 v_min p L x) =
      ∑ u ∈ unitSet3 L, hP3 v_min p L u * Real.log (hP3 v_min p L u) := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hx0 : x.val % 3 = 0 := by by_contra hne; exact hx ((mem_unitSet3_iff L x).mpr hne)
    rw [hP3_zero_on_mul3 v_min p L hL x hx0, zero_mul]
  rw [hsub]
  have hpt : ∀ u ∈ unitSet3 L,
      hP3 v_min p L u * Real.log (hP3 v_min p L u) =
      (3 / 2 : ℝ) * (zP3 v_min p L u * Real.log (zP3 v_min p L u)) +
        (3 / 2 : ℝ) * Real.log (3 / 2) * zP3 v_min p L u := by
    intro u hu
    have hz_pos : 0 < zP3 v_min p L u := by
      unfold zP3; exact mul_pos (by norm_num) ((hP3_nonneg_and_unit_pos v_min p hp0 hp1 L).2 hL u hu)
    have hh_eq : hP3 v_min p L u = (3 / 2 : ℝ) * zP3 v_min p L u := by unfold zP3; ring
    rw [hh_eq, Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) (ne_of_gt hz_pos)]
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_zP3_unit_eq v_min p hp0 hp1 L hL]
  have h3L : (3 : ℝ) ^ L = 3 * (3 : ℝ) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ' (3 : ℝ) (L - 1)]
  rw [h3L]; push_cast
  have hne : (3 : ℝ) ^ (L - 1) ≠ 0 := by positivity
  field_simp [hne]

private lemma hP3_level_one_values (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (2 ^ v_min % 3 = 1 →
      hP3 v_min p 1 1 = 3 / (2 - p) ∧ hP3 v_min p 1 2 = 3 * (1 - p) / (2 - p)) ∧
    (2 ^ v_min % 3 = 2 →
      hP3 v_min p 1 1 = 3 * (1 - p) / (2 - p) ∧ hP3 v_min p 1 2 = 3 / (2 - p)) := by
  set q := 1 - p
  have hres0 : ∀ z : ZMod 1, resolventP3 q 0 (hP3 v_min p 0) z = (1 - q ^ 2)⁻¹ := fun z => by
    have hz0 : z = 0 := ZMod.val_injective 1 (by have := z.val_lt; have h0 : (0 : ZMod 1).val = 0 := rfl; omega)
    rw [hz0]; unfold resolventP3; simp [hP3]
  have hne1 : 1 - q ^ 2 ≠ 0 := by dsimp only [q]; nlinarith
  have hne2 : 2 - p ≠ 0 := by linarith
  have hp_eq : 1 - q ^ 2 = p * (2 - p) := by dsimp only [q]; ring
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h1v : (1 : ZMod 3).val = 1 := by decide
  have h2v : (2 : ZMod 3).val = 2 := by decide
  constructor
  · intro h1
    have ha1 : (2 ^ v_min * 1) % 3 = 1 := by rw [mul_one, h1]
    have ha2 : (2 ^ v_min * 2) % 3 ≠ 1 := by rw [Nat.mul_mod, h1]; decide
    constructor
    · change liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 1 = _
      unfold liftEP3; simp only [h1v, ha1, hres0]
      norm_num; rw [hp_eq]; field_simp [hp_ne, hne2]
    · change liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 2 = _
      unfold liftEP3; simp only [h2v, ha2, hres0]
      norm_num; rw [hp_eq]; dsimp only [q]; field_simp [hp_ne, hne2]
  · intro h2
    have ha1 : (2 ^ v_min * 1) % 3 ≠ 1 := by rw [mul_one, h2]; decide
    have ha2 : (2 ^ v_min * 2) % 3 = 1 := by rw [Nat.mul_mod, h2]
    constructor
    · change liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 1 = _
      unfold liftEP3; simp only [h1v, ha1, hres0]
      norm_num; rw [hp_eq]; dsimp only [q]; field_simp [hp_ne, hne2]
    · change liftEP3 v_min p 0 (resolventP3 q 0 (hP3 v_min p 0)) 2 = _
      unfold liftEP3; simp only [h2v, ha2, hres0]
      norm_num; rw [hp_eq]; field_simp [hp_ne, hne2]

private lemma shannonHU3_level_one (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    shannonHU3 v_min p 1 =
      ((1 - p) / (2 - p)) * Real.log (2 * (1 - p) / (2 - p)) +
      (1 / (2 - p)) * Real.log (2 / (2 - p)) := by
  have hu1 : unitSet3 1 = ({1, 2} : Finset (ZMod (3 ^ 1))) := by decide
  unfold shannonHU3 zP3
  rw [hu1, Finset.sum_pair (by decide : (1 : ZMod (3 ^ 1)) ≠ 2)]
  have h2p : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by have := two_pow_mod3_ne_zero v_min; omega
  have hvals := hP3_level_one_values v_min p hp0 hp1
  rcases h2p with h1 | h2
  · rcases hvals.1 h1 with ⟨ha, hb⟩
    rw [ha, hb]
    have e1 : (2 / 3 : ℝ) * (3 / (2 - p)) = 2 / (2 - p) := by ring
    have e2 : (2 / 3 : ℝ) * (3 * (1 - p) / (2 - p)) = 2 * (1 - p) / (2 - p) := by ring
    rw [e1, e2]; norm_num; ring
  · rcases hvals.2 h2 with ⟨ha, hb⟩
    rw [ha, hb]
    have e1 : (2 / 3 : ℝ) * (3 * (1 - p) / (2 - p)) = 2 * (1 - p) / (2 - p) := by ring
    have e2 : (2 / 3 : ℝ) * (3 / (2 - p)) = 2 / (2 - p) := by ring
    rw [e1, e2]; norm_num; ring

private lemma shannonHZ3_succ_sub_eq_fwdKL3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) (hL : 1 ≤ L) :
    shannonHZ3 v_min p (L + 1) - shannonHZ3 v_min p L = fwdKL3 v_min p L := by
  unfold shannonHZ3 fwdKL3
  have hcross : ((3 ^ (L + 1) : ℝ)⁻¹) *
        ∑ y : ZMod (3 ^ (L + 1)), hP3 v_min p (L + 1) y * Real.log (hP3 v_min p L (projMod3 L y)) =
      ((3 ^ L : ℝ)⁻¹) * ∑ x : ZMod (3 ^ L), hP3 v_min p L x * Real.log (hP3 v_min p L x) := by
    rw [sum_zmod_eq_sum_fiber]
    have hfib : ∀ x : ZMod (3 ^ L),
        ∑ j ∈ Finset.range 3,
          hP3 v_min p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
            Real.log (hP3 v_min p L (projMod3 L (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))))) =
        3 * (hP3 v_min p L x * Real.log (hP3 v_min p L x)) := fun x => by
      rw [Finset.sum_congr rfl (fun j _ => by rw [projMod3_fiber_lift]), ← Finset.sum_mul]
      have havg := avgFiber3_hP3 v_min p hp0 hp1 L x
      unfold avgFiber3 at havg
      have hsum : ∑ j ∈ Finset.range 3, hP3 v_min p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) =
          3 * hP3 v_min p L x := by linarith
      rw [hsum]; ring
    rw [Finset.sum_congr rfl (fun x _ => hfib x), ← Finset.mul_sum, pow_succ' (3 : ℝ) L]
    have h3L : (3 : ℝ) ^ L ≠ 0 := by positivity
    field_simp [h3L]
  rw [← hcross, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy0 : y.val % 3 = 0
  · rw [hP3_zero_on_mul3 v_min p (L + 1) (by omega) y hy0]; ring
  · have hy_pos : 0 < hP3 v_min p (L + 1) y :=
      (hP3_nonneg_and_unit_pos v_min p hp0 hp1 (L + 1)).2 (by omega) y ((mem_unitSet3_iff (L + 1) y).mpr hy0)
    have hx_pos : 0 < hP3 v_min p L (projMod3 L y) :=
      (hP3_nonneg_and_unit_pos v_min p hp0 hp1 L).2 hL (projMod3 L y)
        ((mem_unitSet3_iff L _).mpr (by rw [projMod3_mod3_eq L hL y]; exact hy0))
    rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)]; ring

private lemma fwdKL3_nonneg (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) (hL : 1 ≤ L) : 0 ≤ fwdKL3 v_min p L := by
  unfold fwdKL3
  refine mul_nonneg (by positivity) ?_
  rw [sum_zmod_eq_sum_fiber]
  refine Finset.sum_nonneg (fun x _ => ?_)
  by_cases hx0 : x.val % 3 = 0
  · have h0 : ∀ j ∈ Finset.range 3,
        hP3 v_min p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
          Real.log (hP3 v_min p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) /
            hP3 v_min p L (projMod3 L (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))))) = 0 := by
      intro j _
      have hy0 : (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val % 3 = 0 := by
        rw [← projMod3_mod3_eq L hL, projMod3_fiber_lift]; exact hx0
      rw [hP3_zero_on_mul3 v_min p (L + 1) (by omega) _ hy0, zero_mul]
    rw [Finset.sum_eq_zero h0]
  · have hx_pos : 0 < hP3 v_min p L x :=
      (hP3_nonneg_and_unit_pos v_min p hp0 hp1 L).2 hL x ((mem_unitSet3_iff L x).mpr hx0)
    have hpt : ∀ j ∈ Finset.range 3,
        hP3 v_min p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) - hP3 v_min p L x ≤
        hP3 v_min p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
          Real.log (hP3 v_min p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) /
            hP3 v_min p L (projMod3 L (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))))) := by
      intro j _
      rw [projMod3_fiber_lift]
      set a := hP3 v_min p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))
      have hy_ne0 : (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val % 3 ≠ 0 := by
        rw [← projMod3_mod3_eq L hL, projMod3_fiber_lift]; exact hx0
      have ha_pos : 0 < a :=
        (hP3_nonneg_and_unit_pos v_min p hp0 hp1 (L + 1)).2 (by omega) _ ((mem_unitSet3_iff (L + 1) _).mpr hy_ne0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hx_pos ha_pos)
      rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt ha_pos)] at hlog
      rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hx_pos)]
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ha_pos)
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have hsimp : a * (hP3 v_min p L x / a - 1) = hP3 v_min p L x - a := by field_simp [ha_ne]
      linarith
    have hsum_le := Finset.sum_le_sum hpt
    have hzero : ∑ j ∈ Finset.range 3,
        (hP3 v_min p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) - hP3 v_min p L x) = 0 := by
      rw [Finset.sum_sub_distrib]
      have havg := avgFiber3_hP3 v_min p hp0 hp1 L x; unfold avgFiber3 at havg
      have h3 : ∑ _j ∈ Finset.range 3, hP3 v_min p L x = 3 * hP3 v_min p L x := by
        simp [Finset.sum_const, Finset.card_range]
      linarith
    linarith

private lemma fwdKL3_pos_true (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ) (hL : 1 ≤ L) :
    0 < fwdKL3 1 p L := by
  have hsh_pos : 0 < shellL2P3 1 p L := by
    have h := shellL2P3_pos_all_k p hp0 hp1 (L - 1)
    simpa only [show L - 1 + 1 = L by omega] using h
  -- Find y0 with deltaYP3 1 p L y0 ≠ 0
  have hex : ∃ y0 : ZMod (3 ^ (L + 1)), deltaYP3 1 p L y0 ≠ 0 := by
    by_contra hall
    have h0 : ∀ y, deltaYP3 1 p L y = 0 := fun y => by by_contra h; exact hall ⟨y, h⟩
    have hsh0 : shellL2P3 1 p L = 0 := by
      unfold shellL2P3; rw [Finset.sum_eq_zero (fun y _ => by rw [h0 y]; ring), mul_zero]
    linarith
  rcases hex with ⟨y0, hy0_ne⟩
  have hy0_u : y0.val % 3 ≠ 0 := fun h0 => hy0_ne (deltaYP3_zero_on_mul3 1 p L hL y0 h0)
  set x0 := projMod3 L y0
  have hx0_u : x0.val % 3 ≠ 0 := by dsimp only [x0]; rw [projMod3_mod3_eq L hL y0]; exact hy0_u
  have hx0_pos : 0 < hP3 1 p L x0 :=
    (hP3_nonneg_and_unit_pos 1 p hp0 hp1 L).2 hL x0 ((mem_unitSet3_iff L x0).mpr hx0_u)
  -- Express y0 as x0.val + j0 * 3^L with j0 < 3
  have hx0_val : x0.val = y0.val % 3 ^ L := by
    dsimp only [x0]; unfold projMod3
    conv_lhs => rw [← ZMod.natCast_zmod_val y0]
    rw [map_natCast, ZMod.val_natCast]
  set j0 := y0.val / 3 ^ L
  have hj0_lt : j0 < 3 := by
    have h1 := y0.val_lt; have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
    exact Nat.div_lt_of_lt_mul (by linarith)
  have hy0_eq : ((x0.val + j0 * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) = y0 := by
    apply ZMod.val_injective (3 ^ (L + 1))
    have hdm : x0.val + j0 * 3 ^ L = y0.val := by
      rw [hx0_val]; dsimp only [j0]; have := Nat.div_add_mod y0.val (3 ^ L); linarith
    rw [hdm, ZMod.val_natCast, Nat.mod_eq_of_lt y0.val_lt]
  unfold fwdKL3; refine mul_pos (by positivity) ?_
  rw [sum_zmod_eq_sum_fiber]
  -- Each fiber sum is ≥ 0, and the x0 fiber sum is > 0 strictly!
  have hfib_nn : ∀ x : ZMod (3 ^ L),
      0 ≤ ∑ j ∈ Finset.range 3,
        hP3 1 p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
          Real.log (hP3 1 p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) /
            hP3 1 p L (projMod3 L (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))))) := by
    intro x
    by_cases hx : x.val % 3 = 0
    · rw [Finset.sum_eq_zero (fun j _ => by
        have hy : (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val % 3 = 0 := by
          rw [← projMod3_mod3_eq L hL, projMod3_fiber_lift]; exact hx
        rw [hP3_zero_on_mul3 1 p (L + 1) (by omega) _ hy, zero_mul])]
    · have hxp : 0 < hP3 1 p L x :=
        (hP3_nonneg_and_unit_pos 1 p hp0 hp1 L).2 hL x ((mem_unitSet3_iff L x).mpr hx)
      have hpt : ∀ j ∈ Finset.range 3,
          hP3 1 p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) - hP3 1 p L x ≤
          hP3 1 p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
            Real.log (hP3 1 p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) /
              hP3 1 p L (projMod3 L (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))))) := fun j _ => by
        rw [projMod3_fiber_lift]
        set a := hP3 1 p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))
        have hy : (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val % 3 ≠ 0 := by
          rw [← projMod3_mod3_eq L hL, projMod3_fiber_lift]; exact hx
        have hap : 0 < a :=
          (hP3_nonneg_and_unit_pos 1 p hp0 hp1 (L + 1)).2 (by omega) _ ((mem_unitSet3_iff (L + 1) _).mpr hy)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hxp hap)
        rw [Real.log_div (ne_of_gt hxp) (ne_of_gt hap)] at hlog
        rw [Real.log_div (ne_of_gt hap) (ne_of_gt hxp)]
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hap)
        have hsimp : a * (hP3 1 p L x / a - 1) = hP3 1 p L x - a := by field_simp [ne_of_gt hap]
        linarith
      have hsum_le := Finset.sum_le_sum hpt
      have havg := avgFiber3_hP3 1 p hp0 hp1 L x; unfold avgFiber3 at havg
      have h0 : ∑ j ∈ Finset.range 3,
          (hP3 1 p (L + 1) (((x.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) - hP3 1 p L x) = 0 := by
        rw [Finset.sum_sub_distrib]
        have h3 : ∑ _j ∈ Finset.range 3, hP3 1 p L x = 3 * hP3 1 p L x := by
          simp [Finset.sum_const, Finset.card_range]
        linarith
      linarith
  have hx0_strict : 0 < ∑ j ∈ Finset.range 3,
      hP3 1 p (L + 1) (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
        Real.log (hP3 1 p (L + 1) (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) /
          hP3 1 p L (projMod3 L (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))))) := by
    have hpt_le : ∀ j ∈ Finset.range 3,
        hP3 1 p (L + 1) (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) - hP3 1 p L x0 ≤
        hP3 1 p (L + 1) (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
          Real.log (hP3 1 p (L + 1) (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) /
            hP3 1 p L (projMod3 L (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))))) := fun j _ => by
      rw [projMod3_fiber_lift]
      set a := hP3 1 p (L + 1) (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))
      have hy : (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val % 3 ≠ 0 := by
        rw [← projMod3_mod3_eq L hL, projMod3_fiber_lift]; exact hx0_u
      have hap : 0 < a :=
        (hP3_nonneg_and_unit_pos 1 p hp0 hp1 (L + 1)).2 (by omega) _ ((mem_unitSet3_iff (L + 1) _).mpr hy)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hx0_pos hap)
      rw [Real.log_div (ne_of_gt hx0_pos) (ne_of_gt hap)] at hlog
      rw [Real.log_div (ne_of_gt hap) (ne_of_gt hx0_pos)]
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hap)
      have hsimp : a * (hP3 1 p L x0 / a - 1) = hP3 1 p L x0 - a := by field_simp [ne_of_gt hap]
      linarith
    have hj0_strict :
        hP3 1 p (L + 1) (((x0.val + j0 * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) - hP3 1 p L x0 <
        hP3 1 p (L + 1) (((x0.val + j0 * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) *
          Real.log (hP3 1 p (L + 1) (((x0.val + j0 * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) /
            hP3 1 p L (projMod3 L (((x0.val + j0 * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))))) := by
      rw [projMod3_fiber_lift, hy0_eq]
      set a := hP3 1 p (L + 1) y0
      have hap : 0 < a :=
        (hP3_nonneg_and_unit_pos 1 p hp0 hp1 (L + 1)).2 (by omega) y0 ((mem_unitSet3_iff (L + 1) y0).mpr hy0_u)
      have hne_ratio : hP3 1 p L x0 / a ≠ 1 := by
        intro h1
        have heq : hP3 1 p L x0 = a := (div_eq_one_iff_eq (ne_of_gt hap)).mp h1
        exact hy0_ne (by unfold deltaYP3; dsimp only [x0, a] at heq; linarith)
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hx0_pos hap) hne_ratio
      rw [Real.log_div (ne_of_gt hx0_pos) (ne_of_gt hap)] at hlog
      rw [Real.log_div (ne_of_gt hap) (ne_of_gt hx0_pos)]
      have hmul := mul_lt_mul_of_pos_left hlog hap
      have hsimp : a * (hP3 1 p L x0 / a - 1) = hP3 1 p L x0 - a := by field_simp [ne_of_gt hap]
      linarith
    have hsum_lt := Finset.sum_lt_sum hpt_le ⟨j0, Finset.mem_range.mpr hj0_lt, hj0_strict⟩
    have havg := avgFiber3_hP3 1 p hp0 hp1 L x0; unfold avgFiber3 at havg
    have h0 : ∑ j ∈ Finset.range 3,
        (hP3 1 p (L + 1) (((x0.val + j * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) - hP3 1 p L x0) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h3 : ∑ _j ∈ Finset.range 3, hP3 1 p L x0 = 3 * hP3 1 p L x0 := by
        simp [Finset.sum_const, Finset.card_range]
      linarith
    linarith
  have hle := Finset.single_le_sum (fun x _ => hfib_nn x) (Finset.mem_univ x0)
  linarith

private lemma shannonHU3_le_log_unitL2P3 (v_min : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) (hL : 1 ≤ L) :
    shannonHU3 v_min p L ≤ Real.log (unitL2P3 v_min p L) ∧
      Real.log (unitL2P3 v_min p L) ≤ unitL2P3 v_min p L - 1 := by
  set M := unitL2P3 v_min p L
  have h1_mem : (1 : ZMod (3 ^ L)) ∈ unitSet3 L := by
    have := two_pow_mem_unitSet3 L 0 hL; simpa only [pow_zero] using this
  have hM_pos : 0 < M := by
    unfold M unitL2P3
    refine mul_pos (by positivity) ?_
    have hz1 : 0 < zP3 v_min p L 1 := by
      unfold zP3; exact mul_pos (by norm_num) ((hP3_nonneg_and_unit_pos v_min p hp0 hp1 L).2 hL 1 h1_mem)
    have hle : zP3 v_min p L 1 ^ 2 ≤ ∑ u ∈ unitSet3 L, zP3 v_min p L u ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) h1_mem
    have hsq : 0 < zP3 v_min p L 1 ^ 2 := sq_pos_of_pos hz1
    linarith
  have hpt : ∀ u ∈ unitSet3 L,
      zP3 v_min p L u * Real.log (zP3 v_min p L u) - zP3 v_min p L u * Real.log M ≤
        zP3 v_min p L u ^ 2 / M - zP3 v_min p L u := by
    intro u hu
    have hz_pos : 0 < zP3 v_min p L u := by
      unfold zP3; exact mul_pos (by norm_num) ((hP3_nonneg_and_unit_pos v_min p hp0 hp1 L).2 hL u hu)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hz_pos hM_pos)
    rw [Real.log_div (ne_of_gt hz_pos) (ne_of_gt hM_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hz_pos)
    have hR : zP3 v_min p L u * (zP3 v_min p L u / M - 1) = zP3 v_min p L u ^ 2 / M - zP3 v_min p L u := by
      ring
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum
  have hsc : (0 : ℝ) ≤ ((2 * 3 ^ (L - 1) : ℕ) : ℝ)⁻¹ := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum hsc
  have hsum_z := sum_zP3_unit_eq v_min p hp0 hp1 L hL
  have hcard_ne : ((2 * 3 ^ (L - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hLHS : ((2 * 3 ^ (L - 1) : ℕ) : ℝ)⁻¹ *
        (∑ u ∈ unitSet3 L, zP3 v_min p L u * Real.log (zP3 v_min p L u) -
          (∑ u ∈ unitSet3 L, zP3 v_min p L u) * Real.log M) =
      shannonHU3 v_min p L - Real.log M := by
    unfold shannonHU3; rw [hsum_z, mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  have hRHS : ((2 * 3 ^ (L - 1) : ℕ) : ℝ)⁻¹ *
        ((∑ u ∈ unitSet3 L, zP3 v_min p L u ^ 2) / M - ∑ u ∈ unitSet3 L, zP3 v_min p L u) = 0 := by
    have hM_def : M = ((2 * 3 ^ (L - 1) : ℕ) : ℝ)⁻¹ * ∑ u ∈ unitSet3 L, zP3 v_min p L u ^ 2 := rfl
    rw [hsum_z, mul_sub, ← mul_div_assoc, ← hM_def, div_self (ne_of_gt hM_pos),
      inv_mul_cancel₀ hcard_ne, sub_self]
  exact ⟨by linarith, Real.log_le_sub_one_of_pos hM_pos⟩

private lemma hP3_uFix3_spike_lb (v_min : ℕ) (hv : v_min ≤ 2) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ N : ℕ, (3 * p) ^ N ≤ hP3 v_min p N (uFix3 v_min N) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hfix_branch : ∀ N : ℕ, branchEmbThree v_min N (uFix3 v_min N) = uFix3 v_min (N + 1) := by
    intro N
    unfold branchEmbThree uFix3
    interval_cases v_min
    · -- v_min = 0: (3 * ((3^N - 1)/2) + 1) = (3^(N+1) - 1)/2
      simp only [pow_zero, one_mul]
      have hoddN := three_pow_odd N
      have hoddS := three_pow_odd (N + 1)
      have hltN : (3 ^ N - 1) / 2 < 3 ^ N := by have : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by decide); omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltN]
      have heq : 3 * ((3 ^ N - 1) / 2) + 1 = (3 ^ (N + 1) - 1) / 2 := by
        have h1 : 2 * ((3 ^ N - 1) / 2) = 3 ^ N - 1 := by omega
        have h2 : 2 * ((3 ^ (N + 1) - 1) / 2) = 3 ^ (N + 1) - 1 := by omega
        have h3 : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
        have hge : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by decide)
        omega
      rw [heq]
    · -- v_min = 1: inv2 * (3 * (3^N - 1) + 1) = 3^(N+1) - 1 (= -1)
      simp only [pow_one]
      have hgeN : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by decide)
      have hltN : 3 ^ N - 1 < 3 ^ N := by omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltN]
      apply (isUnit_two_zmod3 (N + 1)).mul_left_cancel
      rw [← mul_assoc, two_mul_inv2Three, one_mul]
      have hgeS : 1 ≤ 3 ^ (N + 1) := Nat.one_le_pow (N + 1) 3 (by decide)
      have h3 : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
      have hcast1 : ((3 * (3 ^ N - 1) + 1 : ℕ) : ZMod (3 ^ (N + 1))) = -2 := by
        have hnat : 3 * (3 ^ N - 1) + 1 + 2 = 3 ^ (N + 1) := by omega
        have hc : ((3 * (3 ^ N - 1) + 1 + 2 : ℕ) : ZMod (3 ^ (N + 1))) = 0 := by
          rw [hnat, ZMod.natCast_self]
        rw [Nat.cast_add, Nat.cast_ofNat] at hc
        linear_combination hc
      have hcast2 : ((3 ^ (N + 1) - 1 : ℕ) : ZMod (3 ^ (N + 1))) = -1 := by
        have hnat : (3 ^ (N + 1) - 1) + 1 = 3 ^ (N + 1) := by omega
        have hc : (((3 ^ (N + 1) - 1) + 1 : ℕ) : ZMod (3 ^ (N + 1))) = 0 := by
          rw [hnat, ZMod.natCast_self]
        rw [Nat.cast_add, Nat.cast_one] at hc
        linear_combination hc
      rw [hcast1, hcast2]; ring
    · -- v_min = 2: inv2^2 * (3 * 1 + 1) = 1
      change (inv2Three (N + 1)) ^ 2 * ((3 * (1 : ZMod (3 ^ N)).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) = 1
      apply ((isUnit_two_zmod3 (N + 1)).pow 2).mul_left_cancel
      rw [← mul_assoc, ← mul_pow, two_mul_inv2Three, one_pow, one_mul]
      cases N with
      | zero =>
        have h1 : (1 : ZMod (3 ^ 0)).val = 0 := by decide
        rw [h1]; decide
      | succ m =>
        have h1 : (1 : ZMod (3 ^ (m + 1))).val = 1 := by
          have hlt : 1 < 3 ^ (m + 1) := by
            have hge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
            rw [pow_succ']; omega
          have h1c : (1 : ZMod (3 ^ (m + 1))) = ((1 : ℕ) : ZMod (3 ^ (m + 1))) := by norm_num
          rw [h1c, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [h1]; norm_num
  intro N; induction N with
  | zero => change (1 : ℝ) ≤ 1; rfl
  | succ N ih =>
    change (3 * p) ^ (N + 1) ≤ liftEP3 v_min p N (resolventP3 q N (hP3 v_min p N)) (uFix3 v_min (N + 1))
    rw [← hfix_branch N, liftEP3_branchEmbThree_a0]
    have hres_ge : hP3 v_min p N (uFix3 v_min N) ≤ resolventP3 q N (hP3 v_min p N) (uFix3 v_min N) := by
      have hres := resolventP3_eq q hq0 hq1 N (hP3 v_min p N) (uFix3 v_min N)
      have hres_nn : 0 ≤ resolventP3 q N (hP3 v_min p N) (t4Map3 N (uFix3 v_min N)) := by
        unfold resolventP3
        refine mul_nonneg (le_of_lt (inv_pos.mpr (one_sub_q_sq_pow_pos q hq0 hq1 N)))
          (Finset.sum_nonneg (fun r _ => mul_nonneg (pow_nonneg (sq_nonneg q) r)
            ((hP3_nonneg_and_unit_pos v_min p hp0 hp1 N).1 _)))
      nlinarith [sq_nonneg q]
    rw [pow_succ' (3 * p) N]
    exact mul_le_mul_of_nonneg_left (le_trans ih hres_ge) (by linarith)

/-- **Theorem 1.1 (`[MF1]` Exact All-`v_min`, All-`p ∈ (0, 1)` `L log L(ℤ_3)` Entropy Bridge,
`fwdKL3` Telescoping, `L log L ≤ log(L^2) ≤ χ^2` Bloch-to-Entropy Knockout, & Exact All-`s > 1`
`L^s` Integrability Phase Transition)**:
1. **Exact `L log L(ℤ_3)` Bridge (`∀ v_min, ∀ p ∈ (0, 1), ∀ L ≥ 1`)**:
   `shannonHZ3 v_min p L = shannonHU3 v_min p L + Real.log (3 / 2)`, exact level-`1` closed form,
   and exact `p = 1/2` (`γ = 1`) values `shannonHZ3 v_min (1/2) 1 = (2/3) log 2` &
   `shannonHU3 v_min (1/2) 1 = (5/3) log 2 - log 3`;
2. **Exact Martingale Forward-KL Decomposition & Telescoping (`∀ v_min, ∀ p ∈ (0, 1), ∀ L ≥ 1`)**:
   `shannonHZ3 (L + 1) - shannonHZ3 L = fwdKL3 L`, `shannonHU3 (L + 1) - shannonHU3 L = fwdKL3 L`,
   `0 ≤ fwdKL3 v_min p L`, strict `0 < fwdKL3 1 p L`, and exact telescoping
   `shannonHU3 v_min p N = shannonHU3 v_min p 1 + ∑ L ∈ Finset.Ico 1 N, fwdKL3 v_min p L`;
3. **Exact `L log L ≤ log(L^2) ≤ χ^2` Bridge & Geometric `shellL2P3` ⇒ Uniform Entropy Knockout**:
   `shannonHU3 v_min p N ≤ Real.log (unitL2P3 v_min p N) ≤ unitL2P3 v_min p N - 1`, exact Pythagorean
   `unitL2P3` expansion, and whenever `∀ k ≥ 1, shellL2P3 v_min p (k + 1) ≤ ρ * shellL2P3 v_min p k`
   with `0 ≤ ρ < 1`, `∀ N ≥ 1, shannonHU3 v_min p N ≤ Real.log (unitL2P3 v_min p 1 + (2/3) shellL2P3 v_min p 1 / (1 - ρ))`;
4. **Exact All-`s ≥ 1` `L^s` Integrability Phase Transition (`∀ v_min ≤ 2, ∀ p ∈ (0, 1)`)**:
   `((3 : ℝ) ^ (s - 1) * p ^ s) ^ N ≤ ((3 ^ N : ℝ)⁻¹) * ∑ x, (hP3 v_min p N x) ^ s` (so at `p = 1/2, s = 3`,
   `E[h_N^3] ≥ (9/8)^N → +∞` exponentially!), while the fixed-point spike's `L log L` contribution
   `((3 ^ N : ℝ)⁻¹) * ((3 * p) ^ N * Real.log ((3 * p) ^ N)) = p ^ N * (N * Real.log (3 * p))`! -/
theorem exact_all_vmin_all_p_LlogL_entropy_bridge_fwdKL_telescoping_and_Ls_phase_transition :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (L : ℕ), 1 ≤ L →
      shannonHZ3 v_min p L = shannonHU3 v_min p L + Real.log (3 / 2) ∧
      shannonHU3 v_min p 1 =
        ((1 - p) / (2 - p)) * Real.log (2 * (1 - p) / (2 - p)) +
        (1 / (2 - p)) * Real.log (2 / (2 - p))) ∧
    (∀ v_min : ℕ,
      shannonHZ3 v_min (1 / 2) 1 = (2 / 3 : ℝ) * Real.log 2 ∧
      shannonHU3 v_min (1 / 2) 1 = (5 / 3 : ℝ) * Real.log 2 - Real.log 3) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (L : ℕ), 1 ≤ L →
      shannonHZ3 v_min p (L + 1) - shannonHZ3 v_min p L = fwdKL3 v_min p L ∧
      shannonHU3 v_min p (L + 1) - shannonHU3 v_min p L = fwdKL3 v_min p L ∧
      0 ≤ fwdKL3 v_min p L ∧
      (v_min = 1 → 0 < fwdKL3 1 p L)) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ), 1 ≤ N →
      shannonHU3 v_min p N = shannonHU3 v_min p 1 + ∑ L ∈ Finset.Ico 1 N, fwdKL3 v_min p L ∧
      shannonHU3 v_min p N ≤ Real.log (unitL2P3 v_min p N) ∧
      Real.log (unitL2P3 v_min p N) ≤ unitL2P3 v_min p N - 1 ∧
      unitL2P3 v_min p N = unitL2P3 v_min p 1 + (2 / 3 : ℝ) * ∑ k ∈ Finset.Ico 1 N, shellL2P3 v_min p k) ∧
    (∀ (v_min : ℕ) (p ρ : ℝ), 0 < p → p < 1 → 0 ≤ ρ → ρ < 1 →
      (∀ k : ℕ, 1 ≤ k → shellL2P3 v_min p (k + 1) ≤ ρ * shellL2P3 v_min p k) →
      ∀ (N : ℕ), 1 ≤ N →
        unitL2P3 v_min p N ≤ unitL2P3 v_min p 1 + (2 / 3 : ℝ) * shellL2P3 v_min p 1 / (1 - ρ) ∧
        shannonHU3 v_min p N ≤
          Real.log (unitL2P3 v_min p 1 + (2 / 3 : ℝ) * shellL2P3 v_min p 1 / (1 - ρ))) ∧
    (∀ (v_min : ℕ), v_min ≤ 2 → ∀ (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ),
      (3 * p) ^ N ≤ hP3 v_min p N (uFix3 v_min N) ∧
      (∀ s : ℝ, 1 ≤ s →
        ((3 : ℝ) ^ (s - 1) * p ^ s) ^ N ≤
          ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), (hP3 v_min p N x) ^ s) ∧
      ((3 ^ N : ℝ)⁻¹) * ((3 * p) ^ N * Real.log ((3 * p) ^ N)) = p ^ N * ((N : ℝ) * Real.log (3 * p))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v_min p hp0 hp1 L hL
    exact ⟨shannonHZ3_eq_shannonHU3_add_log v_min p hp0 hp1 L hL,
      shannonHU3_level_one v_min p hp0 hp1⟩
  · intro v_min
    have hU1 := shannonHU3_level_one v_min (1 / 2) (by norm_num) (by norm_num)
    have hZ1 := shannonHZ3_eq_shannonHU3_add_log v_min (1 / 2) (by norm_num) (by norm_num) 1 (by decide)
    have hU1' : shannonHU3 v_min (1 / 2) 1 = (5 / 3 : ℝ) * Real.log 2 - Real.log 3 := by
      rw [hU1]
      have e1 : (2 * (1 - (1 / 2 : ℝ)) / (2 - 1 / 2)) = 2 / 3 := by norm_num
      have e2 : (2 / (2 - (1 / 2 : ℝ))) = 4 / 3 := by norm_num
      rw [e1, e2, Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hZ1' : shannonHZ3 v_min (1 / 2) 1 = (2 / 3 : ℝ) * Real.log 2 := by
      rw [hZ1, hU1', Real.log_div (by norm_num) (by norm_num)]; ring
    exact ⟨hZ1', hU1'⟩
  · intro v_min p hp0 hp1 L hL
    have hZ := shannonHZ3_succ_sub_eq_fwdKL3 v_min p hp0 hp1 L hL
    have hU : shannonHU3 v_min p (L + 1) - shannonHU3 v_min p L = fwdKL3 v_min p L := by
      have h1 := shannonHZ3_eq_shannonHU3_add_log v_min p hp0 hp1 (L + 1) (by omega)
      have h2 := shannonHZ3_eq_shannonHU3_add_log v_min p hp0 hp1 L hL
      linarith
    exact ⟨hZ, hU, fwdKL3_nonneg v_min p hp0 hp1 L hL, fun _ => fwdKL3_pos_true p hp0 hp1 L hL⟩
  · intro v_min p hp0 hp1 N hN
    have htele : shannonHU3 v_min p N = shannonHU3 v_min p 1 + ∑ L ∈ Finset.Ico 1 N, fwdKL3 v_min p L := by
      induction N with
      | zero => omega
      | succ N ih =>
        cases N with
        | zero => simp
        | succ m =>
          have hm1 : 1 ≤ m + 1 := by omega
          rw [Finset.sum_Ico_succ_top hm1, ← add_assoc, ← ih hm1]
          have h1 := shannonHZ3_eq_shannonHU3_add_log v_min p hp0 hp1 (m + 2) (by omega)
          have h2 := shannonHZ3_eq_shannonHU3_add_log v_min p hp0 hp1 (m + 1) hm1
          have h3 := shannonHZ3_succ_sub_eq_fwdKL3 v_min p hp0 hp1 (m + 1) hm1
          linarith
    have hlog := shannonHU3_le_log_unitL2P3 v_min p hp0 hp1 N hN
    exact ⟨htele, hlog.1, hlog.2, unitL2P3_telescoping v_min p hp0 hp1 N hN⟩
  · intro v_min p ρ hp0 hp1 hρ0 hρ1 hstep N hN
    have hgeom : ∀ k : ℕ, 1 ≤ k → shellL2P3 v_min p k ≤ ρ ^ (k - 1) * shellL2P3 v_min p 1 := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := hstep (m + 1) (by omega)
        have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) hρ0
        rw [Nat.add_sub_cancel] at h2 ⊢
        rw [pow_succ' ρ m]; linarith
    have hsh1_nn : 0 ≤ shellL2P3 v_min p 1 := by
      unfold shellL2P3; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hsum_bd : ∑ k ∈ Finset.Ico 1 N, shellL2P3 v_min p k ≤ shellL2P3 v_min p 1 / (1 - ρ) := by
      calc ∑ k ∈ Finset.Ico 1 N, shellL2P3 v_min p k
          ≤ ∑ k ∈ Finset.Ico 1 N, ρ ^ (k - 1) * shellL2P3 v_min p 1 :=
            Finset.sum_le_sum (fun k hk => hgeom k (Finset.mem_Ico.mp hk).1)
        _ = (∑ k ∈ Finset.Ico 1 N, ρ ^ (k - 1)) * shellL2P3 v_min p 1 := by rw [← Finset.sum_mul]
        _ ≤ (1 - ρ)⁻¹ * shellL2P3 v_min p 1 := by
            refine mul_le_mul_of_nonneg_right ?_ hsh1_nn
            have hgeo_sum : (1 - ρ) * ∑ k ∈ Finset.Ico 1 N, ρ ^ (k - 1) = 1 - ρ ^ (N - 1) := by
              clear hgeom hstep
              induction N with
              | zero => omega
              | succ N ih =>
                cases N with
                | zero => simp
                | succ m =>
                  rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega),
                    Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ ρ m]; ring
            have h1ρ : 0 < 1 - ρ := by linarith
            have hpow_nn : 0 ≤ ρ ^ (N - 1) := pow_nonneg hρ0 _
            have hle1 : (1 - ρ) * ∑ k ∈ Finset.Ico 1 N, ρ ^ (k - 1) ≤ 1 := by linarith
            have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt (inv_pos.mpr h1ρ))
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1ρ), one_mul, mul_one] at hmul; exact hmul
        _ = shellL2P3 v_min p 1 / (1 - ρ) := by ring
    have hL2_le : unitL2P3 v_min p N ≤ unitL2P3 v_min p 1 + (2 / 3 : ℝ) * shellL2P3 v_min p 1 / (1 - ρ) := by
      rw [unitL2P3_telescoping v_min p hp0 hp1 N hN]
      have := mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hmul_div : (2 / 3 : ℝ) * (shellL2P3 v_min p 1 / (1 - ρ)) =
          (2 / 3 : ℝ) * shellL2P3 v_min p 1 / (1 - ρ) := by ring
      linarith
    have hL2_pos : 0 < unitL2P3 v_min p N := by
      have h1_mem : (1 : ZMod (3 ^ N)) ∈ unitSet3 N := by
        have := two_pow_mem_unitSet3 N 0 hN; simpa only [pow_zero] using this
      unfold unitL2P3; refine mul_pos (by positivity) ?_
      have hz1 : 0 < zP3 v_min p N 1 := by
        unfold zP3; exact mul_pos (by norm_num) ((hP3_nonneg_and_unit_pos v_min p hp0 hp1 N).2 hN 1 h1_mem)
      have hle := Finset.single_le_sum (f := fun u => zP3 v_min p N u ^ 2) (fun _ _ => sq_nonneg _) h1_mem
      have := sq_pos_of_pos hz1; linarith
    exact ⟨hL2_le, le_trans (shannonHU3_le_log_unitL2P3 v_min p hp0 hp1 N hN).1 (Real.log_le_log hL2_pos hL2_le)⟩
  · intro v_min hv p hp0 hp1 N
    have hsp := hP3_uFix3_spike_lb v_min hv p hp0 hp1 N
    refine ⟨hsp, ?_, ?_⟩
    · intro s hs
      have hterm_le : ((3 * p) ^ N) ^ s ≤ (hP3 v_min p N (uFix3 v_min N)) ^ s :=
        Real.rpow_le_rpow (by positivity) hsp (by linarith)
      have hsum_ge : (hP3 v_min p N (uFix3 v_min N)) ^ s ≤
          ∑ x : ZMod (3 ^ N), (hP3 v_min p N x) ^ s :=
        Finset.single_le_sum (fun x _ => Real.rpow_nonneg ((hP3_nonneg_and_unit_pos v_min p hp0 hp1 N).1 x) s)
          (Finset.mem_univ _)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hterm_le hsum_ge) (by positivity : (0 : ℝ) ≤ ((3 ^ N : ℝ)⁻¹))
      have heq : ((3 ^ N : ℝ)⁻¹) * ((3 * p) ^ N) ^ s = ((3 : ℝ) ^ (s - 1) * p ^ s) ^ N := by
        rw [← Real.rpow_natCast (3 * p) N, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * p),
          mul_comm (N : ℝ) s, Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * p), Real.rpow_natCast,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hp0), mul_pow,
          ← inv_pow, ← mul_assoc, ← mul_pow]
        have h3s : (3 : ℝ)⁻¹ * (3 : ℝ) ^ s = (3 : ℝ) ^ (s - 1) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]; ring
        rw [← mul_pow, h3s]
      linarith
    · rw [Real.log_pow, mul_pow]
      have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h3ne]


/-!
## Section 2: Formal Barrier `#51` (`[ME1]`) — Exact `3`-Jump Defect Sharp All-`p` `L^2_0` Limit
## `‖T_k|_{L^2_0}‖_2^2 → Λ_1(p) = 3(1+q^2)(1+q^4)/((1+q)^2(1+q^2+q^4)) > 1` & All-`r` Expansion
-/

/-- Exact `1`-step signed `TRUE` (`v_min = 1`) transfer operator `T_N = liftEP3 1 p N ∘ resolventP3 (1-p) N`. -/
noncomputable def stepOp3 (p : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ (N + 1)) → ℝ :=
  liftEP3 1 p N (resolventP3 (1 - p) N f)

/-- Exact `r`-step iterate of `stepOp3` from `ZMod (3 ^ N)` to `ZMod (3 ^ (N + r))`. -/
noncomputable def stepOp3Iter (p : ℝ) (N : ℕ) :
    (r : ℕ) → (ZMod (3 ^ N) → ℝ) → (ZMod (3 ^ (N + r)) → ℝ)
  | 0, f => f
  | r + 1, f => stepOp3 p (N + r) (stepOp3Iter p N r f)

/-- Cast-free `r`-step iterate of `stepOp3` starting on `ZMod (3 ^ (N + 1))` to `ZMod (3 ^ (N + r + 1))`. -/
noncomputable def stepOp3IterSucc (p : ℝ) (N : ℕ) :
    (r : ℕ) → (ZMod (3 ^ (N + 1)) → ℝ) → (ZMod (3 ^ (N + r + 1)) → ℝ)
  | 0, f => f
  | r + 1, f => stepOp3 p (N + r + 1) (stepOp3IterSucc p N r f)

/-- Exact sharp `1`-step `L^2_0` operator norm squared `Λ_1(p) = 3(1+q^2)(1+q^4)/((1+q)^2(1+q^2+q^4))`. -/
noncomputable def barrier51NormSq (p : ℝ) : ℝ :=
  3 * (1 + (1 - p) ^ 2) * (1 + (1 - p) ^ 4) /
    ((2 - p) ^ 2 * (1 + (1 - p) ^ 2 + (1 - p) ^ 4))

/-- Exact inverse of the full-cycle `T_4`-enumeration `r ↦ T_4^[r](0)` on `ZMod (3 ^ (k + 1))`. -/
noncomputable def t4Idx (k : ℕ) : ZMod (3 ^ (k + 1)) → Fin (3 ^ (k + 1)) :=
  Function.surjInv (t4Iter3_zero_bijective (k + 1)).2

/-- Zero-`ℂ` `3`-value `T_4`-cycle block sign function `sigT4 k ∈ {+1, -1, 0}` on `ZMod (3 ^ (k + 1))`. -/
noncomputable def sigT4 (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  if (t4Idx k x).val < 3 ^ k then 1
  else if (t4Idx k x).val < 2 * 3 ^ k then -1
  else 0

/-- Universal `p`-independent `L^2_0` Barrier `#51` witness `1_{S_1 ∪ S_2} · sigT4 k`. -/
noncomputable def barrier51Witness (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  (if x.val % 3 = 0 then 0 else 1) * sigT4 k x

/-- Exact `3`-periodic bulk resolvent profile solving `(I - q^2 T_4) uBulkUnit51 = 1_{S_1 ∪ S_2}`. -/
noncomputable def uBulkUnit51 (p : ℝ) (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  let q := 1 - p
  (1 - q ^ 6)⁻¹ *
    (if x.val % 3 = 0 then q ^ 2 * (1 + q ^ 2)
     else if x.val % 3 = 1 then 1 + q ^ 2
     else 1 + q ^ 4)

/-- Approximate resolvent `uApprox51 p k = uBulkUnit51 p k · sigT4 k` with exact `3`-point jump defect. -/
noncomputable def uApprox51 (p : ℝ) (k : ℕ) (x : ZMod (3 ^ (k + 1))) : ℝ :=
  uBulkUnit51 p k x * sigT4 k x

private lemma stepOp3_zero (p : ℝ) (N : ℕ) (y : ZMod (3 ^ (N + 1))) :
    stepOp3 p N (fun _ => 0) y = 0 := by
  unfold stepOp3 liftEP3 resolventP3
  simp only [mul_zero, Finset.sum_const_zero]
  split_ifs <;> ring

private lemma stepOp3Iter_zero (p : ℝ) (N r : ℕ) (y : ZMod (3 ^ (N + r))) :
    stepOp3Iter p N r (fun _ => 0) y = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change stepOp3 p (N + r) (stepOp3Iter p N r (fun _ => 0)) y = 0
    have hfun : stepOp3Iter p N r (fun _ => 0) = fun _ => 0 := funext ih
    rw [hfun]; exact stepOp3_zero p (N + r) y

private lemma avgFiber3_stepOp3 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ (N + 1))) :
    avgFiber3 (N + 1) (stepOp3 p (N + 1) f) x = stepOp3 p N (avgFiber3 N f) x := by
  unfold stepOp3
  rw [avgFiber3_liftEP3 1 p N]
  congr 1; funext z
  exact avgFiber3_resolventP3 (1 - p) (by linarith) (by linarith) N f z

private lemma avgFiber3_stepOp3IterSucc (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N r : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ) (x : ZMod (3 ^ (N + r))) :
    avgFiber3 (N + r) (stepOp3IterSucc p N r f) x = stepOp3Iter p N r (avgFiber3 N f) x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change avgFiber3 (N + r + 1) (stepOp3 p (N + r + 1) (stepOp3IterSucc p N r f)) x =
      stepOp3 p (N + r) (stepOp3Iter p N r (avgFiber3 N f)) x
    rw [avgFiber3_stepOp3 p hp0 hp1 (N + r)]
    congr 1; funext z; exact ih z

private lemma projMod3_stepOp3 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 2))) :
    stepOp3 p (N + 1) (fun x => f (projMod3 N x)) y = stepOp3 p N f (projMod3 (N + 1) y) := by
  unfold stepOp3
  have hres : resolventP3 (1 - p) (N + 1) (fun x => f (projMod3 N x)) =
      fun x => resolventP3 (1 - p) N f (projMod3 N x) :=
    funext (projMod3_resolventP3 (1 - p) (by linarith) (by linarith) N f)
  rw [hres]
  exact projMod3_liftEP3 1 p N hN (resolventP3 (1 - p) N f) y

private lemma projMod3Le_comp_projMod3 {N M : ℕ} (h : N ≤ M) (y : ZMod (3 ^ (M + 1))) :
    projMod3Le h (projMod3 M y) = projMod3Le (Nat.le_succ_of_le h) y := by
  unfold projMod3Le projMod3
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  conv_rhs => rw [← ZMod.natCast_zmod_val y]
  simp only [map_natCast]

private lemma projMod3Le_refl (N : ℕ) (x : ZMod (3 ^ N)) :
    projMod3Le (le_refl N) x = x := by
  unfold projMod3Le
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma projMod3Le_stepOp3 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (d N : ℕ), 1 ≤ N → ∀ (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + d + 1))),
      stepOp3 p (N + d) (fun x => f (projMod3Le (Nat.le_add_right N d) x)) y =
      stepOp3 p N f (projMod3Le (Nat.add_le_add_right (Nat.le_add_right N d) 1) y) := by
  intro d; induction d with
  | zero =>
    intro N _ f y
    have hf : (fun x : ZMod (3 ^ (N + 0)) => f (projMod3Le (Nat.le_add_right N 0) x)) = f :=
      funext (fun x => congrArg f (projMod3Le_refl N x))
    rw [hf, projMod3Le_refl (N + 1) y]; rfl
  | succ d ih =>
    intro N hN f y
    have hfun : (fun x : ZMod (3 ^ (N + (d + 1))) => f (projMod3Le (Nat.le_add_right N (d + 1)) x)) =
        (fun x : ZMod (3 ^ (N + (d + 1))) =>
          (fun z : ZMod (3 ^ (N + d)) => f (projMod3Le (Nat.le_add_right N d) z)) (projMod3 (N + d) x)) :=
      funext (fun x => congrArg f (projMod3Le_comp_projMod3 (Nat.le_add_right N d) x).symm)
    rw [hfun]
    have h1 := projMod3_stepOp3 p hp0 hp1 (N + d) (by omega)
      (fun z : ZMod (3 ^ (N + d)) => f (projMod3Le (Nat.le_add_right N d) z)) y
    have h2 := ih N hN f (projMod3 (N + d + 1) y)
    have h3 : projMod3Le (Nat.add_le_add_right (Nat.le_add_right N d) 1) (projMod3 (N + d + 1) y) =
        projMod3Le (Nat.add_le_add_right (Nat.le_add_right N (d + 1)) 1) y :=
      projMod3Le_comp_projMod3 (Nat.add_le_add_right (Nat.le_add_right N d) 1) y
    exact h1.trans (h2.trans (congrArg (stepOp3 p N f) h3))

private lemma stepOp3Iter_h1Lift (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) (hL : 1 ≤ L) (r : ℕ) (y : ZMod (3 ^ (L + r))) :
    stepOp3Iter p L r (fun x => hP3 1 p 1 (projMod3Le hL x)) y =
      hP3 1 p (1 + r) (projMod3Le (Nat.add_le_add_right hL r) y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change stepOp3 p (L + r) (stepOp3Iter p L r (fun x => hP3 1 p 1 (projMod3Le hL x))) y =
      hP3 1 p (1 + (r + 1)) (projMod3Le (Nat.add_le_add_right hL (r + 1)) y)
    have hfun : stepOp3Iter p L r (fun x => hP3 1 p 1 (projMod3Le hL x)) =
        fun x => hP3 1 p (1 + r) (projMod3Le (Nat.add_le_add_right hL r) x) := funext ih
    rw [hfun]
    set d := L - 1
    have hd : 1 + r + d = L + r := by dsimp only [d]; omega
    have hstep : ∀ (M : ℕ) (hM : 1 + r + d = M) (z : ZMod (3 ^ (M + 1))),
        stepOp3 p M (fun x => hP3 1 p (1 + r) (projMod3Le (by omega) x)) z =
          hP3 1 p (1 + r + 1) (projMod3Le (by omega) z) := by
      intro M hM
      subst hM
      intro z
      simpa only [hP3, stepOp3] using projMod3Le_stepOp3 p hp0 hp1 d (1 + r) (by omega) (hP3 1 p (1 + r)) z
    exact hstep (L + r) hd y

private lemma mean_sq_projMod3Le {N M : ℕ} (h : N ≤ M) (f : ZMod (3 ^ N) → ℝ) :
    ((3 ^ M : ℝ)⁻¹) * ∑ y : ZMod (3 ^ M), f (projMod3Le h y) ^ 2 =
      ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, M = N + d := ⟨M - N, by omega⟩
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    congr 1; refine Finset.sum_congr rfl (fun x _ => by rw [projMod3Le_refl])
  | succ d ih =>
    have hstep : ∑ y : ZMod (3 ^ (N + (d + 1))), f (projMod3Le (Nat.le_add_right N (d + 1)) y) ^ 2 =
        3 * ∑ z : ZMod (3 ^ (N + d)), f (projMod3Le (Nat.le_add_right N d) z) ^ 2 := by
      change ∑ y : ZMod (3 ^ ((N + d) + 1)), f (projMod3Le (Nat.le_succ_of_le (Nat.le_add_right N d)) y) ^ 2 = _
      rw [sum_zmod_eq_sum_fiber (N + d)]
      have hpt : ∀ z : ZMod (3 ^ (N + d)),
          ∑ j ∈ Finset.range 3,
            f (projMod3Le (Nat.le_succ_of_le (Nat.le_add_right N d))
              (((z.val + j * 3 ^ (N + d) : ℕ) : ZMod (3 ^ (N + d + 1))))) ^ 2 =
          3 * f (projMod3Le (Nat.le_add_right N d) z) ^ 2 := fun z => by
        rw [Finset.sum_congr rfl (fun j _ => by
          rw [← projMod3Le_comp_projMod3 (Nat.le_add_right N d), projMod3_fiber_lift])]
        simp [Finset.sum_const, Finset.card_range]
      rw [Finset.sum_congr rfl (fun z _ => hpt z), ← Finset.mul_sum]
    rw [hstep, show N + (d + 1) = (N + d) + 1 by omega, pow_succ' (3 : ℝ) (N + d)]
    have h3 : (3 : ℝ) ^ (N + d) ≠ 0 := by positivity
    rw [← ih (Nat.le_add_right N d)]
    field_simp [h3]

private lemma sum_zmod_eq_sum_stratum0_triples (N : ℕ) (hN : 1 ≤ N) (g : ZMod (3 ^ N) → ℝ) :
    ∑ x : ZMod (3 ^ N), g x =
      ∑ x ∈ stratumSet3 N 0, (g x + g (t4Map3 N x) + g (t4Iter3 N 2 x)) := by
  have him1 : (stratumSet3 N 0).image (t4Map3 N) = stratumSet3 N 1 := by
    ext y; simp only [Finset.mem_image, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx0, rfl⟩; rw [t4Map3_mod3 N hN x]; omega
    · intro hy1
      rcases (t4Map3_bijective N).2 y with ⟨x, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [t4Map3_mod3 N hN x] at hy1; omega
  have him2 : (stratumSet3 N 0).image (t4Iter3 N 2) = stratumSet3 N 2 := by
    ext y; simp only [Finset.mem_image, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod2 : ∀ x : ZMod (3 ^ N), (t4Iter3 N 2 x).val % 3 = (x.val + 2) % 3 := fun x => by
      have h1 := t4Map3_mod3 N hN (t4Map3 N x)
      have h2 := t4Map3_mod3 N hN x
      change (t4Map3 N (t4Map3 N x)).val % 3 = (x.val + 2) % 3; omega
    constructor
    · rintro ⟨x, hx0, rfl⟩; rw [hmod2 x]; omega
    · intro hy2
      rcases (t4Iter3_bijective N 2).2 y with ⟨x, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [hmod2 x] at hy2; omega
  have hpart : (Finset.univ : Finset (ZMod (3 ^ N))) =
      (stratumSet3 N 0 ∪ stratumSet3 N 1) ∪ stratumSet3 N 2 := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, stratumSet3, Finset.mem_filter, true_and, true_iff]
    omega
  have hd01 : Disjoint (stratumSet3 N 0) (stratumSet3 N 1) := by
    rw [Finset.disjoint_left]; intro x h0 h1
    simp only [stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
  have hd012 : Disjoint (stratumSet3 N 0 ∪ stratumSet3 N 1) (stratumSet3 N 2) := by
    rw [Finset.disjoint_left]; intro x h01 h2
    simp only [Finset.mem_union, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2; omega
  rw [hpart, Finset.sum_union hd012, Finset.sum_union hd01,
    ← him1, Finset.sum_image (fun a _ b _ h => (t4Map3_bijective N).1 h),
    ← him2, Finset.sum_image (fun a _ b _ h => (t4Iter3_bijective N 2).1 h),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private lemma sum_stratum0_t4Iter3_three (N : ℕ) (hN : 1 ≤ N) (g : ZMod (3 ^ N) → ℝ) :
    ∑ x ∈ stratumSet3 N 0, g (t4Iter3 N 3 x) = ∑ x ∈ stratumSet3 N 0, g x := by
  have him : (stratumSet3 N 0).image (t4Iter3 N 3) = stratumSet3 N 0 := by
    ext y; simp only [Finset.mem_image, stratumSet3, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod3 : ∀ x : ZMod (3 ^ N), (t4Iter3 N 3 x).val % 3 = x.val % 3 := fun x => by
      have h1 := t4Map3_mod3 N hN (t4Map3 N (t4Map3 N x))
      have h2 := t4Map3_mod3 N hN (t4Map3 N x)
      have h3 := t4Map3_mod3 N hN x
      change (t4Map3 N (t4Map3 N (t4Map3 N x))).val % 3 = x.val % 3; omega
    constructor
    · rintro ⟨x, hx0, rfl⟩; rw [hmod3 x, hx0]
    · intro hy0
      rcases (t4Iter3_bijective N 3).2 y with ⟨x, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [hmod3 x] at hy0; exact hy0
  conv_rhs => rw [← him]
  exact (Finset.sum_image (fun a _ b _ h => (t4Iter3_bijective N 3).1 h)).symm

private lemma barrier51_exact_sos_upper_bound (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 1 ≤ N) (f : ZMod (3 ^ N) → ℝ)
    (hf0 : ∀ x : ZMod (3 ^ N), x.val % 3 = 0 → f x = 0) :
    ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)), stepOp3 p N f y ^ 2 ≤
      barrier51NormSq p * (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x ^ 2) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  set U := resolventP3 q N f
  set C := (1 + q ^ 4) / ((1 - q ^ 2) ^ 2 * (1 + q ^ 2 + q ^ 4))
  set r := (1 + q ^ 2) / (1 + q ^ 4)
  have h1q2 : 0 < 1 - q ^ 2 := by nlinarith
  have h1q4 : 0 < 1 + q ^ 4 := by positivity
  have h1q2' : 0 < 1 + q ^ 2 := by positivity
  have h1q24 : 0 < 1 + q ^ 2 + q ^ 4 := by positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hmod3 : ∀ x : ZMod (3 ^ N), (t4Iter3 N 3 x).val % 3 = x.val % 3 := fun x => by
    have h1 := t4Map3_mod3 N hN (t4Map3 N (t4Map3 N x))
    have h2 := t4Map3_mod3 N hN (t4Map3 N x)
    have h3 := t4Map3_mod3 N hN x
    change (t4Map3 N (t4Map3 N (t4Map3 N x))).val % 3 = x.val % 3; omega
  set u1 : ZMod (3 ^ N) → ℝ := fun x => U (t4Map3 N x)
  set v : ZMod (3 ^ N) → ℝ := fun x => U (t4Iter3 N 2 x)
  have hU_sum : ∑ x : ZMod (3 ^ N), U x ^ 2 =
      ∑ x ∈ stratumSet3 N 0, ((1 + q ^ 4) * u1 x ^ 2 + v x ^ 2) := by
    rw [sum_zmod_eq_sum_stratum0_triples N hN]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx0 : x.val % 3 = 0 := (Finset.mem_filter.mp hx).2
    have hUx : U x = q ^ 2 * u1 x := by
      have hr0 := resolventP3_eq q hq0 hq1 N f x
      rw [hf0 x hx0] at hr0; dsimp only [U, u1] at hr0 ⊢; linarith
    rw [hUx]; dsimp only [u1, v]; ring
  have hf_sum : ∑ x : ZMod (3 ^ N), f x ^ 2 =
      ∑ x ∈ stratumSet3 N 0, ((u1 x - q ^ 2 * v x) ^ 2 + (v x - q ^ 4 * u1 (t4Iter3 N 3 x)) ^ 2) := by
    rw [sum_zmod_eq_sum_stratum0_triples N hN]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx0 : x.val % 3 = 0 := (Finset.mem_filter.mp hx).2
    have hfx : f x = 0 := hf0 x hx0
    have hf1 : f (t4Map3 N x) = u1 x - q ^ 2 * v x := by
      have hr1 := resolventP3_eq q hq0 hq1 N f (t4Map3 N x)
      have h2 : t4Map3 N (t4Map3 N x) = t4Iter3 N 2 x := rfl
      rw [h2] at hr1; exact hr1.symm
    have hU3 : U (t4Iter3 N 3 x) = q ^ 2 * u1 (t4Iter3 N 3 x) := by
      have hr3 := resolventP3_eq q hq0 hq1 N f (t4Iter3 N 3 x)
      have h30 : (t4Iter3 N 3 x).val % 3 = 0 := by rw [hmod3 x, hx0]
      rw [hf0 _ h30] at hr3; dsimp only [U, u1] at hr3 ⊢; linarith
    have hf2 : f (t4Iter3 N 2 x) = v x - q ^ 4 * u1 (t4Iter3 N 3 x) := by
      have hr2 := resolventP3_eq q hq0 hq1 N f (t4Iter3 N 2 x)
      change U (t4Iter3 N 2 x) - q ^ 2 * U (t4Iter3 N 3 x) = f (t4Iter3 N 2 x) at hr2
      rw [hU3] at hr2; dsimp only [v]; linarith
    rw [hfx, hf1, hf2]; ring
  have hU_le : ∑ x : ZMod (3 ^ N), U x ^ 2 ≤ C * ∑ x : ZMod (3 ^ N), f x ^ 2 := by
    rw [hU_sum, hf_sum, Finset.mul_sum]
    have hdiff : ∑ x ∈ stratumSet3 N 0,
        (C * ((u1 x - q ^ 2 * v x) ^ 2 + (v x - q ^ 4 * u1 (t4Iter3 N 3 x)) ^ 2) -
          ((1 + q ^ 4) * u1 x ^ 2 + v x ^ 2)) =
        ∑ x ∈ stratumSet3 N 0,
          ((C * q ^ 2 / r) * (u1 x - r * v x) ^ 2 +
            (C * q ^ 4 / r) * (u1 (t4Iter3 N 3 x) - r * v x) ^ 2 +
            (C * q ^ 8 - C * q ^ 4 / r) * (u1 (t4Iter3 N 3 x) ^ 2 - u1 x ^ 2)) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only [C, r]
      have hne1 : 1 - q ^ 2 ≠ 0 := ne_of_gt h1q2
      have hne2 : 1 + q ^ 2 + q ^ 4 ≠ 0 := ne_of_gt h1q24
      have hne3 : 1 + q ^ 4 ≠ 0 := ne_of_gt h1q4
      have hne4 : 1 + q ^ 2 ≠ 0 := ne_of_gt h1q2'
      field_simp [hne1, hne2, hne3, hne4]; ring
    have htele0 : ∑ x ∈ stratumSet3 N 0,
        (C * q ^ 8 - C * q ^ 4 / r) * (u1 (t4Iter3 N 3 x) ^ 2 - u1 x ^ 2) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_stratum0_t4Iter3_three N hN (fun z => u1 z ^ 2), sub_self, mul_zero]
    have hnn : 0 ≤ ∑ x ∈ stratumSet3 N 0,
        ((C * q ^ 2 / r) * (u1 x - r * v x) ^ 2 +
          (C * q ^ 4 / r) * (u1 (t4Iter3 N 3 x) - r * v x) ^ 2) :=
      Finset.sum_nonneg (fun x _ => add_nonneg
        (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (by positivity) (sq_nonneg _)))
    rw [Finset.sum_add_distrib, htele0, add_zero] at hdiff
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hstep_sq : ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)), stepOp3 p N f y ^ 2 =
      3 * p ^ 2 * (1 + q ^ 2) * (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), U x ^ 2) := by
    unfold stepOp3; rw [sum_liftEP3_sq, pow_succ' (3 : ℝ) N]
    have h3ne : (3 : ℝ) ^ N ≠ 0 := by positivity
    dsimp only [U, q]; field_simp [h3ne]; ring
  have hconst_eq : 3 * p ^ 2 * (1 + q ^ 2) * C = barrier51NormSq p := by
    unfold barrier51NormSq; dsimp only [C, q]
    have hne1 : 1 - (1 - p) ^ 2 ≠ 0 := ne_of_gt h1q2
    have hne2 : 1 + (1 - p) ^ 2 + (1 - p) ^ 4 ≠ 0 := ne_of_gt h1q24
    have hne3 : 2 - p ≠ 0 := by linarith
    field_simp [hne1, hne2, hne3]; ring
  rw [hstep_sq, ← hconst_eq]
  have h1 := mul_le_mul_of_nonneg_left hU_le (by positivity : (0 : ℝ) ≤ (3 ^ N : ℝ)⁻¹)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 * p ^ 2 * (1 + q ^ 2))
  linarith

private lemma t4Iter3_t4Idx (k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    t4Iter3 (k + 1) (t4Idx k x).val 0 = x := by
  unfold t4Idx; exact Function.surjInv_eq (t4Iter3_zero_bijective (k + 1)).2 x

private lemma t4Idx_t4Iter3 (k r : ℕ) (hr : r < 3 ^ (k + 1)) :
    (t4Idx k (t4Iter3 (k + 1) r 0)).val = r := by
  have hinj := (t4Iter3_zero_bijective (k + 1)).1
  have heq : t4Idx k (t4Iter3 (k + 1) r 0) = ⟨r, hr⟩ := hinj (t4Iter3_t4Idx k _)
  exact congrArg Fin.val heq

private lemma t4Iter3_zero_mod3 (N r : ℕ) (hN : 1 ≤ N) :
    (t4Iter3 N r 0).val % 3 = r % 3 := by
  induction r with
  | zero => simp [t4Iter3]
  | succ r ih =>
    have hstep : t4Iter3 N (r + 1) 0 = t4Map3 N (t4Iter3 N r 0) :=
      Function.iterate_succ_apply' (t4Map3 N) r 0
    rw [hstep, t4Map3_mod3 N hN]; omega

private lemma t4Idx_t4Map3 (k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    (t4Idx k (t4Map3 (k + 1) x)).val = ((t4Idx k x).val + 1) % 3 ^ (k + 1) := by
  set r := (t4Idx k x).val
  have hx : x = t4Iter3 (k + 1) r 0 := (t4Iter3_t4Idx k x).symm
  have hnext : t4Map3 (k + 1) x = t4Iter3 (k + 1) ((r + 1) % 3 ^ (k + 1)) 0 := by
    rw [hx, ← t4Iter3_mod_period (k + 1) (r + 1) 0]
    exact (Function.iterate_succ_apply' (t4Map3 (k + 1)) r 0).symm
  rw [hnext, t4Idx_t4Iter3 k _ (Nat.mod_lt _ (by positivity))]

private lemma avgFiber3_barrier51Witness (k : ℕ) (hk : 1 ≤ k) (x : ZMod (3 ^ k)) :
    avgFiber3 k (barrier51Witness k) x = 0 := by
  unfold avgFiber3
  set y0 : ZMod (3 ^ (k + 1)) := (x.val : ZMod (3 ^ (k + 1)))
  set r0 := (t4Idx k y0).val
  have hr0_lt : r0 < 3 ^ (k + 1) := (t4Idx k y0).isLt
  have h3k_pos : 0 < 3 ^ k := pow_pos (by decide) k
  have h3s : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  have h3k_mod : 3 ^ k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  have hpt : ∀ j : ℕ, ((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
      t4Iter3 (k + 1) ((r0 + j * 3 ^ k) % 3 ^ (k + 1)) 0 := fun j => by
    have hadd : ((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
        y0 + ((j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by dsimp only [y0]; push_cast; rfl
    rw [hadd, ← t4Iter3_mul_three_pow k j y0, ← t4Iter3_t4Idx k y0, ← t4Iter3_add,
      add_comm (j * 3 ^ k) r0, t4Iter3_mod_period (k + 1) (r0 + j * 3 ^ k) 0]
  have hmod_eq : ∀ j : ℕ, (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = y0.val % 3 := fun j => by
    rw [hpt j, t4Iter3_zero_mod3 (k + 1) _ (by omega)]
    have hmod_r0 : y0.val % 3 = r0 % 3 := by
      conv_lhs => rw [← t4Iter3_t4Idx k y0]
      exact t4Iter3_zero_mod3 (k + 1) r0 (by omega)
    rw [hmod_r0, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    rw [Nat.add_mod, Nat.mul_mod, h3k_mod]; simp
  have hsig : ∀ j : ℕ, sigT4 k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
      (if (r0 + j * 3 ^ k) % 3 ^ (k + 1) < 3 ^ k then 1
       else if (r0 + j * 3 ^ k) % 3 ^ (k + 1) < 2 * 3 ^ k then -1 else 0) := fun j => by
    unfold sigT4
    rw [hpt j, t4Idx_t4Iter3 k _ (Nat.mod_lt _ (by positivity))]
  have hsum_sig : ∑ j ∈ Finset.range 3,
      sigT4 k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, hsig 0, hsig 1, hsig 2]
    by_cases h1 : r0 < 3 ^ k
    · have m0 : (r0 + 0 * 3 ^ k) % 3 ^ (k + 1) = r0 := by
        rw [Nat.zero_mul, add_zero]; exact Nat.mod_eq_of_lt hr0_lt
      have m1 : (r0 + 1 * 3 ^ k) % 3 ^ (k + 1) = r0 + 3 ^ k := by
        rw [one_mul]; exact Nat.mod_eq_of_lt (by omega)
      have m2 : (r0 + 2 * 3 ^ k) % 3 ^ (k + 1) = r0 + 2 * 3 ^ k :=
        Nat.mod_eq_of_lt (by omega)
      rw [m0, m1, m2]
      have c1a : ¬ r0 + 3 ^ k < 3 ^ k := by omega
      have c1b : r0 + 3 ^ k < 2 * 3 ^ k := by omega
      have c2a : ¬ r0 + 2 * 3 ^ k < 3 ^ k := by omega
      have c2b : ¬ r0 + 2 * 3 ^ k < 2 * 3 ^ k := by omega
      simp only [h1, c1a, c1b, c2a, c2b, ↓reduceIte]; ring
    · by_cases h2 : r0 < 2 * 3 ^ k
      · have m0 : (r0 + 0 * 3 ^ k) % 3 ^ (k + 1) = r0 := by
          rw [Nat.zero_mul, add_zero]; exact Nat.mod_eq_of_lt hr0_lt
        have m1 : (r0 + 1 * 3 ^ k) % 3 ^ (k + 1) = r0 + 3 ^ k := by
          rw [one_mul]; exact Nat.mod_eq_of_lt (by omega)
        have m2 : (r0 + 2 * 3 ^ k) % 3 ^ (k + 1) = r0 - 3 ^ k := by
          have heq : r0 + 2 * 3 ^ k = (r0 - 3 ^ k) + 3 ^ (k + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [m0, m1, m2]
        have c1a : ¬ r0 + 3 ^ k < 3 ^ k := by omega
        have c1b : ¬ r0 + 3 ^ k < 2 * 3 ^ k := by omega
        have c2a : r0 - 3 ^ k < 3 ^ k := by omega
        simp only [h1, h2, c1a, c1b, c2a, ↓reduceIte]; ring
      · have m0 : (r0 + 0 * 3 ^ k) % 3 ^ (k + 1) = r0 := by
          rw [Nat.zero_mul, add_zero]; exact Nat.mod_eq_of_lt hr0_lt
        have m1 : (r0 + 1 * 3 ^ k) % 3 ^ (k + 1) = r0 - 2 * 3 ^ k := by
          have heq : r0 + 1 * 3 ^ k = (r0 - 2 * 3 ^ k) + 3 ^ (k + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have m2 : (r0 + 2 * 3 ^ k) % 3 ^ (k + 1) = r0 - 3 ^ k := by
          have heq : r0 + 2 * 3 ^ k = (r0 - 3 ^ k) + 3 ^ (k + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [m0, m1, m2]
        have c1a : r0 - 2 * 3 ^ k < 3 ^ k := by omega
        have c2a : ¬ r0 - 3 ^ k < 3 ^ k := by omega
        have c2b : r0 - 3 ^ k < 2 * 3 ^ k := by omega
        simp only [h1, h2, c1a, c2a, c2b, ↓reduceIte]; ring
  have hsum : ∑ j ∈ Finset.range 3,
        barrier51Witness k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
      (if y0.val % 3 = 0 then (0 : ℝ) else 1) *
        ∑ j ∈ Finset.range 3, sigT4 k (((x.val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold barrier51Witness; rw [hmod_eq j]
  rw [hsum, hsum_sig, mul_zero, mul_zero]

private lemma sum_by_t4_blocks (k : ℕ) (hk : 1 ≤ k) (w : ℕ → ℝ) :
    ∑ x : ZMod (3 ^ (k + 1)), (w (x.val % 3) * sigT4 k x) ^ 2 =
      ((2 * 3 ^ (k - 1) : ℕ) : ℝ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  have hbij := t4Iter3_zero_bijective (k + 1)
  rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl), Fin.sum_univ_eq_sum_range
    (fun r => (w ((t4Iter3 (k + 1) r 0).val % 3) * sigT4 k (t4Iter3 (k + 1) r 0)) ^ 2)]
  have h3s : 3 ^ (k + 1) = 2 * 3 ^ k + 3 ^ k := by rw [pow_succ' 3 k]; ring
  have hzero_tail : ∑ r ∈ Finset.range (3 ^ (k + 1)),
        (w ((t4Iter3 (k + 1) r 0).val % 3) * sigT4 k (t4Iter3 (k + 1) r 0)) ^ 2 =
      ∑ r ∈ Finset.range (2 * 3 ^ k), w (r % 3) ^ 2 := by
    have hsplit : ∑ r ∈ Finset.range (3 ^ (k + 1)),
          (w ((t4Iter3 (k + 1) r 0).val % 3) * sigT4 k (t4Iter3 (k + 1) r 0)) ^ 2 =
        ∑ r ∈ Finset.range (2 * 3 ^ k),
          (w ((t4Iter3 (k + 1) r 0).val % 3) * sigT4 k (t4Iter3 (k + 1) r 0)) ^ 2 +
        ∑ r ∈ Finset.range (3 ^ k),
          (w ((t4Iter3 (k + 1) (2 * 3 ^ k + r) 0).val % 3) *
            sigT4 k (t4Iter3 (k + 1) (2 * 3 ^ k + r) 0)) ^ 2 := by
      have := Finset.sum_range_add
        (fun r => (w ((t4Iter3 (k + 1) r 0).val % 3) * sigT4 k (t4Iter3 (k + 1) r 0)) ^ 2)
        (2 * 3 ^ k) (3 ^ k)
      rwa [← h3s] at this
    rw [hsplit]
    have htail : ∑ r ∈ Finset.range (3 ^ k),
        (w ((t4Iter3 (k + 1) (2 * 3 ^ k + r) 0).val % 3) *
          sigT4 k (t4Iter3 (k + 1) (2 * 3 ^ k + r) 0)) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro r hr
      have hlt : 2 * 3 ^ k + r < 3 ^ (k + 1) := by have := Finset.mem_range.mp hr; omega
      unfold sigT4; rw [t4Idx_t4Iter3 k _ hlt]
      have c1 : ¬ 2 * 3 ^ k + r < 3 ^ k := by omega
      have c2 : ¬ 2 * 3 ^ k + r < 2 * 3 ^ k := by omega
      simp only [c1, c2, ↓reduceIte]; ring
    rw [htail, add_zero]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr_lt : r < 2 * 3 ^ k := Finset.mem_range.mp hr
    have hr_ltS : r < 3 ^ (k + 1) := by omega
    rw [t4Iter3_zero_mod3 (k + 1) r (by omega)]
    unfold sigT4; rw [t4Idx_t4Iter3 k r hr_ltS]
    by_cases h1 : r < 3 ^ k
    · simp only [h1, ↓reduceIte]; ring
    · simp only [h1, hr_lt, ↓reduceIte]; ring
  rw [hzero_tail]
  have h2k : 2 * 3 ^ k = 3 * (2 * 3 ^ (k - 1)) := by
    have hk3 : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ' 3 (k - 1)]
    rw [hk3]; ring
  rw [h2k]
  set M := 2 * 3 ^ (k - 1)
  clear h2k hzero_tail h3s hbij hk
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hm0 : (3 * m + 0) % 3 = 0 := by omega
    have hm1 : (3 * m + 1) % 3 = 1 := by omega
    have hm2 : (3 * m + 2) % 3 = 2 := by omega
    rw [hm0, hm1, hm2]; push_cast; ring

private lemma uBulkUnit51_resolvent_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    uBulkUnit51 p k x - (1 - p) ^ 2 * uBulkUnit51 p k (t4Map3 (k + 1) x) =
      if x.val % 3 = 0 then 0 else 1 := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hq6_lt : q ^ 6 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
  have hden : 1 - q ^ 6 ≠ 0 := by linarith
  have hnext : (t4Map3 (k + 1) x).val % 3 = (x.val + 1) % 3 := t4Map3_mod3 (k + 1) (by omega) x
  unfold uBulkUnit51
  change (1 - q ^ 6)⁻¹ * _ - q ^ 2 * ((1 - q ^ 6)⁻¹ * _) = _
  have hmod : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hn1 : (t4Map3 (k + 1) x).val % 3 = 1 := by rw [hnext]; omega
    simp only [h0, hn1, ↓reduceIte]; norm_num; ring
  · have hn2 : (t4Map3 (k + 1) x).val % 3 = 2 := by rw [hnext]; omega
    simp only [h1, hn2, ↓reduceIte]; norm_num
    field_simp [hden]; ring
  · have hn0 : (t4Map3 (k + 1) x).val % 3 = 0 := by rw [hnext]; omega
    simp only [h2, hn0, ↓reduceIte]; norm_num
    field_simp [hden]; ring

private lemma resolvent_l2_contraction (q : ℝ) (N : ℕ) (e : ZMod (3 ^ N) → ℝ) :
    (1 - q ^ 2) ^ 2 * ∑ x : ZMod (3 ^ N), e x ^ 2 ≤
      ∑ x : ZMod (3 ^ N), (e x - q ^ 2 * e (t4Map3 N x)) ^ 2 := by
  have hshift : ∑ x : ZMod (3 ^ N), e (t4Map3 N x) ^ 2 = ∑ x : ZMod (3 ^ N), e x ^ 2 :=
    Fintype.sum_bijective (t4Map3 N) (t4Map3_bijective N) _ _ (fun _ => rfl)
  have hexp : ∑ x : ZMod (3 ^ N), (e x - q ^ 2 * e (t4Map3 N x)) ^ 2 =
      (1 + q ^ 4) * ∑ x : ZMod (3 ^ N), e x ^ 2 -
        2 * q ^ 2 * ∑ x : ZMod (3 ^ N), e x * e (t4Map3 N x) := by
    have hpt : ∀ x : ZMod (3 ^ N), (e x - q ^ 2 * e (t4Map3 N x)) ^ 2 =
        e x ^ 2 + q ^ 4 * e (t4Map3 N x) ^ 2 - 2 * q ^ 2 * (e x * e (t4Map3 N x)) := fun x => by ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hshift]; ring
  have hcs : 2 * ∑ x : ZMod (3 ^ N), e x * e (t4Map3 N x) ≤
      2 * ∑ x : ZMod (3 ^ N), e x ^ 2 := by
    have hpt : ∀ x : ZMod (3 ^ N), 2 * (e x * e (t4Map3 N x)) ≤ e x ^ 2 + e (t4Map3 N x) ^ 2 :=
      fun x => by nlinarith [sq_nonneg (e x - e (t4Map3 N x))]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod (3 ^ N)))) (fun x _ => hpt x)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift] at hsum; linarith
  have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg q)
  rw [hexp]; linarith

private lemma finset_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  set A := ∑ i ∈ s, a i ^ 2
  set B := ∑ i ∈ s, b i ^ 2
  set C := ∑ i ∈ s, a i * b i
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t => by
    have hnn : 0 ≤ ∑ i ∈ s, (t * a i - b i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hexp : ∑ i ∈ s, (t * a i - b i) ^ 2 = t ^ 2 * A - 2 * t * C + B := by
      have hpt : ∀ i ∈ s, (t * a i - b i) ^ 2 = t ^ 2 * a i ^ 2 - 2 * t * (a i * b i) + b i ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  by_cases hA : A = 0
  · have hA0 : ∀ i ∈ s, a i = 0 := fun i hi =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hA i hi)
    have hC0 : C = 0 := Finset.sum_eq_zero (fun i hi => by rw [hA0 i hi, zero_mul])
    rw [hC0, hA]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hA)
    have hq := hquad (C / A)
    have hmul := mul_nonneg (le_of_lt hA_pos) hq
    have hsimp : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
      field_simp [hA]; ring
    linarith

private lemma l2_reverse_triangle {ι : Type*} (s : Finset ι) (u e : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, u i ^ 2) - Real.sqrt (∑ i ∈ s, e i ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (u i - e i) ^ 2) := by
  set U2 := ∑ i ∈ s, u i ^ 2
  set E2 := ∑ i ∈ s, e i ^ 2
  set D2 := ∑ i ∈ s, (u i - e i) ^ 2
  have hU2 : 0 ≤ U2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE2 : 0 ≤ E2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD2 : 0 ≤ D2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := finset_cauchy_schwarz_sq s u e
  have hcross : ∑ i ∈ s, u i * e i ≤ Real.sqrt U2 * Real.sqrt E2 := by
    have hsq : (∑ i ∈ s, u i * e i) ^ 2 ≤ (Real.sqrt U2 * Real.sqrt E2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hU2, Real.sq_sqrt hE2]; exact hcs
    have hnn : 0 ≤ Real.sqrt U2 * Real.sqrt E2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (∑ i ∈ s, u i * e i - Real.sqrt U2 * Real.sqrt E2)]
  have hexp : D2 = U2 - 2 * (∑ i ∈ s, u i * e i) + E2 := by
    dsimp only [D2, U2, E2]
    have hpt : ∀ i ∈ s, (u i - e i) ^ 2 = u i ^ 2 - 2 * (u i * e i) + e i ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsq_le : (Real.sqrt U2 - Real.sqrt E2) ^ 2 ≤ D2 := by
    rw [hexp, sub_sq, Real.sq_sqrt hU2, Real.sq_sqrt hE2]; linarith
  by_cases hneg : Real.sqrt U2 - Real.sqrt E2 ≤ 0
  · exact le_trans hneg (Real.sqrt_nonneg _)
  · have hpos : 0 ≤ Real.sqrt U2 - Real.sqrt E2 := by linarith
    rw [← Real.sqrt_sq hpos]; exact Real.sqrt_le_sqrt hsq_le

private lemma barrier51_three_jump_defect_lb (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt (barrier51NormSq p) -
        Real.sqrt (27 * (1 + (1 - p) ^ 2) / 2) * (1 - p) ^ 4 * (1 + (1 - p) ^ 2) /
          ((2 - p) * (1 - (1 - p) ^ 6) * Real.sqrt (3 ^ k)) ≤
      Real.sqrt
        ((((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
          (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2)) := by
  set q := 1 - p
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have h1q2 : 0 < 1 - q ^ 2 := by nlinarith
  have h1q6 : 0 < 1 - q ^ 6 := by have := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide : 6 ≠ 0); linarith
  have h1q24 : 0 < 1 + q ^ 2 + q ^ 4 := by positivity
  set f := barrier51Witness k
  set U := resolventP3 q (k + 1) f
  set Ua := uApprox51 p k
  set e : ZMod (3 ^ (k + 1)) → ℝ := fun x => Ua x - U x
  set U0 := (1 - q ^ 6)⁻¹ * (q ^ 2 * (1 + q ^ 2))
  -- Exact norms of f and Ua
  have hf_sum : ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2 = ((4 * 3 ^ (k - 1) : ℕ) : ℝ) := by
    have h := sum_by_t4_blocks k hk (fun r => if r = 0 then (0 : ℝ) else 1)
    have hL : ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2 =
        ∑ x : ZMod (3 ^ (k + 1)), ((if x.val % 3 = 0 then (0 : ℝ) else 1) * sigT4 k x) ^ 2 := rfl
    rw [hL, h]; norm_num; ring
  have hUa_sum : ∑ x : ZMod (3 ^ (k + 1)), Ua x ^ 2 =
      ((4 * 3 ^ (k - 1) : ℕ) : ℝ) * ((1 + q ^ 4) / ((1 - q ^ 2) ^ 2 * (1 + q ^ 2 + q ^ 4))) := by
    have h := sum_by_t4_blocks k hk (fun r => (1 - q ^ 6)⁻¹ *
      (if r = 0 then q ^ 2 * (1 + q ^ 2) else if r = 1 then 1 + q ^ 2 else 1 + q ^ 4))
    have hL : ∑ x : ZMod (3 ^ (k + 1)), Ua x ^ 2 =
        ∑ x : ZMod (3 ^ (k + 1)), (((1 - q ^ 6)⁻¹ *
          (if x.val % 3 = 0 then q ^ 2 * (1 + q ^ 2)
           else if x.val % 3 = 1 then 1 + q ^ 2 else 1 + q ^ 4)) * sigT4 k x) ^ 2 := rfl
    rw [hL, h]; norm_num
    have hne1 : 1 - q ^ 6 ≠ 0 := ne_of_gt h1q6
    have hne2 : 1 - q ^ 2 ≠ 0 := ne_of_gt h1q2
    have hne3 : 1 + q ^ 2 + q ^ 4 ≠ 0 := ne_of_gt h1q24
    field_simp [hne1, hne2, hne3]; ring
  -- Exact 3-jump defect sum
  have hdef_pt : ∀ x : ZMod (3 ^ (k + 1)),
      e x - q ^ 2 * e (t4Map3 (k + 1) x) =
        q ^ 2 * uBulkUnit51 p k (t4Map3 (k + 1) x) * (sigT4 k x - sigT4 k (t4Map3 (k + 1) x)) := by
    intro x
    have hUb := uBulkUnit51_resolvent_eq p hp0 hp1 k x
    have hUeq := resolventP3_eq q hq0 hq1 (k + 1) f x
    dsimp only [e, Ua, U, f, barrier51Witness, uApprox51] at hUeq ⊢
    change (uBulkUnit51 p k x * sigT4 k x - U x) -
        q ^ 2 * (uBulkUnit51 p k (t4Map3 (k + 1) x) * sigT4 k (t4Map3 (k + 1) x) - U (t4Map3 (k + 1) x)) = _
    dsimp only [q] at hUeq ⊢
    linear_combination hUb * sigT4 k x - hUeq
  have hdef_sum : ∑ x : ZMod (3 ^ (k + 1)), (e x - q ^ 2 * e (t4Map3 (k + 1) x)) ^ 2 =
      6 * q ^ 4 * U0 ^ 2 := by
    rw [Finset.sum_congr rfl (fun x _ => by rw [hdef_pt x])]
    have hbij := t4Iter3_zero_bijective (k + 1)
    rw [← Fintype.sum_bijective _ hbij _ _ (fun _ => rfl), Fin.sum_univ_eq_sum_range
      (fun r => (q ^ 2 * uBulkUnit51 p k (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)) *
        (sigT4 k (t4Iter3 (k + 1) r 0) - sigT4 k (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)))) ^ 2)]
    have h3s : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    have h3k_pos : 0 < 3 ^ k := pow_pos (by decide) k
    have h3k_mod : 3 ^ k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    set g : ℕ → ℝ := fun r =>
      (q ^ 2 * uBulkUnit51 p k (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)) *
        (sigT4 k (t4Iter3 (k + 1) r 0) - sigT4 k (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)))) ^ 2
    have hj : ∀ r : ℕ, r < 3 ^ (k + 1) →
        g r = if r = 3 ^ k - 1 then (2 * q ^ 2 * U0) ^ 2
              else if r = 2 * 3 ^ k - 1 then (-q ^ 2 * U0) ^ 2
              else if r = 3 ^ (k + 1) - 1 then (-q ^ 2 * U0) ^ 2
              else 0 := by
      intro r hr
      dsimp only [g]
      have hid1 : (t4Idx k (t4Iter3 (k + 1) r 0)).val = r := t4Idx_t4Iter3 k r hr
      have hid2 : (t4Idx k (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0))).val = (r + 1) % 3 ^ (k + 1) := by
        rw [t4Idx_t4Map3 k, hid1]
      have hnext_mod : (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)).val % 3 = (r + 1) % 3 := by
        have h1 := t4Map3_mod3 (k + 1) (by omega) (t4Iter3 (k + 1) r 0)
        have h2 := t4Iter3_zero_mod3 (k + 1) r (by omega)
        omega
      have hbulk0 : ∀ y : ZMod (3 ^ (k + 1)), y.val % 3 = 0 → uBulkUnit51 p k y = U0 := fun y hy0 => by
        unfold uBulkUnit51; dsimp only [U0, q]; simp only [hy0, ↓reduceIte]
      by_cases h1 : r = 3 ^ k - 1
      · have hr1 : (r + 1) % 3 ^ (k + 1) = 3 ^ k := by rw [h1, Nat.sub_add_cancel h3k_pos]; exact Nat.mod_eq_of_lt (by omega)
        have hm0 : (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)).val % 3 = 0 := by
          rw [hnext_mod, h1, Nat.sub_add_cancel h3k_pos, h3k_mod]
        have hs1 : sigT4 k (t4Iter3 (k + 1) r 0) = 1 := by
          unfold sigT4; rw [hid1]; simp only [show r < 3 ^ k by omega, ↓reduceIte]
        have hs2 : sigT4 k (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)) = -1 := by
          unfold sigT4; rw [hid2, hr1]
          simp only [show ¬ 3 ^ k < 3 ^ k by omega, show 3 ^ k < 2 * 3 ^ k by omega, ↓reduceIte]
        rw [hbulk0 _ hm0, hs1, hs2]; simp only [h1, ↓reduceIte]; ring
      · by_cases h2 : r = 2 * 3 ^ k - 1
        · have hr1 : (r + 1) % 3 ^ (k + 1) = 2 * 3 ^ k := by
            rw [h2, Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          have hm0 : (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)).val % 3 = 0 := by
            rw [hnext_mod, h2, Nat.sub_add_cancel (by omega), Nat.mul_mod, h3k_mod]
          have hs1 : sigT4 k (t4Iter3 (k + 1) r 0) = -1 := by
            unfold sigT4; rw [hid1]
            simp only [show ¬ r < 3 ^ k by omega, show r < 2 * 3 ^ k by omega, ↓reduceIte]
          have hs2 : sigT4 k (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)) = 0 := by
            unfold sigT4; rw [hid2, hr1]
            simp only [show ¬ 2 * 3 ^ k < 3 ^ k by omega, show ¬ 2 * 3 ^ k < 2 * 3 ^ k by omega, ↓reduceIte]
          rw [hbulk0 _ hm0, hs1, hs2]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; ring
        · by_cases h3 : r = 3 ^ (k + 1) - 1
          · have hr1 : (r + 1) % 3 ^ (k + 1) = 0 := by
              rw [h3, Nat.sub_add_cancel (by omega), Nat.mod_self]
            have hm0 : (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)).val % 3 = 0 := by
              rw [hnext_mod, h3, Nat.sub_add_cancel (by omega), h3s, Nat.mul_mod, h3k_mod]
            have hs1 : sigT4 k (t4Iter3 (k + 1) r 0) = 0 := by
              unfold sigT4; rw [hid1]
              simp only [show ¬ r < 3 ^ k by omega, show ¬ r < 2 * 3 ^ k by omega, ↓reduceIte]
            have hs2 : sigT4 k (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)) = 1 := by
              unfold sigT4; rw [hid2, hr1]; simp only [h3k_pos, ↓reduceIte]
            rw [hbulk0 _ hm0, hs1, hs2]; simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; ring
          · have hr1 : (r + 1) % 3 ^ (k + 1) = r + 1 := Nat.mod_eq_of_lt (by omega)
            have hsame : sigT4 k (t4Iter3 (k + 1) r 0) = sigT4 k (t4Map3 (k + 1) (t4Iter3 (k + 1) r 0)) := by
              unfold sigT4; rw [hid1, hid2, hr1]
              by_cases ha : r < 3 ^ k
              · have ha' : r + 1 < 3 ^ k := by omega
                simp only [ha, ha', ↓reduceIte]
              · by_cases hb : r < 2 * 3 ^ k
                · have ha' : ¬ r + 1 < 3 ^ k := by omega
                  have hb' : r + 1 < 2 * 3 ^ k := by omega
                  simp only [ha, hb, ha', hb', ↓reduceIte]
                · have ha' : ¬ r + 1 < 3 ^ k := by omega
                  have hb' : ¬ r + 1 < 2 * 3 ^ k := by omega
                  simp only [ha, hb, ha', hb', ↓reduceIte]
            rw [hsame]; simp only [h1, h2, h3, ↓reduceIte]; ring
    change ∑ r ∈ Finset.range (3 ^ (k + 1)), g r = 6 * q ^ 4 * U0 ^ 2
    rw [Finset.sum_congr rfl (fun r hr => hj r (Finset.mem_range.mp hr))]
    set a := 3 ^ k - 1
    set b := 2 * 3 ^ k - 1
    set c := 3 ^ (k + 1) - 1
    have ha_mem : a ∈ Finset.range (3 ^ (k + 1)) := Finset.mem_range.mpr (by omega)
    have hb_mem : b ∈ Finset.range (3 ^ (k + 1)) := Finset.mem_range.mpr (by omega)
    have hc_mem : c ∈ Finset.range (3 ^ (k + 1)) := Finset.mem_range.mpr (by omega)
    have hab : a ≠ b := by omega
    have hac : a ≠ c := by omega
    have hbc : b ≠ c := by omega
    have hsub : ∑ r ∈ Finset.range (3 ^ (k + 1)),
          (if r = a then (2 * q ^ 2 * U0) ^ 2
           else if r = b then (-q ^ 2 * U0) ^ 2
           else if r = c then (-q ^ 2 * U0) ^ 2 else 0) =
        ∑ r ∈ ({a, b, c} : Finset ℕ),
          (if r = a then (2 * q ^ 2 * U0) ^ 2
           else if r = b then (-q ^ 2 * U0) ^ 2
           else if r = c then (-q ^ 2 * U0) ^ 2 else 0) := by
      symm; apply Finset.sum_subset
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> assumption
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp only [hr.1, hr.2.1, hr.2.2, ↓reduceIte]
    rw [hsub, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    simp only [hab.symm, hac.symm, hbc.symm, ↓reduceIte]; ring
  -- Combine resolvent contraction + reverse triangle inequality
  have he_sq_le : ∑ x : ZMod (3 ^ (k + 1)), e x ^ 2 ≤
      (1 - q ^ 2)⁻¹ ^ 2 * (6 * q ^ 4 * U0 ^ 2) := by
    have hc := resolvent_l2_contraction q (k + 1) e
    rw [hdef_sum] at hc
    have hinv_nn : 0 ≤ (1 - q ^ 2)⁻¹ ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hc hinv_nn
    have hne : 1 - q ^ 2 ≠ 0 := ne_of_gt h1q2
    have hL : (1 - q ^ 2)⁻¹ ^ 2 * ((1 - q ^ 2) ^ 2 * ∑ x : ZMod (3 ^ (k + 1)), e x ^ 2) =
        ∑ x : ZMod (3 ^ (k + 1)), e x ^ 2 := by field_simp [hne]
    linarith
  have hrev := l2_reverse_triangle (Finset.univ : Finset (ZMod (3 ^ (k + 1)))) Ua e
  have hsub_eq : ∑ x : ZMod (3 ^ (k + 1)), (Ua x - e x) ^ 2 = ∑ x : ZMod (3 ^ (k + 1)), U x ^ 2 :=
    Finset.sum_congr rfl (fun x _ => by dsimp only [e]; ring)
  rw [hsub_eq] at hrev
  have he_sqrt_le : Real.sqrt (∑ x : ZMod (3 ^ (k + 1)), e x ^ 2) ≤
      Real.sqrt 6 * q ^ 2 * U0 / (1 - q ^ 2) := by
    have hU0_nn : 0 ≤ U0 := by dsimp only [U0]; positivity
    have hrhs_sq : (Real.sqrt 6 * q ^ 2 * U0 / (1 - q ^ 2)) ^ 2 =
        (1 - q ^ 2)⁻¹ ^ 2 * (6 * q ^ 4 * U0 ^ 2) := by
      rw [div_pow, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring
    have hrhs_nn : 0 ≤ Real.sqrt 6 * q ^ 2 * U0 / (1 - q ^ 2) := by positivity
    rw [← Real.sqrt_sq hrhs_nn, hrhs_sq]
    exact Real.sqrt_le_sqrt he_sq_le
  have hU_sqrt_ge : Real.sqrt (∑ x : ZMod (3 ^ (k + 1)), Ua x ^ 2) -
      Real.sqrt 6 * q ^ 2 * U0 / (1 - q ^ 2) ≤
      Real.sqrt (∑ x : ZMod (3 ^ (k + 1)), U x ^ 2) := by linarith
  -- Scale by √(3 * p^2 * (1 + q^2) / ∑ f^2)
  set S := 3 * p ^ 2 * (1 + q ^ 2) / ((4 * 3 ^ (k - 1) : ℕ) : ℝ)
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hratio_eq :
      (((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) f y ^ 2) /
        (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), f x ^ 2) =
      S * ∑ x : ZMod (3 ^ (k + 1)), U x ^ 2 := by
    have hstep : ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) f y ^ 2 =
        9 * p ^ 2 * (1 + q ^ 2) * ∑ x : ZMod (3 ^ (k + 1)), U x ^ 2 := by
      unfold stepOp3; exact sum_liftEP3_sq 1 p (k + 1) U
    rw [hstep, hf_sum, pow_succ' (3 : ℝ) (k + 1)]
    dsimp only [S]
    have hne1 : (3 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have hne2 : ((4 * 3 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2]; ring
  have hmain_eq : Real.sqrt S * Real.sqrt (∑ x : ZMod (3 ^ (k + 1)), Ua x ^ 2) =
      Real.sqrt (barrier51NormSq p) := by
    rw [← Real.sqrt_mul (le_of_lt hS_pos), hUa_sum]
    congr 1; unfold barrier51NormSq; dsimp only [S, q]
    have hne1 : ((4 * 3 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : 1 - (1 - p) ^ 2 ≠ 0 := ne_of_gt h1q2
    have hne3 : 1 + (1 - p) ^ 2 + (1 - p) ^ 4 ≠ 0 := ne_of_gt h1q24
    have hne4 : 2 - p ≠ 0 := by linarith
    field_simp [hne1, hne2, hne3, hne4]; ring
  have hdef_eq : Real.sqrt S * (Real.sqrt 6 * q ^ 2 * U0 / (1 - q ^ 2)) =
      Real.sqrt (27 * (1 + q ^ 2) / 2) * q ^ 4 * (1 + q ^ 2) /
        ((2 - p) * (1 - q ^ 6) * Real.sqrt (3 ^ k)) := by
    have h3k_eq : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ' (3 : ℝ) (k - 1)]
    have hsqrt_part : Real.sqrt S * Real.sqrt 6 =
        p * Real.sqrt (27 * (1 + q ^ 2) / 2) / Real.sqrt (3 ^ k) := by
      rw [← Real.sqrt_mul (le_of_lt hS_pos)]
      have hposL : 0 ≤ S * 6 := by positivity
      have hposR : 0 ≤ p * Real.sqrt (27 * (1 + q ^ 2) / 2) / Real.sqrt (3 ^ k) := by positivity
      rw [← Real.sqrt_sq hposR]
      congr 1
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      dsimp only [S]; rw [h3k_eq]; push_cast
      have hne : (3 : ℝ) ^ (k - 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    have h1q2_fac : 1 - q ^ 2 = p * (2 - p) := by dsimp only [q]; ring
    have hne_p : p ≠ 0 := ne_of_gt hp0
    have hne_2p : 2 - p ≠ 0 := by linarith
    have hne_1q6 : 1 - q ^ 6 ≠ 0 := ne_of_gt h1q6
    have hne_s3k : Real.sqrt (3 ^ k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    calc Real.sqrt S * (Real.sqrt 6 * q ^ 2 * U0 / (1 - q ^ 2))
        = (Real.sqrt S * Real.sqrt 6) * (q ^ 2 * U0 / (1 - q ^ 2)) := by ring
      _ = (p * Real.sqrt (27 * (1 + q ^ 2) / 2) / Real.sqrt (3 ^ k)) *
            (q ^ 2 * ((1 - q ^ 6)⁻¹ * (q ^ 2 * (1 + q ^ 2))) / (p * (2 - p))) := by
              rw [hsqrt_part, h1q2_fac]
      _ = Real.sqrt (27 * (1 + q ^ 2) / 2) * q ^ 4 * (1 + q ^ 2) /
            ((2 - p) * (1 - q ^ 6) * Real.sqrt (3 ^ k)) := by
              field_simp [hne_p, hne_2p, hne_1q6, hne_s3k]
  have hscaled := mul_le_mul_of_nonneg_left hU_sqrt_ge (Real.sqrt_nonneg S)
  rw [mul_sub, hmain_eq, hdef_eq, ← Real.sqrt_mul (le_of_lt hS_pos), ← hratio_eq] at hscaled
  exact hscaled

private lemma nat_lt_three_pow (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ' 3 n]; omega

/-- **Theorem 2.1 (`[ME1]` FORMAL BARRIER `#51` — Exact All-`r` `L^2_0`-Invariance, Universal
Sum-of-Two-Squares Upper Bound `Λ_1(p)`, Exact `3`-Jump Defect Sharp `k → ∞` `L^2_0` Limit
`‖T_k|_{L^2_0}‖_2^2 → Λ_1(p) > 1` for EVERY `p ∈ (0, 1)`, Explicit Finite `p = 1/2, k = 4` Witness
`5/4 < ratio ≤ 85/63`, & Exact All-`r`, All-`p` Full-Space Expansion)**:
1. **All-`r` `3`-Fiber Averaging Intertwining & `L^2_0`-Invariance**:
   `avgFiber3 (N + r) (stepOp3IterSucc p N r f) = stepOp3Iter p N r (avgFiber3 N f)` (so `L^2_0` is
   strictly invariant under `stepOp3IterSucc p N r` for ALL `r ≥ 1`, and `S_0` vanishes identically);
2. **Exact Universal `1`-Step Upper Bound (`∀ p ∈ (0, 1), ∀ N ≥ 1, ∀ f` with `f|_{S_0} = 0`)**:
   `E[(stepOp3 p N f)^2] ≤ barrier51NormSq p * E[f^2]`, where
   `barrier51NormSq p = 1 + p^2(2 + 2q + 3q^2 + 2q^3 + 2q^4)/((2-p)^2(1+q^2+q^4)) > 1`;
3. **Exact `3`-Jump Defect Quantitative Lower Bound on `barrier51Witness k ∈ L^2_0`**:
   `√(barrier51NormSq p) - C(p) / √(3 ^ k) ≤ √(E[(stepOp3 f_k)^2] / E[f_k^2])` (`∀ k ≥ 1, ∀ p ∈ (0, 1)`);
4. **Exact Sharp `k → ∞` Limit on `L^2_0` & Universal `> 1` Obstruction (`∀ p ∈ (0, 1)`)**:
   `∀ ε > 0, ∃ K ≥ 1, ∀ k ≥ K, barrier51NormSq p - ε < ratio ≤ barrier51NormSq p`, AND
   `∃ K ≥ 1, ∀ k ≥ K, 1 < ratio` — killing ALL `1`-step signed `L^2_0` norm bounds `≤ 1` for EVERY `γ ∈ ℝ`;
5. **Explicit Finite `p = 1/2, k = 4` Witness (`ZMod 243`, `barrier51Witness 4 ∈ L^2_0`)**:
   `barrier51NormSq (1/2) = 85/63` and `5/4 < E[(stepOp3 (1/2) 5 f_4)^2] / E[f_4^2] ≤ 85/63`;
6. **Exact All-`r`, All-`p` Full-Space Expansion (`∀ L ≥ 1, ∀ r ≥ 1, ∀ p ∈ (0, 1)`)**:
   `E[(stepOp3Iter p L r (h_1 ∘ π))^2] / E[(h_1 ∘ π)^2] = 1 + (∑_{j=1}^r shellL2P3 1 p j) / E[h_1^2] > 1`. -/
theorem formal_barrier_51_exact_three_jump_L2_zero_sharp_limit_and_all_r_expansion :
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (N r : ℕ) (f : ZMod (3 ^ (N + 1)) → ℝ),
      (∀ x : ZMod (3 ^ (N + r)),
        avgFiber3 (N + r) (stepOp3IterSucc p N r f) x = stepOp3Iter p N r (avgFiber3 N f) x) ∧
      ((∀ x : ZMod (3 ^ N), avgFiber3 N f x = 0) →
        ∀ x : ZMod (3 ^ (N + r)), avgFiber3 (N + r) (stepOp3IterSucc p N r f) x = 0) ∧
      (1 ≤ r → ∀ y : ZMod (3 ^ (N + r + 1)), y.val % 3 = 0 → stepOp3IterSucc p N r f y = 0)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      barrier51NormSq p =
        1 + p ^ 2 * (2 + 2 * (1 - p) + 3 * (1 - p) ^ 2 + 2 * (1 - p) ^ 3 + 2 * (1 - p) ^ 4) /
          ((2 - p) ^ 2 * (1 + (1 - p) ^ 2 + (1 - p) ^ 4)) ∧
      1 < barrier51NormSq p ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (f : ZMod (3 ^ N) → ℝ), (∀ x : ZMod (3 ^ N), x.val % 3 = 0 → f x = 0) →
        ((3 ^ (N + 1) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (N + 1)), stepOp3 p N f y ^ 2 ≤
          barrier51NormSq p * (((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), f x ^ 2)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ), 1 ≤ k →
      (∀ x : ZMod (3 ^ k), avgFiber3 k (barrier51Witness k) x = 0) ∧
      (∀ y : ZMod (3 ^ (k + 1)), y.val % 3 = 0 → barrier51Witness k y = 0) ∧
      0 < ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2 ∧
      Real.sqrt (barrier51NormSq p) -
          Real.sqrt (27 * (1 + (1 - p) ^ 2) / 2) * (1 - p) ^ 4 * (1 + (1 - p) ^ 2) /
            ((2 - p) * (1 - (1 - p) ^ 6) * Real.sqrt (3 ^ k)) ≤
        Real.sqrt
          ((((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
            (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2))) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
        barrier51NormSq p - ε <
          (((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
            (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2) ∧
        (((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
          (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2) ≤
          barrier51NormSq p) ∧
      (∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
        1 < (((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
          (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2))) ∧
    (barrier51NormSq (1 / 2) = 85 / 63 ∧
      5 / 4 <
        (((3 ^ 6 : ℝ)⁻¹) * ∑ y : ZMod (3 ^ 6), stepOp3 (1 / 2) 5 (barrier51Witness 4) y ^ 2) /
          (((3 ^ 5 : ℝ)⁻¹) * ∑ x : ZMod (3 ^ 5), barrier51Witness 4 x ^ 2) ∧
      (((3 ^ 6 : ℝ)⁻¹) * ∑ y : ZMod (3 ^ 6), stepOp3 (1 / 2) 5 (barrier51Witness 4) y ^ 2) /
        (((3 ^ 5 : ℝ)⁻¹) * ∑ x : ZMod (3 ^ 5), barrier51Witness 4 x ^ 2) ≤ 85 / 63) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (L : ℕ) (hL : 1 ≤ L) (r : ℕ), 1 ≤ r →
      let g0 : ZMod (3 ^ L) → ℝ := fun x => hP3 1 p 1 (projMod3Le hL x)
      (((3 ^ (L + r) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (L + r)), stepOp3Iter p L r g0 y ^ 2) /
          (((3 ^ L : ℝ)⁻¹) * ∑ x : ZMod (3 ^ L), g0 x ^ 2) =
        1 + (∑ j ∈ Finset.Ico 1 (1 + r), shellL2P3 1 p j) /
          (((3 : ℝ)⁻¹) * ∑ x : ZMod 3, hP3 1 p 1 x ^ 2) ∧
      1 < (((3 ^ (L + r) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (L + r)), stepOp3Iter p L r g0 y ^ 2) /
        (((3 ^ L : ℝ)⁻¹) * ∑ x : ZMod (3 ^ L), g0 x ^ 2)) := by
  have hnorm_id : ∀ p : ℝ, 0 < p → p < 1 →
      barrier51NormSq p =
        1 + p ^ 2 * (2 + 2 * (1 - p) + 3 * (1 - p) ^ 2 + 2 * (1 - p) ^ 3 + 2 * (1 - p) ^ 4) /
          ((2 - p) ^ 2 * (1 + (1 - p) ^ 2 + (1 - p) ^ 4)) := fun p hp0 hp1 => by
    unfold barrier51NormSq
    have hne1 : 2 - p ≠ 0 := by linarith
    have hne2 : 1 + (1 - p) ^ 2 + (1 - p) ^ 4 ≠ 0 := by positivity
    field_simp [hne1, hne2]; ring
  have hnorm_gt1 : ∀ p : ℝ, 0 < p → p < 1 → 1 < barrier51NormSq p := fun p hp0 hp1 => by
    rw [hnorm_id p hp0 hp1]
    have hq0 : 0 < 1 - p := by linarith
    have hnum : 0 < p ^ 2 * (2 + 2 * (1 - p) + 3 * (1 - p) ^ 2 + 2 * (1 - p) ^ 3 + 2 * (1 - p) ^ 4) := by positivity
    have hden : 0 < (2 - p) ^ 2 * (1 + (1 - p) ^ 2 + (1 - p) ^ 4) := by
      have : 0 < 2 - p := by linarith
      positivity
    linarith [div_pos hnum hden]
  have hf_pos : ∀ k : ℕ, 1 ≤ k →
      0 < ((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2 := fun k hk => by
    have h := sum_by_t4_blocks k hk (fun r => if r = 0 then (0 : ℝ) else 1)
    have hL : ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2 =
        ∑ x : ZMod (3 ^ (k + 1)), ((if x.val % 3 = 0 then (0 : ℝ) else 1) * sigT4 k x) ^ 2 := rfl
    rw [hL, h]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1 N r f
    refine ⟨fun x => avgFiber3_stepOp3IterSucc p hp0 hp1 N r f x, ?_, ?_⟩
    · intro h0 x
      rw [avgFiber3_stepOp3IterSucc p hp0 hp1 N r f x]
      have hfun : avgFiber3 N f = fun _ => 0 := funext h0
      rw [hfun]; exact stepOp3Iter_zero p N r x
    · intro hr y hy0
      cases r with
      | zero => omega
      | succ r' =>
        change liftEP3 1 p (N + r' + 1) _ y = 0
        unfold liftEP3; simp only [hy0, ↓reduceIte]
  · intro p hp0 hp1
    exact ⟨hnorm_id p hp0 hp1, hnorm_gt1 p hp0 hp1,
      fun N hN f hf0 => barrier51_exact_sos_upper_bound p hp0 hp1 N hN f hf0⟩
  · intro p hp0 hp1 k hk
    refine ⟨avgFiber3_barrier51Witness k hk, ?_, hf_pos k hk, barrier51_three_jump_defect_lb p hp0 hp1 k hk⟩
    intro y hy0; unfold barrier51Witness; simp only [hy0, ↓reduceIte, zero_mul]
  · intro p hp0 hp1
    have hlim : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
        barrier51NormSq p - ε <
          (((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
            (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2) ∧
        (((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
          (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2) ≤
          barrier51NormSq p := by
      intro ε hε
      set Λ := barrier51NormSq p
      have hΛ_pos : 0 < Λ := by linarith [hnorm_gt1 p hp0 hp1]
      set q := 1 - p
      have hq0 : 0 < q := by dsimp only [q]; linarith
      have hq1 : q < 1 := by dsimp only [q]; linarith
      have h1q6 : 0 < 1 - q ^ 6 := by have := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide : 6 ≠ 0); linarith
      set C := Real.sqrt (27 * (1 + q ^ 2) / 2) * q ^ 4 * (1 + q ^ 2) / ((2 - p) * (1 - q ^ 6))
      have hC_pos : 0 < C := by
        dsimp only [C]
        have h2p : 0 < 2 - p := by linarith
        positivity
      set δ := min (Real.sqrt Λ / 2) (ε / (2 * Real.sqrt Λ))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      rcases exists_nat_gt ((C / δ) ^ 2) with ⟨M, hM⟩
      refine ⟨max 1 M, le_max_left 1 M, fun k hk => ?_⟩
      have hk1 : 1 ≤ k := le_trans (le_max_left 1 M) hk
      have hkM : M ≤ k := le_trans (le_max_right 1 M) hk
      set R := (((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
          (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2)
      have hR_le : R ≤ Λ := by
        have hub := barrier51_exact_sos_upper_bound p hp0 hp1 (k + 1) (by omega) (barrier51Witness k)
          (fun y hy0 => by unfold barrier51Witness; simp only [hy0, ↓reduceIte, zero_mul])
        exact (div_le_iff₀ (hf_pos k hk1)).mpr hub
      have hR_nn : 0 ≤ R := div_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
        (le_of_lt (hf_pos k hk1))
      have hlb := barrier51_three_jump_defect_lb p hp0 hp1 k hk1
      have h3k_gt : (C / δ) ^ 2 < (3 : ℝ) ^ k := by
        have h1 : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkM
        have h2 : (k : ℝ) < ((3 ^ k : ℕ) : ℝ) := Nat.cast_lt.mpr (nat_lt_three_pow k)
        push_cast at h2; linarith
      have hs3k_gt : C / δ < Real.sqrt (3 ^ k) := by
        have hnn : 0 ≤ C / δ := by positivity
        rw [← Real.sqrt_sq hnn]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h3k_gt
      have hC_div_lt : C / Real.sqrt (3 ^ k) < δ := by
        have hs_pos : 0 < Real.sqrt (3 ^ k) := Real.sqrt_pos.mpr (by positivity)
        rw [div_lt_iff₀ hs_pos]
        have h1 := (div_lt_iff₀ hδ_pos).mp hs3k_gt
        linarith
      have hdef_eq : Real.sqrt (27 * (1 + (1 - p) ^ 2) / 2) * (1 - p) ^ 4 * (1 + (1 - p) ^ 2) /
            ((2 - p) * (1 - (1 - p) ^ 6) * Real.sqrt (3 ^ k)) = C / Real.sqrt (3 ^ k) := by
        dsimp only [C, q]; rw [div_div]
      rw [hdef_eq] at hlb
      have hδ1 : δ ≤ Real.sqrt Λ / 2 := min_le_left _ _
      have hδ2 : δ ≤ ε / (2 * Real.sqrt Λ) := min_le_right _ _
      have hsR_gt : Real.sqrt Λ - δ < Real.sqrt R := by linarith
      have hpos_sub : 0 < Real.sqrt Λ - δ := by linarith [Real.sqrt_pos.mpr hΛ_pos]
      have hsq_lt : (Real.sqrt Λ - δ) ^ 2 < R := by
        have h1 : (Real.sqrt Λ - δ) ^ 2 < (Real.sqrt R) ^ 2 := by nlinarith
        rw [Real.sq_sqrt hR_nn] at h1; exact h1
      have h2sδ : 2 * Real.sqrt Λ * δ ≤ ε := by
        have hmul := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt Λ)
        have hne : 2 * Real.sqrt Λ ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hne] at hmul; exact hmul
      have hfin : Λ - ε < R := by
        have hsq_exp : (Real.sqrt Λ - δ) ^ 2 = Λ - 2 * Real.sqrt Λ * δ + δ ^ 2 := by
          rw [sub_sq, Real.sq_sqrt (le_of_lt hΛ_pos)]
        nlinarith [sq_pos_of_pos hδ_pos]
      exact ⟨hfin, hR_le⟩
    refine ⟨hlim, ?_⟩
    rcases hlim (barrier51NormSq p - 1) (by linarith [hnorm_gt1 p hp0 hp1]) with ⟨K, hK1, hK⟩
    exact ⟨K, hK1, fun k hk => by have := (hK k hk).1; linarith⟩
  · have h85 : barrier51NormSq (1 / 2) = 85 / 63 := by unfold barrier51NormSq; norm_num
    have hlb := barrier51_three_jump_defect_lb (1 / 2) (by norm_num) (by norm_num) 4 (by decide)
    have hub := barrier51_exact_sos_upper_bound (1 / 2) (by norm_num) (by norm_num) 5 (by decide)
      (barrier51Witness 4) (fun y hy0 => by unfold barrier51Witness; simp only [hy0, ↓reduceIte, zero_mul])
    set R := (((3 ^ 6 : ℝ)⁻¹) * ∑ y : ZMod (3 ^ 6), stepOp3 (1 / 2) 5 (barrier51Witness 4) y ^ 2) /
        (((3 ^ 5 : ℝ)⁻¹) * ∑ x : ZMod (3 ^ 5), barrier51Witness 4 x ^ 2)
    have hR_le : R ≤ 85 / 63 := by
      rw [← h85]; exact (div_le_iff₀ (hf_pos 4 (by decide))).mpr hub
    have hR_nn : 0 ≤ R := div_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (le_of_lt (hf_pos 4 (by decide)))
    rw [h85] at hlb
    have hs1 : (116 / 100 : ℝ) < Real.sqrt (85 / 63) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 116 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs34 : Real.sqrt ((3 : ℝ) ^ 4) = 9 := by
      rw [show ((3 : ℝ) ^ 4) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hdef_lt :
        Real.sqrt (27 * (1 + (1 - (1 / 2 : ℝ)) ^ 2) / 2) * (1 - (1 / 2 : ℝ)) ^ 4 *
          (1 + (1 - (1 / 2 : ℝ)) ^ 2) /
          ((2 - (1 / 2 : ℝ)) * (1 - (1 - (1 / 2 : ℝ)) ^ 6) * Real.sqrt ((3 : ℝ) ^ 4)) < 35 / 1000 := by
      rw [hs34]
      have hsq_rad : Real.sqrt (27 * (1 + (1 - (1 / 2 : ℝ)) ^ 2) / 2) < 42 / 10 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 42 / 10)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hfac_eq :
          Real.sqrt (27 * (1 + (1 - (1 / 2 : ℝ)) ^ 2) / 2) * (1 - (1 / 2 : ℝ)) ^ 4 *
            (1 + (1 - (1 / 2 : ℝ)) ^ 2) /
            ((2 - (1 / 2 : ℝ)) * (1 - (1 - (1 / 2 : ℝ)) ^ 6) * 9) =
          (5 / 850.5 : ℝ) * Real.sqrt (27 * (1 + (1 - (1 / 2 : ℝ)) ^ 2) / 2) := by norm_num; ring
      nlinarith
    have hsR_gt : (9 / 8 : ℝ) < Real.sqrt R := by linarith
    have hR_gt : 5 / 4 < R := by
      have h1 : (9 / 8 : ℝ) ^ 2 < (Real.sqrt R) ^ 2 := by nlinarith
      rw [Real.sq_sqrt hR_nn] at h1; linarith
    exact ⟨h85, hR_gt, hR_le⟩
  · intro p hp0 hp1 L hL r hr
    set g0 : ZMod (3 ^ L) → ℝ := fun x => hP3 1 p 1 (projMod3Le hL x)
    have hnum_eq : ((3 ^ (L + r) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (L + r)), stepOp3Iter p L r g0 y ^ 2 =
        ((3 ^ (1 + r) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (1 + r)), hP3 1 p (1 + r) x ^ 2 := by
      rw [Finset.sum_congr rfl (fun y _ => by rw [stepOp3Iter_h1Lift p hp0 hp1 L hL r y])]
      exact mean_sq_projMod3Le (Nat.add_le_add_right hL r) (hP3 1 p (1 + r))
    have hden_eq : ((3 ^ L : ℝ)⁻¹) * ∑ x : ZMod (3 ^ L), g0 x ^ 2 =
        ((3 : ℝ)⁻¹) * ∑ x : ZMod 3, hP3 1 p 1 x ^ 2 := by
      have h := mean_sq_projMod3Le hL (hP3 1 p 1)
      rw [pow_one (3 : ℝ)] at h; exact h
    have htele : ((3 ^ (1 + r) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (1 + r)), hP3 1 p (1 + r) x ^ 2 =
        ((3 : ℝ)⁻¹) * ∑ x : ZMod 3, hP3 1 p 1 x ^ 2 + ∑ j ∈ Finset.Ico 1 (1 + r), shellL2P3 1 p j := by
      clear hnum_eq hden_eq g0 hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [show 1 + (r + 1) = (1 + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
          ← add_assoc, ← ih, sum_hP3_sq_pythagoras 1 p hp0 hp1 (1 + r)]
    have hden_pos : 0 < ((3 : ℝ)⁻¹) * ∑ x : ZMod 3, hP3 1 p 1 x ^ 2 := by
      refine mul_pos (by norm_num) ?_
      have h1pos : 0 < hP3 1 p 1 1 :=
        (hP3_nonneg_and_unit_pos 1 p hp0 hp1 1).2 (by decide) 1 (by rw [mem_unitSet3_iff]; decide)
      have hle := Finset.single_le_sum (f := fun x : ZMod 3 => hP3 1 p 1 x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (1 : ZMod 3))
      nlinarith [sq_pos_of_pos h1pos]
    have hratio : (((3 ^ (L + r) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (L + r)), stepOp3Iter p L r g0 y ^ 2) /
          (((3 ^ L : ℝ)⁻¹) * ∑ x : ZMod (3 ^ L), g0 x ^ 2) =
        1 + (∑ j ∈ Finset.Ico 1 (1 + r), shellL2P3 1 p j) /
          (((3 : ℝ)⁻¹) * ∑ x : ZMod 3, hP3 1 p 1 x ^ 2) := by
      rw [hnum_eq, hden_eq, htele, add_div, div_self (ne_of_gt hden_pos)]
    have hsum_pos : 0 < ∑ j ∈ Finset.Ico 1 (1 + r), shellL2P3 1 p j := by
      have hsh1 : 0 < shellL2P3 1 p 1 := shellL2P3_pos_all_k p hp0 hp1 0
      have hmem : 1 ∈ Finset.Ico 1 (1 + r) := Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
      have hle := Finset.single_le_sum (f := fun j => shellL2P3 1 p j)
        (fun j _ => by unfold shellL2P3; exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
        hmem
      linarith
    exact ⟨hratio, by rw [hratio]; linarith [div_pos hsum_pos hden_pos]⟩


/-!
## Section 3: Formal Barrier `#52` (`[MG3]`) — Unified All-`L^s` (`s ∈ (1, ∞]`, Including `L^∞`!)
## Zero-Table Positivity Obstruction on `U_3(k)` (`∀ k ≥ 2, ∀ p ∈ (0, 1)`)
-/

/-- Exact arithmetic mean of a `3`-fiber triple `(a, b, c)`. -/
noncomputable def amTriple (a b c : ℝ) : ℝ := (a + b + c) / 3

/-- Exact `L^s` power mean `((a^s + b^s + c^s) / 3)^(1/s)` of a `3`-fiber triple `(a, b, c)`. -/
noncomputable def powerMeanTriple (s a b c : ℝ) : ℝ :=
  ((a ^ s + b ^ s + c ^ s) / 3) ^ (1 / s)

/-- Exact `L^∞` maximum `max (max a b) c` of a `3`-fiber triple `(a, b, c)`. -/
noncomputable def maxTriple (a b c : ℝ) : ℝ := max (max a b) c

/-- Exact `j`-th element (`j ∈ {0, 1, 2}`) of the `3`-fiber in `ZMod (3 ^ k)` over the `TRUE` preimage of `u`. -/
def fiberLift3 (k : ℕ) (u : ZMod (3 ^ k)) (j : ℕ) : ZMod (3 ^ k) :=
  ((((2 : ZMod (3 ^ k)) * u - 1).val / 3 + j * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))

/-- Mask zeroing out `S_0` (`x.val % 3 = 0`) so coarse-profile operators depend strictly on `U_3(k)`. -/
def unitMask (k : ℕ) (g : ZMod (3 ^ k) → ℝ) (x : ZMod (3 ^ k)) : ℝ :=
  if x.val % 3 = 0 then 0 else g x

/-- Exact `mod 3^k` `L^1` (arithmetic-mean) coarse-profile operator `Φ_k^{(1)}` on `U_3(k)`. -/
noncomputable def phiAM (k : ℕ) (p : ℝ) (g : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) : ℝ :=
  unitDblRes k (1 - p) (fun v =>
    if v.val % 3 = 2 then
      (3 * p) * amTriple (unitMask k g (fiberLift3 k v 0))
        (unitMask k g (fiberLift3 k v 1)) (unitMask k g (fiberLift3 k v 2))
    else 0) u

/-- Exact `mod 3^k` `L^s` (`s > 1`) coarse-profile operator `Φ_k^{(s)}` on `U_3(k)`. -/
noncomputable def phiLs (k : ℕ) (p s : ℝ) (g : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) : ℝ :=
  unitDblRes k (1 - p) (fun v =>
    if v.val % 3 = 2 then
      (3 * p) * powerMeanTriple s (unitMask k g (fiberLift3 k v 0))
        (unitMask k g (fiberLift3 k v 1)) (unitMask k g (fiberLift3 k v 2))
    else 0) u

/-- Exact `mod 3^k` `L^∞` (fiber-max) coarse-profile operator `Φ_k^{(∞)}` on `U_3(k)`. -/
noncomputable def phiMax (k : ℕ) (p : ℝ) (g : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) : ℝ :=
  unitDblRes k (1 - p) (fun v =>
    if v.val % 3 = 2 then
      (3 * p) * maxTriple (unitMask k g (fiberLift3 k v 0))
        (unitMask k g (fiberLift3 k v 1)) (unitMask k g (fiberLift3 k v 2))
    else 0) u

/-- Exact `3^d`-element fiber in `ZMod (3 ^ (k + d))` projecting onto `u ∈ ZMod (3 ^ k)`. -/
def fiberSet3 (k d : ℕ) (u : ZMod (3 ^ k)) : Finset (ZMod (3 ^ (k + d))) :=
  Finset.univ.filter (fun y : ZMod (3 ^ (k + d)) => projMod3Le (Nat.le_add_right k d) y = u)

lemma fiberSet3_nonempty (k d : ℕ) (u : ZMod (3 ^ k)) : (fiberSet3 k d u).Nonempty := by
  refine ⟨(u.val : ZMod (3 ^ (k + d))), ?_⟩
  simp only [fiberSet3, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold projMod3Le
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- Exact `L^∞` coarse profile `maxProfile k d p u = max_{y ≡ u (mod 3^k)} zP3 1 p (k + d) y`. -/
noncomputable def maxProfile (k d : ℕ) (p : ℝ) (u : ZMod (3 ^ k)) : ℝ :=
  (fiberSet3 k d u).sup' (fiberSet3_nonempty k d u) (fun y => zP3 1 p (k + d) y)

private lemma bernoulli_rpow_strict {s x : ℝ} (hs : 1 < s) (hx0 : 0 < x) (hx1 : x ≠ 1) :
    1 + s * (x - 1) < x ^ s := by
  have hs0 : 0 < s := by linarith
  set α := 1 / s
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α < 1 := by dsimp only [α]; rw [div_lt_one hs0]; exact hs
  have hxs_pos : 0 < x ^ s := Real.rpow_pos_of_pos hx0 s
  set M := α * x ^ s + (1 - α)
  have hM_pos : 0 < M := by dsimp only [M]; nlinarith
  have hxs_ne1 : x ^ s ≠ 1 := by
    intro h1
    have hlog := congrArg Real.log h1
    rw [Real.log_rpow hx0, Real.log_one] at hlog
    have hl0 : Real.log x = 0 := (mul_eq_zero.mp hlog).resolve_left (ne_of_gt hs0)
    have hx_eq : x = 1 := by rw [← Real.exp_log hx0, hl0, Real.exp_zero]
    exact hx1 hx_eq
  have ht1_ne : x ^ s / M ≠ 1 := by
    intro h1
    have hEq := (div_eq_one_iff_eq (ne_of_gt hM_pos)).mp h1
    have : (1 - α) * (x ^ s - 1) = 0 := by dsimp only [M] at hEq; linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact hxs_ne1 (by linarith)
  have ht2_ne : 1 / M ≠ 1 := by
    intro h1
    have hEq := (div_eq_one_iff_eq (ne_of_gt hM_pos)).mp h1
    have : α * (x ^ s - 1) = 0 := by dsimp only [M] at hEq; linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact hxs_ne1 (by linarith)
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hxs_pos hM_pos) ht1_ne
  have h2 := Real.log_lt_sub_one_of_pos (div_pos one_pos hM_pos) ht2_ne
  rw [Real.log_div (ne_of_gt hxs_pos) (ne_of_gt hM_pos), Real.log_rpow hx0] at h1
  rw [Real.log_div one_ne_zero (ne_of_gt hM_pos), Real.log_one, zero_sub] at h2
  have hcomb : α * (s * Real.log x - Real.log M) + (1 - α) * (-Real.log M) <
      α * (x ^ s / M - 1) + (1 - α) * (1 / M - 1) := by
    have ha := mul_lt_mul_of_pos_left h1 hα0
    have hb := mul_lt_mul_of_pos_left h2 (by linarith : 0 < 1 - α)
    linarith
  have hLHS : α * (s * Real.log x - Real.log M) + (1 - α) * (-Real.log M) =
      Real.log x - Real.log M := by
    dsimp only [α]; field_simp [ne_of_gt hs0]; ring
  have hRHS : α * (x ^ s / M - 1) + (1 - α) * (1 / M - 1) = 0 := by
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hnum : α * x ^ s + (1 - α) = M := rfl
    calc α * (x ^ s / M - 1) + (1 - α) * (1 / M - 1)
        = (α * x ^ s + (1 - α)) / M - 1 := by ring
      _ = M / M - 1 := by rw [hnum]
      _ = 0 := by rw [div_self hM_ne, sub_self]
  have hlog_lt : Real.log x < Real.log M := by linarith
  have hx_lt_M : x < M := by
    rw [← Real.exp_log hx0, ← Real.exp_log hM_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hmul := mul_lt_mul_of_pos_left hx_lt_M hs0
  have hM_simp : s * M = x ^ s + (s - 1) := by
    dsimp only [M, α]; field_simp [ne_of_gt hs0]
  linarith

private lemma bernoulli_rpow_le {s x : ℝ} (hs : 1 < s) (hx0 : 0 ≤ x) :
    1 + s * (x - 1) ≤ x ^ s := by
  by_cases hx : x = 0
  · rw [hx, Real.zero_rpow (by linarith)]; linarith
  · by_cases hx1 : x = 1
    · rw [hx1, Real.one_rpow]; ring_nf; rfl
    · exact le_of_lt (bernoulli_rpow_strict hs (lt_of_le_of_ne hx0 (Ne.symm hx)) hx1)

private lemma amTriple_le_powerMeanTriple {s a b c : ℝ} (hs : 1 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    amTriple a b c ≤ powerMeanTriple s a b c := by
  have hs0 : 0 < s := by linarith
  set μ := amTriple a b c
  have hμ_nn : 0 ≤ μ := by dsimp only [μ, amTriple]; linarith
  by_cases hμ0 : μ = 0
  · have ha0 : a = 0 := by dsimp only [μ, amTriple] at hμ0; linarith
    have hb0 : b = 0 := by dsimp only [μ, amTriple] at hμ0; linarith
    have hc0 : c = 0 := by dsimp only [μ, amTriple] at hμ0; linarith
    rw [hμ0]; unfold powerMeanTriple
    rw [ha0, hb0, hc0, Real.zero_rpow (ne_of_gt hs0)]
    norm_num; rw [Real.zero_rpow (by positivity)]
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    have h1 := bernoulli_rpow_le hs (div_nonneg ha (le_of_lt hμ_pos))
    have h2 := bernoulli_rpow_le hs (div_nonneg hb (le_of_lt hμ_pos))
    have h3 := bernoulli_rpow_le hs (div_nonneg hc (le_of_lt hμ_pos))
    have hsum : a / μ + b / μ + c / μ = 3 := by
      have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
      have habc : a + b + c = 3 * μ := by dsimp only [μ, amTriple]; ring
      calc a / μ + b / μ + c / μ = (a + b + c) / μ := by ring
        _ = 3 * μ / μ := by rw [habc]
        _ = 3 := by field_simp [hμ_ne]
    have hlin : (1 + s * (a / μ - 1)) + (1 + s * (b / μ - 1)) + (1 + s * (c / μ - 1)) = 3 := by
      linear_combination s * hsum
    have havg : 1 ≤ ((a / μ) ^ s + (b / μ) ^ s + (c / μ) ^ s) / 3 := by linarith
    rw [Real.div_rpow ha (le_of_lt hμ_pos), Real.div_rpow hb (le_of_lt hμ_pos),
      Real.div_rpow hc (le_of_lt hμ_pos)] at havg
    have hμs_pos : 0 < μ ^ s := Real.rpow_pos_of_pos hμ_pos s
    have hpow_le : μ ^ s ≤ (a ^ s + b ^ s + c ^ s) / 3 := by
      have hmul := mul_le_mul_of_nonneg_left havg (le_of_lt hμs_pos)
      have hne : μ ^ s ≠ 0 := ne_of_gt hμs_pos
      have hsimp : μ ^ s * ((a ^ s / μ ^ s + b ^ s / μ ^ s + c ^ s / μ ^ s) / 3) =
          (a ^ s + b ^ s + c ^ s) / 3 := by field_simp [hne]
      linarith
    have hr := Real.rpow_le_rpow (le_of_lt hμs_pos) hpow_le (by positivity : (0 : ℝ) ≤ 1 / s)
    rw [← Real.rpow_mul (le_of_lt hμ_pos), mul_one_div_cancel (ne_of_gt hs0), Real.rpow_one] at hr
    exact hr

private lemma amTriple_lt_powerMeanTriple {s a b c : ℝ} (hs : 1 < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hnc : ¬ (a = b ∧ b = c)) :
    amTriple a b c < powerMeanTriple s a b c := by
  have hs0 : 0 < s := by linarith
  set μ := amTriple a b c
  have hμ_pos : 0 < μ := by dsimp only [μ, amTriple]; linarith
  have hne : a / μ ≠ 1 ∨ b / μ ≠ 1 ∨ c / μ ≠ 1 := by
    by_contra hall
    have ha1 : a / μ = 1 := by by_contra h; exact hall (Or.inl h)
    have hb1 : b / μ = 1 := by by_contra h; exact hall (Or.inr (Or.inl h))
    have hc1 : c / μ = 1 := by by_contra h; exact hall (Or.inr (Or.inr h))
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have hae : a = μ := (div_eq_one_iff_eq hμ_ne).mp ha1
    have hbe : b = μ := (div_eq_one_iff_eq hμ_ne).mp hb1
    have hce : c = μ := (div_eq_one_iff_eq hμ_ne).mp hc1
    exact hnc ⟨by linarith, by linarith⟩
  have h1 := bernoulli_rpow_le hs (le_of_lt (div_pos ha hμ_pos))
  have h2 := bernoulli_rpow_le hs (le_of_lt (div_pos hb hμ_pos))
  have h3 := bernoulli_rpow_le hs (le_of_lt (div_pos hc hμ_pos))
  have hsum : a / μ + b / μ + c / μ = 3 := by
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have habc : a + b + c = 3 * μ := by dsimp only [μ, amTriple]; ring
    calc a / μ + b / μ + c / μ = (a + b + c) / μ := by ring
      _ = 3 * μ / μ := by rw [habc]
      _ = 3 := by field_simp [hμ_ne]
  have hlin : (1 + s * (a / μ - 1)) + (1 + s * (b / μ - 1)) + (1 + s * (c / μ - 1)) = 3 := by
    linear_combination s * hsum
  have havg : 1 < ((a / μ) ^ s + (b / μ) ^ s + (c / μ) ^ s) / 3 := by
    rcases hne with h | h | h
    · have := bernoulli_rpow_strict hs (div_pos ha hμ_pos) h; linarith
    · have := bernoulli_rpow_strict hs (div_pos hb hμ_pos) h; linarith
    · have := bernoulli_rpow_strict hs (div_pos hc hμ_pos) h; linarith
  rw [Real.div_rpow (le_of_lt ha) (le_of_lt hμ_pos), Real.div_rpow (le_of_lt hb) (le_of_lt hμ_pos),
    Real.div_rpow (le_of_lt hc) (le_of_lt hμ_pos)] at havg
  have hμs_pos : 0 < μ ^ s := Real.rpow_pos_of_pos hμ_pos s
  have hpow_lt : μ ^ s < (a ^ s + b ^ s + c ^ s) / 3 := by
    have hmul := mul_lt_mul_of_pos_left havg hμs_pos
    have hne' : μ ^ s ≠ 0 := ne_of_gt hμs_pos
    have hsimp : μ ^ s * ((a ^ s / μ ^ s + b ^ s / μ ^ s + c ^ s / μ ^ s) / 3) =
        (a ^ s + b ^ s + c ^ s) / 3 := by field_simp [hne']
    linarith
  have hr := Real.rpow_lt_rpow (le_of_lt hμs_pos) hpow_lt (by positivity : (0 : ℝ) < 1 / s)
  rw [← Real.rpow_mul (le_of_lt hμ_pos), mul_one_div_cancel (ne_of_gt hs0), Real.rpow_one] at hr
  exact hr

private lemma powerMeanTriple_le_maxTriple {s a b c : ℝ} (hs : 1 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    powerMeanTriple s a b c ≤ maxTriple a b c := by
  have hs0 : 0 < s := by linarith
  set M := maxTriple a b c
  have haM : a ≤ M := le_trans (le_max_left a b) (le_max_left (max a b) c)
  have hbM : b ≤ M := le_trans (le_max_right a b) (le_max_left (max a b) c)
  have hcM : c ≤ M := le_max_right (max a b) c
  have hM_nn : 0 ≤ M := le_trans ha haM
  have h1 : a ^ s ≤ M ^ s := Real.rpow_le_rpow ha haM (le_of_lt hs0)
  have h2 : b ^ s ≤ M ^ s := Real.rpow_le_rpow hb hbM (le_of_lt hs0)
  have h3 : c ^ s ≤ M ^ s := Real.rpow_le_rpow hc hcM (le_of_lt hs0)
  have havg : (a ^ s + b ^ s + c ^ s) / 3 ≤ M ^ s := by linarith
  have hnn : 0 ≤ (a ^ s + b ^ s + c ^ s) / 3 := by
    have := Real.rpow_nonneg ha s; have := Real.rpow_nonneg hb s; have := Real.rpow_nonneg hc s
    linarith
  have hr := Real.rpow_le_rpow hnn havg (by positivity : (0 : ℝ) ≤ 1 / s)
  rw [← Real.rpow_mul hM_nn, mul_one_div_cancel (ne_of_gt hs0), Real.rpow_one] at hr
  exact hr

private lemma powerMeanTriple_mono {s a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hs : 1 < s)
    (ha1 : 0 ≤ a₁) (hb1 : 0 ≤ b₁) (hc1 : 0 ≤ c₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    powerMeanTriple s a₁ b₁ c₁ ≤ powerMeanTriple s a₂ b₂ c₂ := by
  have hs0 : 0 < s := by linarith
  have h1 := Real.rpow_le_rpow ha1 ha (le_of_lt hs0)
  have h2 := Real.rpow_le_rpow hb1 hb (le_of_lt hs0)
  have h3 := Real.rpow_le_rpow hc1 hc (le_of_lt hs0)
  have hnn : 0 ≤ (a₁ ^ s + b₁ ^ s + c₁ ^ s) / 3 := by
    have := Real.rpow_nonneg ha1 s; have := Real.rpow_nonneg hb1 s; have := Real.rpow_nonneg hc1 s
    linarith
  exact Real.rpow_le_rpow hnn (by linarith) (by positivity)

private lemma powerMeanTriple_smul {s t a b c : ℝ} (hs : 1 < s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    powerMeanTriple s (t * a) (t * b) (t * c) = t * powerMeanTriple s a b c := by
  have hs0 : 0 < s := by linarith
  unfold powerMeanTriple
  rw [Real.mul_rpow ht ha, Real.mul_rpow ht hb, Real.mul_rpow ht hc]
  have hfac : (t ^ s * a ^ s + t ^ s * b ^ s + t ^ s * c ^ s) / 3 =
      t ^ s * ((a ^ s + b ^ s + c ^ s) / 3) := by ring
  rw [hfac, Real.mul_rpow (Real.rpow_nonneg ht s) (by
    have := Real.rpow_nonneg ha s; have := Real.rpow_nonneg hb s; have := Real.rpow_nonneg hc s
    linarith),
    ← Real.rpow_mul ht, mul_one_div_cancel (ne_of_gt hs0), Real.rpow_one]

private lemma maxTriple_smul {t a b c : ℝ} (ht : 0 ≤ t) :
    maxTriple (t * a) (t * b) (t * c) = t * maxTriple a b c := by
  unfold maxTriple
  rw [mul_max_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]

private lemma phiLs_mono (k : ℕ) (hk : 2 ≤ k) (p s : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hs : 1 < s)
    (g₁ g₂ : ZMod (3 ^ k) → ℝ)
    (hnn : ∀ u ∈ unitSet3 k, 0 ≤ g₁ u) (hle : ∀ u ∈ unitSet3 k, g₁ u ≤ g₂ u) :
    ∀ u ∈ unitSet3 k, phiLs k p s g₁ u ≤ phiLs k p s g₂ u := by
  have hmask_nn : ∀ x : ZMod (3 ^ k), 0 ≤ unitMask k g₁ x := fun x => by
    unfold unitMask; by_cases h0 : x.val % 3 = 0
    · simp only [h0, ↓reduceIte, le_refl]
    · simp only [h0, ↓reduceIte]; exact hnn x ((mem_unitSet3_iff k x).mpr h0)
  have hmask_le : ∀ x : ZMod (3 ^ k), unitMask k g₁ x ≤ unitMask k g₂ x := fun x => by
    unfold unitMask; by_cases h0 : x.val % 3 = 0
    · simp only [h0, ↓reduceIte, le_refl]
    · simp only [h0, ↓reduceIte]; exact hle x ((mem_unitSet3_iff k x).mpr h0)
  exact unitDblRes_mono k (by omega) (1 - p) (by linarith) (by linarith) _ _ (fun v _ => by
    split_ifs
    · exact mul_le_mul_of_nonneg_left
        (powerMeanTriple_mono hs (hmask_nn _) (hmask_nn _) (hmask_nn _)
          (hmask_le _) (hmask_le _) (hmask_le _)) (by linarith)
    · rfl)

private lemma phiMax_mono (k : ℕ) (hk : 2 ≤ k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (g₁ g₂ : ZMod (3 ^ k) → ℝ) (hle : ∀ u ∈ unitSet3 k, g₁ u ≤ g₂ u) :
    ∀ u ∈ unitSet3 k, phiMax k p g₁ u ≤ phiMax k p g₂ u := by
  have hmask_le : ∀ x : ZMod (3 ^ k), unitMask k g₁ x ≤ unitMask k g₂ x := fun x => by
    unfold unitMask; by_cases h0 : x.val % 3 = 0
    · simp only [h0, ↓reduceIte, le_refl]
    · simp only [h0, ↓reduceIte]; exact hle x ((mem_unitSet3_iff k x).mpr h0)
  exact unitDblRes_mono k (by omega) (1 - p) (by linarith) (by linarith) _ _ (fun v _ => by
    split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      unfold maxTriple
      exact max_le_max (max_le_max (hmask_le _) (hmask_le _)) (hmask_le _)
    · rfl)

private lemma phiLs_smul (k : ℕ) (p s t : ℝ) (hs : 1 < s) (ht : 0 ≤ t)
    (g : ZMod (3 ^ k) → ℝ) (hnn : ∀ u ∈ unitSet3 k, 0 ≤ g u) (u : ZMod (3 ^ k)) :
    phiLs k p s (fun x => t * g x) u = t * phiLs k p s g u := by
  have hmask_nn : ∀ x : ZMod (3 ^ k), 0 ≤ unitMask k g x := fun x => by
    unfold unitMask; by_cases h0 : x.val % 3 = 0
    · simp only [h0, ↓reduceIte, le_refl]
    · simp only [h0, ↓reduceIte]; exact hnn x ((mem_unitSet3_iff k x).mpr h0)
  have hmask_smul : ∀ x : ZMod (3 ^ k), unitMask k (fun y => t * g y) x = t * unitMask k g x := fun x => by
    unfold unitMask; split_ifs <;> ring
  unfold phiLs
  rw [← unitDblRes_smul]
  congr 1; funext v
  split_ifs
  · rw [hmask_smul, hmask_smul, hmask_smul,
      powerMeanTriple_smul hs ht (hmask_nn _) (hmask_nn _) (hmask_nn _)]; ring
  · ring

private lemma phiMax_smul (k : ℕ) (p t : ℝ) (ht : 0 ≤ t)
    (g : ZMod (3 ^ k) → ℝ) (u : ZMod (3 ^ k)) :
    phiMax k p (fun x => t * g x) u = t * phiMax k p g u := by
  have hmask_smul : ∀ x : ZMod (3 ^ k), unitMask k (fun y => t * g y) x = t * unitMask k g x := fun x => by
    unfold unitMask; split_ifs <;> ring
  unfold phiMax
  rw [← unitDblRes_smul]
  congr 1; funext v
  split_ifs
  · rw [hmask_smul, hmask_smul, hmask_smul, maxTriple_smul ht]; ring
  · ring

private lemma phiLs_le_phiMax (k : ℕ) (hk : 2 ≤ k) (p s : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hs : 1 < s)
    (g : ZMod (3 ^ k) → ℝ) (hnn : ∀ u ∈ unitSet3 k, 0 ≤ g u) :
    ∀ u ∈ unitSet3 k, phiLs k p s g u ≤ phiMax k p g u := by
  have hmask_nn : ∀ x : ZMod (3 ^ k), 0 ≤ unitMask k g x := fun x => by
    unfold unitMask; by_cases h0 : x.val % 3 = 0
    · simp only [h0, ↓reduceIte, le_refl]
    · simp only [h0, ↓reduceIte]; exact hnn x ((mem_unitSet3_iff k x).mpr h0)
  exact unitDblRes_mono k (by omega) (1 - p) (by linarith) (by linarith) _ _ (fun v _ => by
    split_ifs
    · exact mul_le_mul_of_nonneg_left
        (powerMeanTriple_le_maxTriple hs (hmask_nn _) (hmask_nn _) (hmask_nn _)) (by linarith)
    · rfl)

private lemma phiAM_zP3_fixed (k : ℕ) (hk : 2 ≤ k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ u ∈ unitSet3 k, phiAM k p (zP3 1 p k) u = zP3 1 p k u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmask_z : ∀ x : ZMod (3 ^ (m + 1)), unitMask (m + 1) (zP3 1 p (m + 1)) x = zP3 1 p (m + 1) x := fun x => by
    unfold unitMask; by_cases hx0 : x.val % 3 = 0
    · simp only [hx0, ↓reduceIte]; unfold zP3; rw [hP3_zero_on_mul3 1 p (m + 1) (by omega) x hx0, mul_zero]
    · simp only [hx0, ↓reduceIte]
  intro u hu
  symm
  exact unitDblRes_unique (m + 1) (by omega) (1 - p) (by linarith) (by linarith) _ (zP3 1 p (m + 1)) (fun v _ => by
    have h2 := liftEP3_two_term_eq 1 p hp0 hp1 m (hP3 1 p m) v
    change hP3 1 p (m + 1) v - (1 - p) * hP3 1 p (m + 1) (2 * v) = _ at h2
    have hcond : (2 ^ 1 * v.val) % 3 = 1 ↔ v.val % 3 = 2 := by omega
    by_cases hv2 : v.val % 3 = 2
    · have hact : (2 ^ 1 * v.val) % 3 = 1 := hcond.mpr hv2
      simp only [hact, ↓reduceIte] at h2
      simp only [hv2, ↓reduceIte, hmask_z]
      set z := (2 : ZMod (3 ^ (m + 1))) * v - 1
      have hz_div_lt : z.val / 3 < 3 ^ m := by
        have hlt := z.val_lt; have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
      set x : ZMod (3 ^ m) := ((z.val / 3 : ℕ) : ZMod (3 ^ m))
      have hx_val : x.val = z.val / 3 := by
        dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hz_div_lt]
      have havg := avgFiber3_hP3 1 p hp0 hp1 m x
      unfold avgFiber3 at havg
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, hx_val] at havg
      have hpre_eq : ((((2 : ZMod (3 ^ (m + 1))) ^ 1 * v - 1).val / 3 : ℕ) : ZMod (3 ^ m)) = x := by
        dsimp only [x, z]; simp only [pow_one]
      rw [hpre_eq, ← havg] at h2
      have hfl : ∀ j : ℕ, fiberLift3 (m + 1) v j =
          ((z.val / 3 + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := fun j => by
        unfold fiberLift3; dsimp only [z]; simp only [Nat.add_sub_cancel]
      rw [hfl 0, hfl 1, hfl 2]
      unfold zP3 amTriple
      linear_combination (2 / 3 : ℝ) * h2
    · have hnot : (2 ^ 1 * v.val) % 3 ≠ 1 := fun h => hv2 (hcond.mp h)
      simp only [hnot, ↓reduceIte] at h2
      simp only [hv2, ↓reduceIte]
      unfold zP3
      linear_combination (2 / 3 : ℝ) * h2) u hu

private lemma phiLs_zP3_strict_gt (k : ℕ) (hk : 2 ≤ k) (p s : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hs : 1 < s) :
    ∀ u ∈ unitSet3 k, zP3 1 p k u < phiLs k p s (zP3 1 p k) u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  set z := zP3 1 p (m + 1)
  have hmask_z : ∀ x : ZMod (3 ^ (m + 1)), unitMask (m + 1) z x = z x := fun x => by
    unfold unitMask; by_cases hx0 : x.val % 3 = 0
    · simp only [hx0, ↓reduceIte]; dsimp only [z]; unfold zP3
      rw [hP3_zero_on_mul3 1 p (m + 1) (by omega) x hx0, mul_zero]
    · simp only [hx0, ↓reduceIte]
  have hz_nn : ∀ x : ZMod (3 ^ (m + 1)), 0 ≤ z x := fun x => by
    dsimp only [z]; unfold zP3; exact mul_nonneg (by norm_num) ((hP3_nonneg_and_unit_pos 1 p hp0 hp1 (m + 1)).1 x)
  -- Find a non-constant positive fiber from shellL2P3_pos_all_k
  have hsh_pos : 0 < shellL2P3 1 p m := by
    have := shellL2P3_pos_all_k p hp0 hp1 (m - 1)
    simpa only [show m - 1 + 1 = m by omega] using this
  have hex_y : ∃ y0 : ZMod (3 ^ (m + 1)), deltaYP3 1 p m y0 ≠ 0 := by
    by_contra hall
    have h0 : ∀ y, deltaYP3 1 p m y = 0 := fun y => by by_contra h; exact hall ⟨y, h⟩
    have hsh0 : shellL2P3 1 p m = 0 := by
      unfold shellL2P3; rw [Finset.sum_eq_zero (fun y _ => by rw [h0 y]; ring), mul_zero]
    linarith
  rcases hex_y with ⟨y0, hy0_ne⟩
  have hy0_u : y0.val % 3 ≠ 0 := fun h0 => hy0_ne (deltaYP3_zero_on_mul3 1 p m hm1 y0 h0)
  set x0 := projMod3 m y0
  have hx0_u : x0.val % 3 ≠ 0 := by dsimp only [x0]; rw [projMod3_mod3_eq m hm1 y0]; exact hy0_u
  set v0 := branchEmbThree 1 m x0
  have hv0_pow : (2 : ZMod (3 ^ (m + 1))) * v0 = ((3 * x0.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
    dsimp only [v0]; unfold branchEmbThree
    rw [pow_one, ← mul_assoc, two_mul_inv2Three, one_mul]
  have hx0_lt3 : 3 * x0.val + 1 < 3 ^ (m + 1) := by have := x0.val_lt; rw [pow_succ' 3 m]; omega
  have hv0_act : (2 * v0.val) % 3 = 1 := by
    rw [← val_mod3_mul_two (m + 1) (by omega) v0, hv0_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hx0_lt3]; omega
  have hv0_mod2 : v0.val % 3 = 2 := by omega
  have hv0_mem : v0 ∈ unitSet3 (m + 1) := (mem_unitSet3_iff (m + 1) v0).mpr (by omega)
  have hpre_v0 : ((2 : ZMod (3 ^ (m + 1))) * v0 - 1).val / 3 = x0.val := by
    have heq : (2 : ZMod (3 ^ (m + 1))) * v0 - 1 = ((3 * x0.val : ℕ) : ZMod (3 ^ (m + 1))) := by
      rw [hv0_pow, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide)]
  have hfl_v0 : ∀ j : ℕ, fiberLift3 (m + 1) v0 j = ((x0.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := fun j => by
    unfold fiberLift3; rw [hpre_v0, Nat.add_sub_cancel]
  have hfl_pos : ∀ j : ℕ, 0 < z (fiberLift3 (m + 1) v0 j) := fun j => by
    rw [hfl_v0 j]; dsimp only [z]; unfold zP3
    have hne0 : (((x0.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 ≠ 0 := by
      rw [← projMod3_mod3_eq m hm1, projMod3_fiber_lift]; exact hx0_u
    exact mul_pos (by norm_num) ((hP3_nonneg_and_unit_pos 1 p hp0 hp1 (m + 1)).2 (by omega) _
      ((mem_unitSet3_iff (m + 1) _).mpr hne0))
  have hfl_nc : ¬ (z (fiberLift3 (m + 1) v0 0) = z (fiberLift3 (m + 1) v0 1) ∧
      z (fiberLift3 (m + 1) v0 1) = z (fiberLift3 (m + 1) v0 2)) := by
    intro hconst
    rcases hconst with ⟨h01, h12⟩
    have hh01 : hP3 1 p (m + 1) (((x0.val + 0 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
        hP3 1 p (m + 1) (((x0.val + 1 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
      rw [hfl_v0 0, hfl_v0 1] at h01; dsimp only [z] at h01; unfold zP3 at h01; linarith
    have hh12 : hP3 1 p (m + 1) (((x0.val + 1 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
        hP3 1 p (m + 1) (((x0.val + 2 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) := by
      rw [hfl_v0 1, hfl_v0 2] at h12; dsimp only [z] at h12; unfold zP3 at h12; linarith
    have havg := avgFiber3_hP3 1 p hp0 hp1 m x0
    unfold avgFiber3 at havg
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add] at havg
    have heq_all : ∀ j : ℕ, j < 3 →
        hP3 1 p (m + 1) (((x0.val + j * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) = hP3 1 p m x0 := by
      intro j hj
      interval_cases j <;> linarith
    have hx0_val : x0.val = y0.val % 3 ^ m := by
      dsimp only [x0]; unfold projMod3
      conv_lhs => rw [← ZMod.natCast_zmod_val y0]; rw [map_natCast, ZMod.val_natCast]
    set j0 := y0.val / 3 ^ m
    have hj0_lt : j0 < 3 := by
      have hlt := y0.val_lt; have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hy0_eq : ((x0.val + j0 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = y0 := by
      apply ZMod.val_injective (3 ^ (m + 1))
      have hdm : x0.val + j0 * 3 ^ m = y0.val := by
        rw [hx0_val]; dsimp only [j0]; have := Nat.div_add_mod y0.val (3 ^ m); linarith
      rw [hdm, ZMod.val_natCast, Nat.mod_eq_of_lt y0.val_lt]
    have hy_eq := heq_all j0 hj0_lt
    rw [hy0_eq] at hy_eq
    exact hy0_ne (by unfold deltaYP3; dsimp only [x0] at hy_eq; linarith)
  -- Apply unitDblRes_strict_pos to the nonnegative gap with strict positivity at v0!
  set gGap : ZMod (3 ^ (m + 1)) → ℝ := fun v =>
    (if v.val % 3 = 2 then
      (3 * p) * powerMeanTriple s (unitMask (m + 1) z (fiberLift3 (m + 1) v 0))
        (unitMask (m + 1) z (fiberLift3 (m + 1) v 1)) (unitMask (m + 1) z (fiberLift3 (m + 1) v 2))
     else 0) -
    (if v.val % 3 = 2 then
      (3 * p) * amTriple (unitMask (m + 1) z (fiberLift3 (m + 1) v 0))
        (unitMask (m + 1) z (fiberLift3 (m + 1) v 1)) (unitMask (m + 1) z (fiberLift3 (m + 1) v 2))
     else 0)
  have hgap_nn : ∀ v ∈ unitSet3 (m + 1), 0 ≤ gGap v := fun v _ => by
    dsimp only [gGap]
    split_ifs
    · simp only [hmask_z]
      have hle := amTriple_le_powerMeanTriple hs (hz_nn (fiberLift3 (m + 1) v 0))
        (hz_nn (fiberLift3 (m + 1) v 1)) (hz_nn (fiberLift3 (m + 1) v 2))
      nlinarith
    · linarith
  have hgap_pos : 0 < gGap v0 := by
    dsimp only [gGap]
    simp only [hv0_mod2, ↓reduceIte, hmask_z]
    have hlt := amTriple_lt_powerMeanTriple hs (hfl_pos 0) (hfl_pos 1) (hfl_pos 2) hfl_nc
    nlinarith
  have hstrict := unitDblRes_strict_pos (m + 1) (by omega) (1 - p) (by linarith) (by linarith)
    gGap hgap_nn ⟨v0, hv0_mem, hgap_pos⟩
  intro u hu
  have hsub := unitDblRes_sub (m + 1) (1 - p)
    (fun v => if v.val % 3 = 2 then
      (3 * p) * powerMeanTriple s (unitMask (m + 1) z (fiberLift3 (m + 1) v 0))
        (unitMask (m + 1) z (fiberLift3 (m + 1) v 1)) (unitMask (m + 1) z (fiberLift3 (m + 1) v 2))
     else 0)
    (fun v => if v.val % 3 = 2 then
      (3 * p) * amTriple (unitMask (m + 1) z (fiberLift3 (m + 1) v 0))
        (unitMask (m + 1) z (fiberLift3 (m + 1) v 1)) (unitMask (m + 1) z (fiberLift3 (m + 1) v 2))
     else 0) u
  have hpos := hstrict u hu
  have hfix := phiAM_zP3_fixed (m + 1) (by omega) p hp0 hp1 u hu
  change unitDblRes (m + 1) (1 - p) gGap u = phiLs (m + 1) p s z u - phiAM (m + 1) p z u at hsub
  linarith

private lemma maxProfile_step_le_phiMax (k d : ℕ) (hk : 2 ≤ k) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ u ∈ unitSet3 k, maxProfile k (d + 1) p u ≤ phiMax k p (maxProfile k d p) u := by
  set M0 := maxProfile k d p
  set M1 := maxProfile k (d + 1) p
  have hstep_le : ∀ v ∈ unitSet3 k,
      M1 v - (1 - p) * M1 (2 * v) ≤
        if v.val % 3 = 2 then
          (3 * p) * maxTriple (unitMask k M0 (fiberLift3 k v 0))
            (unitMask k M0 (fiberLift3 k v 1)) (unitMask k M0 (fiberLift3 k v 2))
        else 0 := by
    intro v hv
    have hne := fiberSet3_nonempty k (d + 1) v
    rcases Finset.exists_mem_eq_sup' hne (fun y => zP3 1 p (k + (d + 1)) y) with ⟨y, hy_mem, hy_eq⟩
    have hy_proj : projMod3Le (Nat.le_add_right k (d + 1)) y = v := (Finset.mem_filter.mp hy_mem).2
    have h2y_mem : (2 : ZMod (3 ^ (k + (d + 1)))) * y ∈ fiberSet3 k (d + 1) (2 * v) := by
      simp only [fiberSet3, Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_ofNat, hy_proj]
    have h2y_le : zP3 1 p (k + (d + 1)) (2 * y) ≤ M1 (2 * v) :=
      Finset.le_sup' (fun z => zP3 1 p (k + (d + 1)) z) h2y_mem
    have h2term := liftEP3_two_term_eq 1 p hp0 hp1 (k + d) (hP3 1 p (k + d)) y
    change hP3 1 p (k + (d + 1)) y - (1 - p) * hP3 1 p (k + (d + 1)) (2 * y) = _ at h2term
    have hy_mod3 : y.val % 3 = v.val % 3 := by
      have hv_cast : v = (y.val : ZMod (3 ^ k)) := by
        rw [← hy_proj]; unfold projMod3Le
        conv_lhs => rw [← ZMod.natCast_zmod_val y]; rw [map_natCast]
      rw [hv_cast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    have hcond : (2 ^ 1 * y.val) % 3 = 1 ↔ v.val % 3 = 2 := by omega
    have hz_eq : M1 v = zP3 1 p (k + (d + 1)) y := hy_eq
    by_cases hv2 : v.val % 3 = 2
    · have hact : (2 ^ 1 * y.val) % 3 = 1 := hcond.mpr hv2
      simp only [hact, ↓reduceIte] at h2term
      simp only [hv2, ↓reduceIte]
      set xy : ZMod (3 ^ (k + d)) := ((((2 : ZMod (3 ^ (k + (d + 1)))) ^ 1 * y - 1).val / 3 : ℕ) : ZMod (3 ^ (k + d)))
      set w : ZMod (3 ^ k) := projMod3Le (Nat.le_add_right k d) xy
      -- Show w = fiberLift3 k v j for some j < 3
      have hw_ex : ∃ j : ℕ, j < 3 ∧ w = fiberLift3 k v j := by
        have hpos_y : 1 ≤ 2 * y.val := by omega
        set my := (2 * y.val - 1) / 3
        have h3my : 3 * my = 2 * y.val - 1 := by dsimp only [my]; omega
        have hxy_cast : xy = (my : ZMod (3 ^ (k + d))) := by
          dsimp only [xy]; simp only [pow_one]
          have hbig : (2 : ZMod (3 ^ (k + (d + 1)))) * y - 1 = ((3 * my : ℕ) : ZMod (3 ^ (k + (d + 1)))) := by
            rw [h3my, Nat.cast_sub hpos_y]; conv_lhs => rw [← ZMod.natCast_zmod_val y]
            push_cast; rfl
          have hdiv : (3 * my % 3 ^ (k + (d + 1))) / 3 = my % 3 ^ (k + d) := by
            rw [show k + (d + 1) = (k + d) + 1 by omega, pow_succ' 3 (k + d),
              Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
          rw [hbig, ZMod.val_natCast, hdiv]
          apply ZMod.val_injective (3 ^ (k + d)); rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]
        have hw_cast : w = (my : ZMod (3 ^ k)) := by
          dsimp only [w]; rw [hxy_cast]; unfold projMod3Le; rw [map_natCast]
        have hv_val : v.val = y.val % 3 ^ k := by
          have hv_c : v = (y.val : ZMod (3 ^ k)) := by
            rw [← hy_proj]; unfold projMod3Le
            conv_lhs => rw [← ZMod.natCast_zmod_val y]; rw [map_natCast]
          rw [hv_c, ZMod.val_natCast]
        set zv := (2 : ZMod (3 ^ k)) * v - 1
        set mv := zv.val / 3
        have hzv_mod3 : zv.val % 3 = 0 := by
          have hz1 : zv + 1 = (2 : ZMod (3 ^ k)) * v := sub_add_cancel _ _
          have h1 : (zv + 1).val % 3 = (zv.val + 1) % 3 := by
            have heq : zv + 1 = ((zv.val + 1 : ℕ) : ZMod (3 ^ k)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val zv]
              push_cast; rfl
            rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
          have h2 : ((2 : ZMod (3 ^ k)) * v).val % 3 = 1 := by
            rw [val_mod3_mul_two k (by omega) v]; omega
          rw [hz1] at h1; omega
        have h3mv : 3 * mv = zv.val := by dsimp only [mv]; omega
        have h3_cong : ((3 * mv : ℕ) : ZMod (3 ^ k)) = ((3 * my : ℕ) : ZMod (3 ^ k)) := by
          rw [h3mv, ZMod.natCast_zmod_val, h3my, Nat.cast_sub hpos_y]
          dsimp only [zv]
          have hyc : (y.val : ZMod (3 ^ k)) = v := by
            conv_rhs => rw [← hy_proj]
            unfold projMod3Le
            conv_rhs => rw [← ZMod.natCast_zmod_val y]
            rw [map_natCast]
          push_cast; rw [hyc]
        have h3k_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ' 3 (k - 1)]
        have hmv_lt : mv < 3 ^ (k - 1) := by have := zv.val_lt; omega
        have hmod_eq : my % 3 ^ (k - 1) = mv := by
          have hval := congrArg ZMod.val h3_cong
          rw [ZMod.val_natCast, ZMod.val_natCast, h3k_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hval
          have hdiv := congrArg (· / 3) hval
          rw [Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide),
            Nat.mod_eq_of_lt hmv_lt] at hdiv
          exact hdiv.symm
        have hw_mod : w.val % 3 ^ (k - 1) = mv := by
          rw [hw_cast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega)), hmod_eq]
        set j := w.val / 3 ^ (k - 1)
        have hj_lt : j < 3 := by have := w.val_lt; exact Nat.div_lt_of_lt_mul (by omega)
        refine ⟨j, hj_lt, ?_⟩
        unfold fiberLift3
        apply ZMod.val_injective (3 ^ k)
        have hdm : mv + j * 3 ^ (k - 1) = w.val := by
          rw [← hw_mod]; dsimp only [j]; have := Nat.div_add_mod w.val (3 ^ (k - 1)); linarith
        change w.val = ((mv + j * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k)).val
        rw [hdm, ZMod.val_natCast, Nat.mod_eq_of_lt w.val_lt]
      rcases hw_ex with ⟨j, hj_lt, hw_eq⟩
      have hxy_le_mask : zP3 1 p (k + d) xy ≤ unitMask k M0 w := by
        have hw_mod3 : w.val % 3 = xy.val % 3 := by
          have hwc : w = (xy.val : ZMod (3 ^ k)) := by
            dsimp only [w]; unfold projMod3Le
            conv_lhs => rw [← ZMod.natCast_zmod_val xy]; rw [map_natCast]
          rw [hwc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
        unfold unitMask
        by_cases hw0 : w.val % 3 = 0
        · simp only [hw0, ↓reduceIte]
          have hxy0 : xy.val % 3 = 0 := by omega
          unfold zP3; rw [hP3_zero_on_mul3 1 p (k + d) (by omega) xy hxy0, mul_zero]
        · simp only [hw0, ↓reduceIte]
          have hxy_mem : xy ∈ fiberSet3 k d w := by
            simp only [fiberSet3, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
          exact Finset.le_sup' (fun z => zP3 1 p (k + d) z) hxy_mem
      have hmask_le_max : unitMask k M0 w ≤
          maxTriple (unitMask k M0 (fiberLift3 k v 0))
            (unitMask k M0 (fiberLift3 k v 1)) (unitMask k M0 (fiberLift3 k v 2)) := by
        rw [hw_eq]; unfold maxTriple
        interval_cases j
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _
      have hz2 : zP3 1 p (k + (d + 1)) y - (1 - p) * zP3 1 p (k + (d + 1)) (2 * y) =
          (3 * p) * zP3 1 p (k + d) xy := by
        unfold zP3; dsimp only [xy]; linear_combination (2 / 3 : ℝ) * h2term
      have hle_total : M1 v - (1 - p) * M1 (2 * v) ≤ (3 * p) * zP3 1 p (k + d) xy := by
        rw [hz_eq]; nlinarith
      nlinarith
    · have hnot : (2 ^ 1 * y.val) % 3 ≠ 1 := fun h => hv2 (hcond.mp h)
      simp only [hnot, ↓reduceIte] at h2term
      simp only [hv2, ↓reduceIte]
      have hz2 : zP3 1 p (k + (d + 1)) y - (1 - p) * zP3 1 p (k + (d + 1)) (2 * y) = 0 := by
        unfold zP3; linear_combination (2 / 3 : ℝ) * h2term
      rw [hz_eq]; nlinarith
  have hM1_eq : ∀ u ∈ unitSet3 k, M1 u = unitDblRes k (1 - p) (fun v => M1 v - (1 - p) * M1 (2 * v)) u :=
    unitDblRes_unique k (by omega) (1 - p) (by linarith) (by linarith) _ M1 (fun _ _ => rfl)
  intro u hu
  rw [hM1_eq u hu]
  exact unitDblRes_mono k (by omega) (1 - p) (by linarith) (by linarith) _ _ hstep_le u hu

/-- **Theorem 3.1 (`[MG3]` FORMAL BARRIER `#52` — Unified All-`L^s` (`s ∈ (1, ∞]`, Including `L^∞`!)
Zero-Table Positivity Obstruction on `U_3(k)` for EVERY `k ≥ 2` and EVERY `p ∈ (0, 1)`)**:
1. **Strict Pointwise `L^s` & `L^∞` Expansion on `zP3 1 p k`**:
   `∀ k ≥ 2, ∀ p ∈ (0, 1), ∀ s > 1`:
   - `∀ u ∈ unitSet3 k, phiAM k p (zP3 1 p k) u = zP3 1 p k u`,
   - `∀ u ∈ unitSet3 k, zP3 1 p k u < phiLs k p s (zP3 1 p k) u ∧ phiLs k p s (zP3 1 p k) u ≤ phiMax k p (zP3 1 p k) u`,
   - Exact unconditional `L^∞` fiber-max dominance (`∀ d : ℕ, ∀ u ∈ unitSet3 k`):
     `maxProfile k (d + 1) p u ≤ phiMax k p (maxProfile k d p) u`;
2. **Uniform Strictly Positive Margin `ε > 0`, Exponential Growth `(1 + ε)^n`, Universal Collatz–Wielandt
   No-Go (`1 + ε ≤ λ` & `1 < λ`), & Universal `L^r` (`∀ r ≥ 1`) / `L^∞` Norm No-Go (`1 + ε ≤ C` & `1 < C`)**:
   For EVERY `k ≥ 2`, EVERY `p ∈ (0, 1)`, and EVERY `s > 1`, there exists `ε > 0` such that:
   - `(1 + ε)^n * z u ≤ (phiLs k p s)^[n] z u ≤ (phiMax k p)^[n] z u` (`∀ n : ℕ, ∀ u ∈ unitSet3 k`);
   - For ANY strictly positive test profile `g > 0` on `U_3(k)` and ANY `λ : ℝ`:
     `(∀ u ∈ unitSet3 k, phiLs k p s g u ≤ λ * g u) → 1 + ε ≤ λ ∧ 1 < λ` (and identically for `phiMax`);
   - For ANY `r ≥ 1` and ANY `C ≥ 0`:
     `∑_{U_3(k)} (phiLs z)^r ≤ C^r * ∑_{U_3(k)} z^r → 1 + ε ≤ C ∧ 1 < C` (and identically for `phiMax` and `L^∞` `sup'`). -/
theorem formal_barrier_52_unified_all_Ls_and_Linf_positivity_obstruction :
    (∀ (k : ℕ) (hk : 2 ≤ k), ∀ (p : ℝ), 0 < p → p < 1 →
      (∀ u ∈ unitSet3 k, phiAM k p (zP3 1 p k) u = zP3 1 p k u) ∧
      (∀ (d : ℕ), ∀ u ∈ unitSet3 k, maxProfile k (d + 1) p u ≤ phiMax k p (maxProfile k d p) u) ∧
      ∀ (s : ℝ), 1 < s →
        (∀ u ∈ unitSet3 k, zP3 1 p k u < phiLs k p s (zP3 1 p k) u ∧
          phiLs k p s (zP3 1 p k) u ≤ phiMax k p (zP3 1 p k) u) ∧
        ∃ ε : ℝ, 0 < ε ∧
          (∀ (n : ℕ), ∀ u ∈ unitSet3 k,
            (1 + ε) ^ n * zP3 1 p k u ≤ (phiLs k p s)^[n] (zP3 1 p k) u ∧
            (phiLs k p s)^[n] (zP3 1 p k) u ≤ (phiMax k p)^[n] (zP3 1 p k) u) ∧
          (∀ (g : ZMod (3 ^ k) → ℝ) (lam : ℝ), (∀ u ∈ unitSet3 k, 0 < g u) →
            (∀ u ∈ unitSet3 k, phiLs k p s g u ≤ lam * g u) → 1 + ε ≤ lam ∧ 1 < lam) ∧
          (∀ (g : ZMod (3 ^ k) → ℝ) (lam : ℝ), (∀ u ∈ unitSet3 k, 0 < g u) →
            (∀ u ∈ unitSet3 k, phiMax k p g u ≤ lam * g u) → 1 + ε ≤ lam ∧ 1 < lam) ∧
          (∀ (r C : ℝ), 1 ≤ r → 0 ≤ C →
            (∑ u ∈ unitSet3 k, (phiLs k p s (zP3 1 p k) u) ^ r ≤
              C ^ r * ∑ u ∈ unitSet3 k, (zP3 1 p k u) ^ r) → 1 + ε ≤ C ∧ 1 < C) ∧
          (∀ (C : ℝ), 0 ≤ C →
            (∀ u ∈ unitSet3 k, phiMax k p (zP3 1 p k) u ≤
              C * (unitSet3 k).sup' ⟨1, by have := two_pow_mem_unitSet3 k 0 (by omega); simpa only [pow_zero] using this⟩
                (zP3 1 p k)) → 1 + ε ≤ C ∧ 1 < C)) := by
  intro k hk p hp0 hp1
  have h1_mem : (1 : ZMod (3 ^ k)) ∈ unitSet3 k := by
    have := two_pow_mem_unitSet3 k 0 (by omega); simpa only [pow_zero] using this
  have hne : (unitSet3 k).Nonempty := ⟨1, h1_mem⟩
  set z := zP3 1 p k
  have hz_pos : ∀ u ∈ unitSet3 k, 0 < z u := fun u hu => by
    dsimp only [z]; unfold zP3; exact mul_pos (by norm_num) ((hP3_nonneg_and_unit_pos 1 p hp0 hp1 k).2 (by omega) u hu)
  have hz_nn : ∀ u ∈ unitSet3 k, 0 ≤ z u := fun u hu => le_of_lt (hz_pos u hu)
  refine ⟨phiAM_zP3_fixed k hk p hp0 hp1, fun d => maxProfile_step_le_phiMax k d hk p hp0 hp1, ?_⟩
  intro s hs
  have hstrict := phiLs_zP3_strict_gt k hk p s hp0 hp1 hs
  have hle_max := phiLs_le_phiMax k hk p s hp0 hp1 hs z hz_nn
  refine ⟨fun u hu => ⟨hstrict u hu, hle_max u hu⟩, ?_⟩
  set ε := (unitSet3 k).inf' hne (fun u => (phiLs k p s z u - z u) / z u)
  have hε_pos : 0 < ε := by
    dsimp only [ε]; rw [Finset.lt_inf'_iff]
    intro u hu; exact div_pos (by linarith [hstrict u hu]) (hz_pos u hu)
  have hstep_eps : ∀ u ∈ unitSet3 k, (1 + ε) * z u ≤ phiLs k p s z u := fun u hu => by
    have hle : ε ≤ (phiLs k p s z u - z u) / z u := Finset.inf'_le _ hu
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (hz_pos u hu))
    rw [div_mul_cancel₀ _ (ne_of_gt (hz_pos u hu))] at hmul; linarith
  have h1ε_nn : 0 ≤ 1 + ε := by linarith
  -- Exponential growth by induction on n
  have hiter : ∀ (n : ℕ), ∀ u ∈ unitSet3 k,
      (1 + ε) ^ n * z u ≤ (phiLs k p s)^[n] z u ∧
      (phiLs k p s)^[n] z u ≤ (phiMax k p)^[n] z u := by
    intro n; induction n with
    | zero => intro u _; simp
    | succ n ih =>
      have hnn_n : ∀ u ∈ unitSet3 k, 0 ≤ (phiLs k p s)^[n] z u := fun u hu =>
        le_trans (mul_nonneg (pow_nonneg h1ε_nn n) (hz_nn u hu)) (ih u hu).1
      intro u hu
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      constructor
      · have h1 := phiLs_mono k hk p s hp0 hp1 hs
          (fun v => (1 + ε) ^ n * z v) ((phiLs k p s)^[n] z)
          (fun v hv => mul_nonneg (pow_nonneg h1ε_nn n) (hz_nn v hv))
          (fun v hv => (ih v hv).1) u hu
        rw [phiLs_smul k p s ((1 + ε) ^ n) hs (pow_nonneg h1ε_nn n) z hz_nn u] at h1
        have h2 := mul_le_mul_of_nonneg_left (hstep_eps u hu) (pow_nonneg h1ε_nn n)
        rw [pow_succ (1 + ε) n]; linarith
      · exact le_trans (phiLs_le_phiMax k hk p s hp0 hp1 hs _ hnn_n u hu)
          (phiMax_mono k hk p hp0 hp1 _ _ (fun v hv => (ih v hv).2) u hu)
  -- Collatz-Wielandt for phiLs
  have hcw_Ls : ∀ (g : ZMod (3 ^ k) → ℝ) (lam : ℝ), (∀ u ∈ unitSet3 k, 0 < g u) →
      (∀ u ∈ unitSet3 k, phiLs k p s g u ≤ lam * g u) → 1 + ε ≤ lam ∧ 1 < lam := by
    intro g lam hg_pos hsub
    rcases Finset.exists_mem_eq_inf' hne (fun u => g u / z u) with ⟨u0, hu0_mem, hu0_eq⟩
    set c := (unitSet3 k).inf' hne (fun u => g u / z u)
    have hc_pos : 0 < c := by
      dsimp only [c]; rw [Finset.lt_inf'_iff]; intro u hu; exact div_pos (hg_pos u hu) (hz_pos u hu)
    have hcz_le : ∀ u ∈ unitSet3 k, c * z u ≤ g u := fun u hu => by
      have hle : c ≤ g u / z u := Finset.inf'_le _ hu
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (hz_pos u hu))
      rw [div_mul_cancel₀ _ (ne_of_gt (hz_pos u hu))] at hmul; exact hmul
    have hcz_eq : c * z u0 = g u0 := by
      change c = g u0 / z u0 at hu0_eq
      rw [hu0_eq, div_mul_cancel₀ _ (ne_of_gt (hz_pos u0 hu0_mem))]
    have hmono := phiLs_mono k hk p s hp0 hp1 hs (fun v => c * z v) g
      (fun v hv => mul_nonneg (le_of_lt hc_pos) (hz_nn v hv)) hcz_le u0 hu0_mem
    rw [phiLs_smul k p s c hs (le_of_lt hc_pos) z hz_nn u0] at hmono
    have h1 := mul_le_mul_of_nonneg_left (hstep_eps u0 hu0_mem) (le_of_lt hc_pos)
    have h2 := hsub u0 hu0_mem
    have hcz0_pos : 0 < c * z u0 := mul_pos hc_pos (hz_pos u0 hu0_mem)
    rw [← hcz_eq] at h2
    have hassoc : (1 + ε) * (c * z u0) = c * ((1 + ε) * z u0) := by ring
    have hlam : (1 + ε) * (c * z u0) ≤ lam * (c * z u0) := by linarith
    have hle : 1 + ε ≤ lam := le_of_mul_le_mul_right hlam hcz0_pos
    exact ⟨hle, by linarith⟩
  -- Collatz-Wielandt for phiMax (immediate from phiLs ≤ phiMax!)
  have hcw_Max : ∀ (g : ZMod (3 ^ k) → ℝ) (lam : ℝ), (∀ u ∈ unitSet3 k, 0 < g u) →
      (∀ u ∈ unitSet3 k, phiMax k p g u ≤ lam * g u) → 1 + ε ≤ lam ∧ 1 < lam := fun g lam hg hsub =>
    hcw_Ls g lam hg (fun u hu => le_trans (phiLs_le_phiMax k hk p s hp0 hp1 hs g (fun v hv => le_of_lt (hg v hv)) u hu) (hsub u hu))
  -- L^r norm No-Go
  have hLr : ∀ (r C : ℝ), 1 ≤ r → 0 ≤ C →
      (∑ u ∈ unitSet3 k, (phiLs k p s z u) ^ r ≤ C ^ r * ∑ u ∈ unitSet3 k, (z u) ^ r) →
      1 + ε ≤ C ∧ 1 < C := by
    intro r C hr hC hnorm
    have hr0 : 0 < r := by linarith
    have hsum_pos : 0 < ∑ u ∈ unitSet3 k, (z u) ^ r := by
      have h1p : 0 < (z 1) ^ r := Real.rpow_pos_of_pos (hz_pos 1 h1_mem) r
      have hle := Finset.single_le_sum (f := fun u => (z u) ^ r)
        (fun u hu => Real.rpow_nonneg (hz_nn u hu) r) h1_mem
      linarith
    have hlb : (1 + ε) ^ r * ∑ u ∈ unitSet3 k, (z u) ^ r ≤
        ∑ u ∈ unitSet3 k, (phiLs k p s z u) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu => ?_)
      rw [← Real.mul_rpow h1ε_nn (hz_nn u hu)]
      exact Real.rpow_le_rpow (mul_nonneg h1ε_nn (hz_nn u hu)) (hstep_eps u hu) (le_of_lt hr0)
    have hpow_le : (1 + ε) ^ r ≤ C ^ r := le_of_mul_le_mul_right (le_trans hlb hnorm) hsum_pos
    have hle : 1 + ε ≤ C := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg h1ε_nn r) hpow_le (by positivity : (0 : ℝ) ≤ 1 / r)
      rw [← Real.rpow_mul h1ε_nn, ← Real.rpow_mul hC, mul_one_div_cancel (ne_of_gt hr0),
        Real.rpow_one, Real.rpow_one] at h1
      exact h1
    exact ⟨hle, by linarith⟩
  -- L^∞ norm No-Go
  have hLinf : ∀ (C : ℝ), 0 ≤ C →
      (∀ u ∈ unitSet3 k, phiMax k p z u ≤ C * (unitSet3 k).sup' hne z) →
      1 + ε ≤ C ∧ 1 < C := by
    intro C _ hsup
    rcases Finset.exists_mem_eq_sup' hne z with ⟨u0, hu0_mem, hu0_eq⟩
    have h1 := hsup u0 hu0_mem
    rw [hu0_eq] at h1
    have h2 := le_trans (hstep_eps u0 hu0_mem) (hle_max u0 hu0_mem)
    have hle : 1 + ε ≤ C := le_of_mul_le_mul_right (le_trans h2 h1) (hz_pos u0 hu0_mem)
    exact ⟨hle, by linarith⟩
  exact ⟨ε, hε_pos, hiter, hcw_Ls, hcw_Max, hLr, hLinf⟩


/-!
## Section 4: Exact `3`-Line Bulk `u ≡ 7 (mod 9)` `(4w, 2w)` Doubling-Resonance & `mod 27`
## Refinement Theorem Separating `SHIFT (v_min = 0)` vs `TRUE (v_min = 1)` & `V ≥ 2 (v_min = 2)` (`[MG1]` + `[MH1]`)
-/

/-- Unified `v_min`-preimage map `ZMod (3 ^ (N + 1)) → ZMod (3 ^ N)` matching `liftEP3 v_min`. -/
def preStep3 (v_min N : ℕ) (y : ZMod (3 ^ (N + 1))) : ZMod (3 ^ N) :=
  if (2 ^ v_min * y.val) % 3 = 1 then
    ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

private lemma preStep3_of_nat (v_min M : ℕ) (y : ZMod (3 ^ (M + 1))) (n e : ℕ)
    (he : (if (2 ^ v_min * y.val) % 3 = 1 then v_min else v_min + 1) = e)
    (hcong : ((3 * n + 1 : ℕ) : ZMod (3 ^ (M + 1))) = (2 : ZMod (3 ^ (M + 1))) ^ e * y) :
    preStep3 v_min M y = (n : ZMod (3 ^ M)) := by
  have hsub : (2 : ZMod (3 ^ (M + 1))) ^ e * y - 1 = ((3 * n : ℕ) : ZMod (3 ^ (M + 1))) := by
    rw [← hcong, Nat.cast_add, Nat.cast_one]; ring
  have hdiv : ((2 : ZMod (3 ^ (M + 1))) ^ e * y - 1).val / 3 = n % 3 ^ M := by
    rw [hsub, ZMod.val_natCast, pow_succ' 3 M, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
  unfold preStep3
  by_cases hact : (2 ^ v_min * y.val) % 3 = 1
  · simp only [hact, ↓reduceIte] at he ⊢
    rw [he, hdiv]
    apply ZMod.val_injective (3 ^ M); rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]
  · simp only [hact, ↓reduceIte] at he ⊢
    rw [he, hdiv]
    apply ZMod.val_injective (3 ^ M); rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]

private lemma div3_cast_of_mul3 (M n : ℕ) (z : ZMod (3 ^ (M + 1)))
    (hz : z = ((3 * n : ℕ) : ZMod (3 ^ (M + 1)))) :
    ((z.val / 3 : ℕ) : ZMod (3 ^ M)) = (n : ZMod (3 ^ M)) := by
  rw [hz, ZMod.val_natCast, pow_succ' 3 M, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
  apply ZMod.val_injective (3 ^ M); rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]

private lemma zmod_val_mod3_of_natCast (M n : ℕ) (hM : 1 ≤ M) (z : ZMod (3 ^ M))
    (hz : z = (n : ZMod (3 ^ M))) : z.val % 3 = n % 3 := by
  rw [hz, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma shift_passive_deltaYP3_doubling (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : 1 ≤ k) (z : ZMod (3 ^ (k + 1))) (hz2 : z.val % 3 = 2) :
    deltaYP3 0 p k z = (1 - p) * deltaYP3 0 p k (2 * z) := by
  have hnot_top : (2 ^ 0 * z.val) % 3 ≠ 1 := by simp only [pow_zero, one_mul]; omega
  have htop := liftEP3_two_term_eq 0 p hp0 hp1 k (hP3 0 p k) z
  change hP3 0 p (k + 1) z - (1 - p) * hP3 0 p (k + 1) (2 * z) = _ at htop
  simp only [hnot_top, ↓reduceIte] at htop
  have hproj_mod : (projMod3 k z).val % 3 = 2 := by rw [projMod3_mod3_eq k hk z, hz2]
  have hnot_bot : (2 ^ 0 * (projMod3 k z).val) % 3 ≠ 1 := by simp only [pow_zero, one_mul]; omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hbot := liftEP3_two_term_eq 0 p hp0 hp1 m (hP3 0 p m) (projMod3 (m + 1) z)
  change hP3 0 p (m + 1) (projMod3 (m + 1) z) -
    (1 - p) * hP3 0 p (m + 1) (2 * projMod3 (m + 1) z) = _ at hbot
  simp only [hnot_bot, ↓reduceIte] at hbot
  have h2proj : (2 : ZMod (3 ^ (m + 1))) * projMod3 (m + 1) z = projMod3 (m + 1) (2 * z) := by
    rw [map_mul, map_ofNat]
  rw [h2proj] at hbot
  unfold deltaYP3; linarith

/-- **Theorem 4.1 (`[MG1]` + `[MH1]` Exact `3`-Line Bulk `u ≡ 7 (mod 9)` `(4w, 2w)` Doubling-Resonance
& `mod 27` Refinement Theorem Separating `SHIFT (v_min = 0)` vs `TRUE (v_min = 1)` & `V ≥ 2 (v_min = 2)`)**:
For EVERY `k ≥ 1`, EVERY `p ∈ (0, 1)`, and EVERY `u : ZMod (3 ^ (k + 3))`:
1. **`SHIFT (v_min = 0)` Bulk `u ≡ 7 (mod 9)` Homogeneous `(4w, 2w)` Collapse & `mod 27` Lock**:
   Let `y_1 = preStep3 0 (k + 2) u`, `y_2 = preStep3 0 (k + 2) (t4Map3 (k + 3) u)`,
   `w = (((t4Map3 (k + 2) y_1).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))`,
   `p_1 = preStep3 0 (k + 1) (t4Iter3 (k + 2) 2 y_1)`, and `p_2 = preStep3 0 (k + 1) y_2`.
   Whenever `u.val % 9 = 7`:
   - `y_1.val % 3 = 2`, `(t4Map3 (k + 2) y_1).val % 3 = 0` (`deltaYP3 0 p (k + 1) (t4Map3 (k + 2) y_1) = 0`),
   - `y_2 = 8 * y_1 + 3`, `y_2.val % 3 = 1`,
   - **`p_1 = 4 * w`**, **`p_2 = 2 * w`**, and **`p_1 = 2 * p_2`** (exact homogeneous doubling collapse!);
   - **`[MH1]` `u ≡ 16 (mod 27)` Bulk Doubling Lock**: `u.val % 27 = 16 → deltaYP3 0 p k p_2 = (1 - p) * deltaYP3 0 p k p_1`;
   - **`[MH1]` `u ≡ 7 (mod 27)` Double Dead-Zone Cancellation**: `u.val % 27 = 7 → deltaYP3 0 p k p_1 = 0 ∧ deltaYP3 0 p k p_2 = 0`!
2. **`TRUE (v_min = 1)` Non-Homogeneous `p_1 - 16 p_2 = 1 ≠ 0` Separation**:
   Let `y_1 = preStep3 1 (k + 2) u`, `y_2 = preStep3 1 (k + 2) (t4Map3 (k + 3) u)`.
   - For ALL `u.val % 3 = 1`: **`y_2 = 2 * y_1 + 1`**;
   - On the dead-zone class `u.val % 9 = 4`: `(t4Map3 (k + 2) y_1).val % 3 = 0`, `y_2.val % 3 = 2`,
     `p_1 = preStep3 1 (k + 1) (t4Iter3 (k + 2) 2 y_1) = 16 * w + 1`, `p_2 = preStep3 1 (k + 1) y_2 = w`,
     and **`p_1 - 16 * p_2 = 1 ≠ 0`**!
3. **`V ≥ 2 (v_min = 2)` Double Dead-Zone & `p_2 - 2 p_1 = 15 ≠ 0` Separation**:
   Let `y_1 = preStep3 2 (k + 2) u`, `y_2 = preStep3 2 (k + 2) (t4Map3 (k + 3) u)`.
   - For ALL `u.val % 3 = 1`: **`y_2 = 8 * y_1 + 5`**;
   - On `u.val % 9 = 4`: `(t4Map3 (k + 2) y_1).val % 3 = 0`, **`y_2.val % 3 = 0`** (`deltaYP3 2 p (k + 1) y_2 = 0`!),
     `p_1 = preStep3 2 (k + 1) (t4Iter3 (k + 2) 2 y_1) = 16 * w + 1`,
     `p_2 = preStep3 2 (k + 1) (t4Map3 (k + 2) y_2) = 32 * w + 17`,
     and **`p_2 - 2 * p_1 = 15 ≠ 0`**! -/
theorem exact_shift_bulk_mod9_doubling_resonance_and_true_v2_nonhomogeneous_separation :
    (∀ (k : ℕ), 1 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 → ∀ (u : ZMod (3 ^ (k + 3))),
      u.val % 9 = 7 →
        let y1 := preStep3 0 (k + 2) u
        let y2 := preStep3 0 (k + 2) (t4Map3 (k + 3) u)
        let w : ZMod (3 ^ (k + 1)) := (((t4Map3 (k + 2) y1).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
        let p1 := preStep3 0 (k + 1) (t4Iter3 (k + 2) 2 y1)
        let p2 := preStep3 0 (k + 1) y2
        y1.val % 3 = 2 ∧
        (t4Map3 (k + 2) y1).val % 3 = 0 ∧
        deltaYP3 0 p (k + 1) (t4Map3 (k + 2) y1) = 0 ∧
        y2 = 8 * y1 + 3 ∧
        y2.val % 3 = 1 ∧
        p1 = 4 * w ∧
        p2 = 2 * w ∧
        p1 = 2 * p2 ∧
        (u.val % 27 = 16 → deltaYP3 0 p k p2 = (1 - p) * deltaYP3 0 p k p1) ∧
        (u.val % 27 = 7 → deltaYP3 0 p k p1 = 0 ∧ deltaYP3 0 p k p2 = 0)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 → ∀ (u : ZMod (3 ^ (k + 3))),
      u.val % 3 = 1 →
        let y1 := preStep3 1 (k + 2) u
        let y2 := preStep3 1 (k + 2) (t4Map3 (k + 3) u)
        y2 = 2 * y1 + 1 ∧
        (u.val % 9 = 4 →
          let w : ZMod (3 ^ (k + 1)) := (((t4Map3 (k + 2) y1).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
          let p1 := preStep3 1 (k + 1) (t4Iter3 (k + 2) 2 y1)
          let p2 := preStep3 1 (k + 1) y2
          (t4Map3 (k + 2) y1).val % 3 = 0 ∧
          deltaYP3 1 p (k + 1) (t4Map3 (k + 2) y1) = 0 ∧
          y2.val % 3 = 2 ∧
          p1 = 16 * w + 1 ∧
          p2 = w ∧
          p1 - 16 * p2 = 1 ∧
          p1 - 16 * p2 ≠ 0)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 → ∀ (u : ZMod (3 ^ (k + 3))),
      u.val % 3 = 1 →
        let y1 := preStep3 2 (k + 2) u
        let y2 := preStep3 2 (k + 2) (t4Map3 (k + 3) u)
        y2 = 8 * y1 + 5 ∧
        (u.val % 9 = 4 →
          let w : ZMod (3 ^ (k + 1)) := (((t4Map3 (k + 2) y1).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
          let p1 := preStep3 2 (k + 1) (t4Iter3 (k + 2) 2 y1)
          let p2 := preStep3 2 (k + 1) (t4Map3 (k + 2) y2)
          (t4Map3 (k + 2) y1).val % 3 = 0 ∧
          deltaYP3 2 p (k + 1) (t4Map3 (k + 2) y1) = 0 ∧
          y2.val % 3 = 0 ∧
          deltaYP3 2 p (k + 1) y2 = 0 ∧
          p1 = 16 * w + 1 ∧
          p2 = 32 * w + 17 ∧
          p2 - 2 * p1 = 15 ∧
          p2 - 2 * p1 ≠ 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: SHIFT (v_min = 0) on u ≡ 7 (mod 9)
    intro k hk p hp0 hp1 u hu9
    set a := u.val / 9
    have hu_eq : u.val = 9 * a + 7 := by dsimp only [a]; omega
    have hu_cast : u = ((9 * a + 7 : ℕ) : ZMod (3 ^ (k + 3))) := by
      rw [← hu_eq, ZMod.natCast_zmod_val]
    set y1 := preStep3 0 (k + 2) u
    set y2 := preStep3 0 (k + 2) (t4Map3 (k + 3) u)
    set w : ZMod (3 ^ (k + 1)) := (((t4Map3 (k + 2) y1).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
    set p1 := preStep3 0 (k + 1) (t4Iter3 (k + 2) 2 y1)
    set p2 := preStep3 0 (k + 1) y2
    have hy1 : y1 = ((3 * a + 2 : ℕ) : ZMod (3 ^ (k + 2))) := by
      apply preStep3_of_nat 0 (k + 2) u (3 * a + 2) 0
      · have hact : (2 ^ 0 * u.val) % 3 = 1 := by simp only [pow_zero, one_mul]; omega
        simp only [hact, ↓reduceIte]
      · rw [pow_zero, one_mul, hu_cast]; push_cast; ring
    have hy1_mod : y1.val % 3 = 2 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (3 * a + 2) (by omega) y1 hy1]; omega
    have ht4_y1 : t4Map3 (k + 2) y1 = ((3 * (4 * a + 3) : ℕ) : ZMod (3 ^ (k + 2))) := by
      unfold t4Map3; rw [hy1]; push_cast; ring
    have ht4_y1_mod : (t4Map3 (k + 2) y1).val % 3 = 0 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (3 * (4 * a + 3)) (by omega) _ ht4_y1]; omega
    have hw : w = ((4 * a + 3 : ℕ) : ZMod (3 ^ (k + 1))) :=
      div3_cast_of_mul3 (k + 1) (4 * a + 3) (t4Map3 (k + 2) y1) ht4_y1
    have ht42_y1 : t4Iter3 (k + 2) 2 y1 = ((16 * (3 * a + 2) + 5 : ℕ) : ZMod (3 ^ (k + 2))) := by
      change t4Map3 (k + 2) (t4Map3 (k + 2) y1) = _
      rw [ht4_y1]; unfold t4Map3; push_cast; ring
    have ht42_mod : (t4Iter3 (k + 2) 2 y1).val % 3 = 1 := by
      rw [zmod_val_mod3_of_natCast (k + 2) _ (by omega) _ ht42_y1]; omega
    have hp1_nat : p1 = ((4 * (4 * a + 3) : ℕ) : ZMod (3 ^ (k + 1))) := by
      apply preStep3_of_nat 0 (k + 1) (t4Iter3 (k + 2) 2 y1) (4 * (4 * a + 3)) 0
      · have hact : (2 ^ 0 * (t4Iter3 (k + 2) 2 y1).val) % 3 = 1 := by
          simp only [pow_zero, one_mul]; exact ht42_mod
        simp only [hact, ↓reduceIte]
      · rw [pow_zero, one_mul, ht42_y1]; push_cast; ring
    have hp1_w : p1 = 4 * w := by rw [hp1_nat, hw]; push_cast; ring
    have ht4_u : t4Map3 (k + 3) u = ((36 * a + 29 : ℕ) : ZMod (3 ^ (k + 3))) := by
      unfold t4Map3; rw [hu_cast]; push_cast; ring
    have ht4_u_mod : (t4Map3 (k + 3) u).val % 3 = 2 := by
      rw [zmod_val_mod3_of_natCast (k + 3) (36 * a + 29) (by omega) _ ht4_u]; omega
    have hy2 : y2 = ((24 * a + 19 : ℕ) : ZMod (3 ^ (k + 2))) := by
      apply preStep3_of_nat 0 (k + 2) (t4Map3 (k + 3) u) (24 * a + 19) 1
      · have hnot : (2 ^ 0 * (t4Map3 (k + 3) u).val) % 3 ≠ 1 := by
          simp only [pow_zero, one_mul]; omega
        simp only [hnot, ↓reduceIte]
      · rw [pow_one, ht4_u]; push_cast; ring
    have hy2_y1 : y2 = 8 * y1 + 3 := by rw [hy2, hy1]; push_cast; ring
    have hy2_mod : y2.val % 3 = 1 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (24 * a + 19) (by omega) y2 hy2]; omega
    have hp2_nat : p2 = ((2 * (4 * a + 3) : ℕ) : ZMod (3 ^ (k + 1))) := by
      apply preStep3_of_nat 0 (k + 1) y2 (2 * (4 * a + 3)) 0
      · have hact : (2 ^ 0 * y2.val) % 3 = 1 := by simp only [pow_zero, one_mul]; exact hy2_mod
        simp only [hact, ↓reduceIte]
      · rw [pow_zero, one_mul, hy2]; push_cast; ring
    have hp2_w : p2 = 2 * w := by rw [hp2_nat, hw]; push_cast; ring
    have hp1_2p2 : p1 = 2 * p2 := by rw [hp1_w, hp2_w]; ring
    refine ⟨hy1_mod, ht4_y1_mod, deltaYP3_zero_on_mul3 0 p (k + 1) (by omega) _ ht4_y1_mod,
      hy2_y1, hy2_mod, hp1_w, hp2_w, hp1_2p2, ?_, ?_⟩
    · intro hu27
      have ha_mod : a % 3 = 1 := by omega
      have hp2_mod : p2.val % 3 = 2 := by
        rw [zmod_val_mod3_of_natCast (k + 1) (2 * (4 * a + 3)) (by omega) p2 hp2_nat]; omega
      change deltaYP3 0 p k p2 = (1 - p) * deltaYP3 0 p k p1
      rw [hp1_2p2]
      exact shift_passive_deltaYP3_doubling p hp0 hp1 k hk p2 hp2_mod
    · intro hu27
      have ha_mod : a % 3 = 0 := by omega
      have hp1_mod : p1.val % 3 = 0 := by
        rw [zmod_val_mod3_of_natCast (k + 1) (4 * (4 * a + 3)) (by omega) p1 hp1_nat]; omega
      have hp2_mod : p2.val % 3 = 0 := by
        rw [zmod_val_mod3_of_natCast (k + 1) (2 * (4 * a + 3)) (by omega) p2 hp2_nat]; omega
      exact ⟨deltaYP3_zero_on_mul3 0 p k hk p1 hp1_mod,
        deltaYP3_zero_on_mul3 0 p k hk p2 hp2_mod⟩
  · -- Part 2: TRUE (v_min = 1) on u ≡ 1 (mod 3) & dead-zone u ≡ 4 (mod 9)
    intro k hk p hp0 hp1 u hu3
    set b := u.val / 3
    have hu_eq : u.val = 3 * b + 1 := by dsimp only [b]; omega
    have hu_cast : u = ((3 * b + 1 : ℕ) : ZMod (3 ^ (k + 3))) := by
      rw [← hu_eq, ZMod.natCast_zmod_val]
    set y1 := preStep3 1 (k + 2) u
    set y2 := preStep3 1 (k + 2) (t4Map3 (k + 3) u)
    have hy1 : y1 = ((4 * b + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
      apply preStep3_of_nat 1 (k + 2) u (4 * b + 1) 2
      · have hnot : (2 ^ 1 * u.val) % 3 ≠ 1 := by omega
        simp only [hnot, ↓reduceIte]
      · rw [hu_cast]; push_cast; ring
    have ht4_u : t4Map3 (k + 3) u = ((12 * b + 5 : ℕ) : ZMod (3 ^ (k + 3))) := by
      unfold t4Map3; rw [hu_cast]; push_cast; ring
    have ht4_u_mod : (t4Map3 (k + 3) u).val % 3 = 2 := by
      rw [zmod_val_mod3_of_natCast (k + 3) (12 * b + 5) (by omega) _ ht4_u]; omega
    have hy2 : y2 = ((8 * b + 3 : ℕ) : ZMod (3 ^ (k + 2))) := by
      apply preStep3_of_nat 1 (k + 2) (t4Map3 (k + 3) u) (8 * b + 3) 1
      · have hact : (2 ^ 1 * (t4Map3 (k + 3) u).val) % 3 = 1 := by omega
        simp only [hact, ↓reduceIte]
      · rw [pow_one, ht4_u]; push_cast; ring
    have hy2_y1 : y2 = 2 * y1 + 1 := by rw [hy2, hy1]; push_cast; ring
    refine ⟨hy2_y1, ?_⟩
    intro hu9
    set a := u.val / 9
    have hb_eq : b = 3 * a + 1 := by dsimp only [a, b]; omega
    set w : ZMod (3 ^ (k + 1)) := (((t4Map3 (k + 2) y1).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
    set p1 := preStep3 1 (k + 1) (t4Iter3 (k + 2) 2 y1)
    set p2 := preStep3 1 (k + 1) y2
    have ht4_y1 : t4Map3 (k + 2) y1 = ((3 * (16 * a + 7) : ℕ) : ZMod (3 ^ (k + 2))) := by
      unfold t4Map3; rw [hy1, hb_eq]; push_cast; ring
    have ht4_y1_mod : (t4Map3 (k + 2) y1).val % 3 = 0 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (3 * (16 * a + 7)) (by omega) _ ht4_y1]; omega
    have hw : w = ((16 * a + 7 : ℕ) : ZMod (3 ^ (k + 1))) :=
      div3_cast_of_mul3 (k + 1) (16 * a + 7) (t4Map3 (k + 2) y1) ht4_y1
    have hy2_mod : y2.val % 3 = 2 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (8 * b + 3) (by omega) y2 hy2, hb_eq]; omega
    have ht42_y1 : t4Iter3 (k + 2) 2 y1 = ((192 * a + 85 : ℕ) : ZMod (3 ^ (k + 2))) := by
      change t4Map3 (k + 2) (t4Map3 (k + 2) y1) = _
      rw [ht4_y1]; unfold t4Map3; push_cast; ring
    have ht42_mod : (t4Iter3 (k + 2) 2 y1).val % 3 = 1 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (192 * a + 85) (by omega) _ ht42_y1]; omega
    have hp1_nat : p1 = ((256 * a + 113 : ℕ) : ZMod (3 ^ (k + 1))) := by
      apply preStep3_of_nat 1 (k + 1) (t4Iter3 (k + 2) 2 y1) (256 * a + 113) 2
      · have hnot : (2 ^ 1 * (t4Iter3 (k + 2) 2 y1).val) % 3 ≠ 1 := by omega
        simp only [hnot, ↓reduceIte]
      · rw [ht42_y1]; push_cast; ring
    have hp1_w : p1 = 16 * w + 1 := by rw [hp1_nat, hw]; push_cast; ring
    have hp2_nat : p2 = ((16 * a + 7 : ℕ) : ZMod (3 ^ (k + 1))) := by
      apply preStep3_of_nat 1 (k + 1) y2 (16 * a + 7) 1
      · have hact : (2 ^ 1 * y2.val) % 3 = 1 := by omega
        simp only [hact, ↓reduceIte]
      · rw [pow_one, hy2, hb_eq]; push_cast; ring
    have hp2_w : p2 = w := by rw [hp2_nat, hw]
    have hdiff : p1 - 16 * p2 = 1 := by rw [hp1_w, hp2_w]; ring
    have h1_ne0 : (1 : ZMod (3 ^ (k + 1))) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      have hgt : 1 < 3 ^ (k + 1) := by
        have h9 : 9 ≤ 3 ^ (k + 1) := by
          have : 3 ^ 2 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          linarith
        omega
      have h1c : (1 : ZMod (3 ^ (k + 1))) = ((1 : ℕ) : ZMod (3 ^ (k + 1))) := by norm_num
      rw [h1c, ZMod.val_natCast, Nat.mod_eq_of_lt hgt, ZMod.val_zero] at hv; omega
    exact ⟨ht4_y1_mod, deltaYP3_zero_on_mul3 1 p (k + 1) (by omega) _ ht4_y1_mod,
      hy2_mod, hp1_w, hp2_w, hdiff, by rw [hdiff]; exact h1_ne0⟩
  · -- Part 3: V ≥ 2 (v_min = 2) on u ≡ 1 (mod 3) & double dead-zone u ≡ 4 (mod 9)
    intro k hk p hp0 hp1 u hu3
    set b := u.val / 3
    have hu_eq : u.val = 3 * b + 1 := by dsimp only [b]; omega
    have hu_cast : u = ((3 * b + 1 : ℕ) : ZMod (3 ^ (k + 3))) := by
      rw [← hu_eq, ZMod.natCast_zmod_val]
    set y1 := preStep3 2 (k + 2) u
    set y2 := preStep3 2 (k + 2) (t4Map3 (k + 3) u)
    have hy1 : y1 = ((4 * b + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
      apply preStep3_of_nat 2 (k + 2) u (4 * b + 1) 2
      · have hact : (2 ^ 2 * u.val) % 3 = 1 := by omega
        simp only [hact, ↓reduceIte]
      · rw [hu_cast]; push_cast; ring
    have ht4_u : t4Map3 (k + 3) u = ((12 * b + 5 : ℕ) : ZMod (3 ^ (k + 3))) := by
      unfold t4Map3; rw [hu_cast]; push_cast; ring
    have ht4_u_mod : (t4Map3 (k + 3) u).val % 3 = 2 := by
      rw [zmod_val_mod3_of_natCast (k + 3) (12 * b + 5) (by omega) _ ht4_u]; omega
    have hy2 : y2 = ((32 * b + 13 : ℕ) : ZMod (3 ^ (k + 2))) := by
      apply preStep3_of_nat 2 (k + 2) (t4Map3 (k + 3) u) (32 * b + 13) 3
      · have hnot : (2 ^ 2 * (t4Map3 (k + 3) u).val) % 3 ≠ 1 := by omega
        simp only [hnot, ↓reduceIte]
      · rw [ht4_u]; push_cast; ring
    have hy2_y1 : y2 = 8 * y1 + 5 := by rw [hy2, hy1]; push_cast; ring
    refine ⟨hy2_y1, ?_⟩
    intro hu9
    set a := u.val / 9
    have hb_eq : b = 3 * a + 1 := by dsimp only [a, b]; omega
    set w : ZMod (3 ^ (k + 1)) := (((t4Map3 (k + 2) y1).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
    set p1 := preStep3 2 (k + 1) (t4Iter3 (k + 2) 2 y1)
    set p2 := preStep3 2 (k + 1) (t4Map3 (k + 2) y2)
    have ht4_y1 : t4Map3 (k + 2) y1 = ((3 * (16 * a + 7) : ℕ) : ZMod (3 ^ (k + 2))) := by
      unfold t4Map3; rw [hy1, hb_eq]; push_cast; ring
    have ht4_y1_mod : (t4Map3 (k + 2) y1).val % 3 = 0 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (3 * (16 * a + 7)) (by omega) _ ht4_y1]; omega
    have hw : w = ((16 * a + 7 : ℕ) : ZMod (3 ^ (k + 1))) :=
      div3_cast_of_mul3 (k + 1) (16 * a + 7) (t4Map3 (k + 2) y1) ht4_y1
    have hy2_mod : y2.val % 3 = 0 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (32 * b + 13) (by omega) y2 hy2, hb_eq]; omega
    have ht42_y1 : t4Iter3 (k + 2) 2 y1 = ((192 * a + 85 : ℕ) : ZMod (3 ^ (k + 2))) := by
      change t4Map3 (k + 2) (t4Map3 (k + 2) y1) = _
      rw [ht4_y1]; unfold t4Map3; push_cast; ring
    have ht42_mod : (t4Iter3 (k + 2) 2 y1).val % 3 = 1 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (192 * a + 85) (by omega) _ ht42_y1]; omega
    have hp1_nat : p1 = ((256 * a + 113 : ℕ) : ZMod (3 ^ (k + 1))) := by
      apply preStep3_of_nat 2 (k + 1) (t4Iter3 (k + 2) 2 y1) (256 * a + 113) 2
      · have hact : (2 ^ 2 * (t4Iter3 (k + 2) 2 y1).val) % 3 = 1 := by omega
        simp only [hact, ↓reduceIte]
      · rw [ht42_y1]; push_cast; ring
    have hp1_w : p1 = 16 * w + 1 := by rw [hp1_nat, hw]; push_cast; ring
    have ht4_y2 : t4Map3 (k + 2) y2 = ((384 * a + 181 : ℕ) : ZMod (3 ^ (k + 2))) := by
      unfold t4Map3; rw [hy2, hb_eq]; push_cast; ring
    have ht4_y2_mod : (t4Map3 (k + 2) y2).val % 3 = 1 := by
      rw [zmod_val_mod3_of_natCast (k + 2) (384 * a + 181) (by omega) _ ht4_y2]; omega
    have hp2_nat : p2 = ((512 * a + 241 : ℕ) : ZMod (3 ^ (k + 1))) := by
      apply preStep3_of_nat 2 (k + 1) (t4Map3 (k + 2) y2) (512 * a + 241) 2
      · have hact : (2 ^ 2 * (t4Map3 (k + 2) y2).val) % 3 = 1 := by omega
        simp only [hact, ↓reduceIte]
      · rw [ht4_y2]; push_cast; ring
    have hp2_w : p2 = 32 * w + 17 := by rw [hp2_nat, hw]; push_cast; ring
    have hdiff : p2 - 2 * p1 = 15 := by rw [hp1_w, hp2_w]; ring
    have h15_ne0 : (15 : ZMod (3 ^ (k + 1))) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      change ((15 : ℕ) : ZMod (3 ^ (k + 1))).val = (0 : ZMod (3 ^ (k + 1))).val at hv
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      have h9dvd : 9 ∣ 3 ^ (k + 1) := by
        change 3 ^ 2 ∣ 3 ^ (k + 1); exact Nat.pow_dvd_pow 3 (by omega)
      have h15dvd : 9 ∣ 15 := dvd_trans h9dvd (Nat.dvd_of_mod_eq_zero hv)
      omega
    exact ⟨ht4_y1_mod, deltaYP3_zero_on_mul3 2 p (k + 1) (by omega) _ ht4_y1_mod,
      hy2_mod, deltaYP3_zero_on_mul3 2 p (k + 1) (by omega) y2 hy2_mod,
      hp1_w, hp2_w, hdiff, by rw [hdiff]; exact h15_ne0⟩

/-!
## Section 5: Unified Milestone Wave 31 Master Capstone
-/

/-- **Theorem 5.1 (Phase 25 Pillar 1 Milestone Wave 31 Unified Master Capstone)**:
Packages all four pure-theory Wall-1 theorems into one single zero-table, zero-`ℂ`, zero-measure-theory,
zero-`Collatz/`-dependency capstone:
1. **`[MF1]` Exact All-`v_min`, All-`p` `L log L(ℤ_3)` Entropy Bridge, `fwdKL3` Telescoping,
   `L log L ≤ log(L^2) ≤ χ^2` Bloch-to-Entropy Knockout, & Exact All-`s ≥ 1` `L^s` Phase Transition**;
2. **`[ME1]` FORMAL BARRIER `#51`**: Exact All-`r` `L^2_0`-Invariance, Universal Sum-of-Two-Squares Upper
   Bound `Λ_1(p)`, Exact `3`-Jump Defect Sharp `k → ∞` `L^2_0` Limit `‖T_k|_{L^2_0}‖_2^2 → Λ_1(p) > 1`
   (`∀ p ∈ (0, 1)`), Explicit Finite `p = 1/2, k = 4` Witness (`5/4 < ratio ≤ 85/63`), & Exact All-`r`
   Full-Space Expansion;
3. **`[MG3]` FORMAL BARRIER `#52`**: Unified All-`L^s` (`s ∈ (1, ∞]`, Including `L^∞`!) Zero-Table
   Positivity Obstruction (`∀ k ≥ 2, ∀ p ∈ (0, 1)`);
4. **`[MG1]` + `[MH1]` Exact Bulk `u ≡ 7 (mod 9)` `(4w, 2w)` Doubling-Resonance & `mod 27` Refinement
   Theorem Separating `SHIFT (v_min = 0)` vs `TRUE (v_min = 1)` & `V ≥ 2 (v_min = 2)`**. -/
theorem wall_one_wave31_LlogL_bridge_barriers_51_52_and_shift_resonance_master :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (L : ℕ), 1 ≤ L →
      shannonHZ3 v_min p L = shannonHU3 v_min p L + Real.log (3 / 2) ∧
      shannonHU3 v_min p (L + 1) - shannonHU3 v_min p L = fwdKL3 v_min p L ∧
      0 ≤ fwdKL3 v_min p L ∧
      shannonHU3 v_min p L ≤ Real.log (unitL2P3 v_min p L)) ∧
    (∀ (v_min : ℕ), v_min ≤ 2 → ∀ (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ) (s : ℝ), 1 ≤ s →
      ((3 : ℝ) ^ (s - 1) * p ^ s) ^ N ≤
        ((3 ^ N : ℝ)⁻¹) * ∑ x : ZMod (3 ^ N), (hP3 v_min p N x) ^ s) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      1 < barrier51NormSq p ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
        barrier51NormSq p - ε <
          (((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
            (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2) ∧
        (((3 ^ (k + 2) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ (k + 2)), stepOp3 p (k + 1) (barrier51Witness k) y ^ 2) /
          (((3 ^ (k + 1) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ (k + 1)), barrier51Witness k x ^ 2) ≤
          barrier51NormSq p)) ∧
    (5 / 4 <
      (((3 ^ 6 : ℝ)⁻¹) * ∑ y : ZMod (3 ^ 6), stepOp3 (1 / 2) 5 (barrier51Witness 4) y ^ 2) /
        (((3 ^ 5 : ℝ)⁻¹) * ∑ x : ZMod (3 ^ 5), barrier51Witness 4 x ^ 2) ∧
      (((3 ^ 6 : ℝ)⁻¹) * ∑ y : ZMod (3 ^ 6), stepOp3 (1 / 2) 5 (barrier51Witness 4) y ^ 2) /
        (((3 ^ 5 : ℝ)⁻¹) * ∑ x : ZMod (3 ^ 5), barrier51Witness 4 x ^ 2) ≤ 85 / 63) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ (p s : ℝ), 0 < p → p < 1 → 1 < s →
      (∀ d : ℕ, ∀ u ∈ unitSet3 k, maxProfile k (d + 1) p u ≤ phiMax k p (maxProfile k d p) u) ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ (g : ZMod (3 ^ k) → ℝ) (lam : ℝ), (∀ u ∈ unitSet3 k, 0 < g u) →
          (∀ u ∈ unitSet3 k, phiLs k p s g u ≤ lam * g u) → 1 + ε ≤ lam ∧ 1 < lam) ∧
        (∀ (g : ZMod (3 ^ k) → ℝ) (lam : ℝ), (∀ u ∈ unitSet3 k, 0 < g u) →
          (∀ u ∈ unitSet3 k, phiMax k p g u ≤ lam * g u) → 1 + ε ≤ lam ∧ 1 < lam)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (p : ℝ), 0 < p → p < 1 → ∀ (u : ZMod (3 ^ (k + 3))),
      (u.val % 9 = 7 →
        let y1 := preStep3 0 (k + 2) u
        let y2 := preStep3 0 (k + 2) (t4Map3 (k + 3) u)
        let p1 := preStep3 0 (k + 1) (t4Iter3 (k + 2) 2 y1)
        let p2 := preStep3 0 (k + 1) y2
        p1 = 2 * p2 ∧ (u.val % 27 = 16 → deltaYP3 0 p k p2 = (1 - p) * deltaYP3 0 p k p1)) ∧
      (u.val % 9 = 4 →
        let y1T := preStep3 1 (k + 2) u
        let y2T := preStep3 1 (k + 2) (t4Map3 (k + 3) u)
        let p1T := preStep3 1 (k + 1) (t4Iter3 (k + 2) 2 y1T)
        let p2T := preStep3 1 (k + 1) y2T
        let y1V := preStep3 2 (k + 2) u
        let y2V := preStep3 2 (k + 2) (t4Map3 (k + 3) u)
        let p1V := preStep3 2 (k + 1) (t4Iter3 (k + 2) 2 y1V)
        let p2V := preStep3 2 (k + 1) (t4Map3 (k + 2) y2V)
        p1T - 16 * p2T = 1 ∧ p1T - 16 * p2T ≠ 0 ∧
        deltaYP3 2 p (k + 1) y2V = 0 ∧ p2V - 2 * p1V = 15 ∧ p2V - 2 * p1V ≠ 0)) := by
  have h1 := exact_all_vmin_all_p_LlogL_entropy_bridge_fwdKL_telescoping_and_Ls_phase_transition
  have h2 := formal_barrier_51_exact_three_jump_L2_zero_sharp_limit_and_all_r_expansion
  have h3 := formal_barrier_52_unified_all_Ls_and_Linf_positivity_obstruction
  have h4 := exact_shift_bulk_mod9_doubling_resonance_and_true_v2_nonhomogeneous_separation
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v_min p hp0 hp1 L hL
    exact ⟨(h1.1 v_min p hp0 hp1 L hL).1, (h1.2.2.1 v_min p hp0 hp1 L hL).2.1,
      (h1.2.2.1 v_min p hp0 hp1 L hL).2.2.1, (h1.2.2.2.1 v_min p hp0 hp1 L hL).2.1⟩
  · intro v_min hv p hp0 hp1 N s hs
    exact (h1.2.2.2.2.2 v_min hv p hp0 hp1 N).2.1 s hs
  · intro p hp0 hp1
    exact ⟨(h2.2.1 p hp0 hp1).2.1, (h2.2.2.2.1 p hp0 hp1).1⟩
  · exact ⟨h2.2.2.2.2.1.2.1, h2.2.2.2.2.1.2.2⟩
  · intro k hk p s hp0 hp1 hs
    rcases (h3 k hk p hp0 hp1).2.2 s hs with ⟨_, ε, hε, _, hcwL, hcwM, _, _⟩
    exact ⟨(h3 k hk p hp0 hp1).2.1, ε, hε, hcwL, hcwM⟩
  · intro k hk p hp0 hp1 u
    refine ⟨fun hu7 => ?_, fun hu4 => ?_⟩
    · have hs := h4.1 k hk p hp0 hp1 u hu7
      exact ⟨hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1⟩
    · have hu3 : u.val % 3 = 1 := by omega
      have ht := (h4.2.1 k hk p hp0 hp1 u hu3).2 hu4
      have hv := (h4.2.2 k hk p hp0 hp1 u hu3).2 hu4
      exact ⟨ht.2.2.2.2.2.1, ht.2.2.2.2.2.2, hv.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩

end WallOneLlogLEntropyBridgeBarriers51And52AndShiftBulkDoublingResonance

end
