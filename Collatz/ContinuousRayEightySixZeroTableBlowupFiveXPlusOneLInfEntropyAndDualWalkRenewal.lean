module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Collatz.GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
public import Collatz.ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
public import Collatz.UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
public import Collatz.WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich
public import Collatz.WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty
public import Collatz.UnconditionalPBStationaryPoissonOneHypothesisEntropyKnockoutBarrier52AndZeroTableIntervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

/-!
# Phase 25 Pillar 3 — Batch 34 (`100%` Pure Theory, ZERO Finite Tables!): Unconditional
# Continuous-Ray `3x + 1` Blowup Shattering Krasikov–Lagarias `0.84` to `∀ γ ≤ 43/50` (`0.86`),
# Continuous-Ray `5x + 1` Super-Eigenvalue (`∀ γ ≤ 8/17`), Exact `L^∞` Criticality, All-`L`
# `P_B` `mod 9` Jump-Rate Identity, Dual-Walk First-Split Renewal & `10/21` Benchmark (`[MJ3B]/[MK3B]`),
# and Formal Barriers `#55` & `#56` (`[MJ3A]/[MK3A]`)

This module (`100%` pure theory, ZERO finite tables, ZERO measure theory, ZERO calculus, ZERO `ℂ`)
establishes five Pillar 3 theorems:

1. **`§1` (Universal Active-Orbit Doubling-Distance Collapse & Unconditional Continuous-Ray `3x + 1`
   Exponential `L^q` Blowup Shattering KL `0.84` ALL THE WAY TO `∀ γ ≤ 43/50 = 0.86`)**:
   - Proves the universal `∀ L ≥ 3` Active-Orbit Doubling-Distance Collapse Theorem: all three odd
     lifts `oddLift3 L u r` (`r = 0, 1, 2`) of every `u ∈ Act_3(L)` share the exact same doubling
     distance `liftDist3 L u ∈ {0, 1, 2, 3}` to `Act_3(L)` and land on a permutation of the exact
     `3^(L-1)`-fiber `{w, w + 3^(L-1), w + 2 * 3^(L-1)}` (`w = targetFiber3 L u`);
   - Introduces the `3`-line universal `K`-step truncated telescoping potential `vTrunc3 L a β K`
     and exact doubling-orbit extension `zExt3 L a v`, eliminating ALL inactive states with literal
     equality and ALL active-state recurrence checks by a `3`-line induction on `K`;
   - Applies `K = 4` with uniform `λ = 1001/1000` at `L = 3` (`∀ γ ≤ 41/50`) and `L = 4`
     (`∀ γ ∈ [41/50, 17/20]` and `∀ γ ∈ [17/20, 43/50]`) to prove unconditional exponential `L^q`
     blowup `kappaQ k q p ≥ C^{-(q-1)} (r^{q-1})^{k-L}` across the ENTIRE unbounded continuous ray
     **`∀ γ ≤ 43/50` (`0.86`, `+0.02` ABOVE Krasikov–Lagarias 2003 `0.84`!)** with ZERO tables,
     ZERO `π_B`, ZERO `φ`, and ZERO calculus!

2. **`§2` (First Unconditional Continuous-Ray `5x + 1` Super-Eigenvalue `∀ γ ≤ 8/17`, Universal Odd-`q`
   `L^∞` Criticality & `u = 3^L - 1` Blowup, and Universal All-`L` `P_B` `mod 9` Jump-Rate Identity)**:
   - Proves the first unconditional zero-table continuous-ray `5x + 1` geometric-mean Bellman
     super-eigenvalue `∀ γ ≤ 8/17` (hence `∀ γ ≤ 47/100`, strictly above Stage 618's `9/20` point
     witness vs `3/5` impossibility) with a `1`-variable zero-parameter closed form and `λ = 1001/1000`,
     paired with exact `5x + 1` `L^2` criticality `gammaCritQ 5 = 1 - log 2 / log 5` (`rho2Q 5 (17/20) > 7/5`,
     `rho2Q 5 1 = 5/3`);
   - Proves the universal odd-`q` `L^∞` criticality law `q * pWeightQ q γ > 1 ↔ γ > 1 - log(q - 1) / log q`
     (`1 - log_3 2` for `3x + 1`, `1 - log_5 4` for `5x + 1`) and unconditional exponential `L^∞` blowup
     at the `-1` fixed point `perronZ γ L (3^L - 1) ≥ (2 / (2 - p)) * (3 p)^(L - 1)` for all `L ≥ 1`,
     plus strict monotone growth for all `γ ≥ 1 - log_3 2` and unboundedness `∀ γ > 1 - log_3 2`;
   - Proves the exact all-`L` (`∀ L ≥ 2, ∀ γ`) `P_B` `mod 9` stationary jump-rate identity
     `2 * ∑_{u % 3 = 1} πB u + ∑_{u % 9 = 8} πB u * pActB γ L u = 1`, forcing
     `∑_{u % 3 = 1} πB u < 1/2 < ∑_{u % 3 = 2} πB u` strictly everywhere!

3. **`§3` (`[MJ3B]` + `[MK3B]` Exact `3`-Line Dual-Walk First-Split Renewal Identity & Exact `10/21`
   Uncorrelated `h_1`-Benchmark)**:
   - Proves for ALL `v_min, p ∈ (0, 1), L : ℕ` and arbitrary `f : ZMod (3^L) → ℝ`:
     `E_{L+1}[(L_p f)^2] = α(p) E_L[f^2] + 2 α(p) E_L[f (F - f)]` (`α(p) = 3p / (2 - p)`) and
     the exact infinite `T_4`-gap renewal series `E_L[f (F - f)] = ∑' d, q^{2(d+1)} E_L[f · (f ∘ T_4^{d+1})]`;
   - Specializes to `f = h_L`, reconciles directly with `shellL2P3 v_min (1/2) L = 2 E_L[h_L (F_L - h_L)]`
     at `γ = 1` (`α = 1`) and Pillar 3's `l2NormSqZ γ (L + 1) = rho2Q 3 γ * l2NormSqZ γ L + (4/3) rho2Q 3 γ E_L[h_L (F_L - h_L)]`;
   - Evaluates the exact `[MK3B]` `10/21` uncorrelated `h_1`-benchmark:
     `E_1[h_1 · (h_1 ∘ T_4^d)] = if 3 ∣ d then 5/3 else 2/3`,
     `2 ∑' d, (1/4)^(d+1) E_1[h_1 · (h_1 ∘ T_4^{d+1})] = 10/21`, `E_1[h_1^2] = 5/3`, `E_2[h_2^2] = 15/7`,
     and `shellL2P3 1 (1/2) 1 = 10/21`!

4. **`§4` (`[MK3A]` FORMAL BARRIER `#56` & `[MJ3A]` FORMAL BARRIER `#55`)**:
   - **FORMAL BARRIER `#56` (`[MK3A]`)**: Proves strict positivity `0 < shellL2P3 v_min p k` for ALL
     `v_min, p ∈ (0, 1), k : ℕ`, forcing the `mod 3^k` renewal Cauchy–Schwarz Rayleigh quotient
     `renewalQuad3 p k (hP3 v_min p k) / E_k[h_k^2] = 1 + shellL2P3 v_min p k / E_k[h_k^2] > 1`
     STRICTLY for ALL `v_min, k ≥ 1, p ∈ (0, 1)` (even at `γ = 0`, `p = 1/4`, and with `h_k` supported
     entirely on `r_3 ≠ 0`), plus the exact `k = 1` closed form `3(1 - q + q^2)/(1 + q + q^2) = 1 + 2 p^2/(1 + q + q^2)`!
   - **FORMAL BARRIER `#55` (`[MJ3A]`)**: Proves the exact `2`-doubling resolvent identity & `L^2(U_3(N))`
     contraction of the `v_min`-blind orbit-averaging operator `orbitAvgOp3 p N`, exact identical
     contraction `(p / (2 - p))^m` on `h_1 - 3/2` across ALL `v_min` (`TRUE = 1`, `V ≥ 2 = 2`, `SHIFT = 0`),
     AND the exact `L = 1, 2` joint `(U_L, S_L)` conditional-variance double falsification at `p = 1/2`:
     `condVarS3 1 (1/2) 1 = 16/9 = condVarS3 0 (1/2) 1` and
     `condVarS3 1 (1/2) 2 = 13820/4851 < 1432/441 = condVarS3 0 (1/2) 2 = condVarS3 2 (1/2) 2`!

5. **`§5`**: Grand Capstone Master Theorem unifying `§§1–4`.
-/

namespace ContinuousRayEightySixZeroTableBlowupFiveXPlusOneLInfEntropyAndDualWalkRenewal

open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
open GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
open ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
open UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
open WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich
open UnconditionalPBStationaryPoissonOneHypothesisEntropyKnockoutBarrier52AndZeroTableIntervals

/-! ============================================================================================
    §0. Public Definitions
    ============================================================================================ -/

/-- Universal `mod 9` doubling distance `d(u) ∈ {0, 1, 2, 3}` from `u ∈ U_3(L)` to `Act_3(L)` (`∀ L ≥ 2`). -/
def dblDist3 (u : ℕ) : ℕ :=
  match u % 9 with
  | 2 => 0
  | 8 => 0
  | 1 => 1
  | 4 => 1
  | 5 => 2
  | 7 => 3
  | _ => 0

/-- Universal `mod 9` active-to-active doubling gap (`2` if `u ≡ 2 mod 9`, `4` if `u ≡ 8 mod 9`, `∀ L ≥ 2`). -/
def actGap3 (u : ℕ) : ℕ :=
  if u % 9 = 2 then 2 else 4

/-- Universal next active state along the `2`-doubling cycle on `U_3(L)`. -/
def nextAct3 (L u : ℕ) : ℕ :=
  (dbl3 L)^[actGap3 u] u

/-- Universal common doubling distance `liftDist3 L u = dblDist3 (oddLift3 L u 0)` of all `3` odd lifts (`∀ L ≥ 3`). -/
def liftDist3 (L u : ℕ) : ℕ :=
  dblDist3 (oddLift3 L u 0)

/-- Universal active-orbit hit `(dbl3 L)^[liftDist3 L u] (oddLift3 L u r)` of the `r`-th odd lift (`∀ L ≥ 3`). -/
def hitLift3 (L u r : ℕ) : ℕ :=
  (dbl3 L)^[liftDist3 L u] (oddLift3 L u r)

/-- Universal `3^(L - 1)`-fiber representative `hitLift3 L u 0 % 3^(L - 1)` targeted by `oddLift3 L u ·` (`∀ L ≥ 3`). -/
def targetFiber3 (L u : ℕ) : ℕ :=
  hitLift3 L u 0 % 3 ^ (L - 1)

/-- Universal `K`-step truncated telescoping potential `v_K(a, β, u)` on `Act_3(L)` (ZERO tables!). -/
noncomputable def vTrunc3 (L : ℕ) (a : ℝ) (β : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | K + 1, u =>
      a ^ liftDist3 L u * β (targetFiber3 L u) +
        a ^ actGap3 u * vTrunc3 L a β K (nextAct3 L u)

/-- Exact doubling-orbit extension `z_ext(u) = a^{d(u)} v((dbl3 L)^{[d(u)]} u)` from `Act_3(L)` to `U_3(L)`. -/
noncomputable def zExt3 (L : ℕ) (a : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  a ^ dblDist3 u * v ((dbl3 L)^[dblDist3 u] u)

/-- Fuel-bounded doubling distance to active states `{3, 8, 18, 23}` on `U_5(2)` (ZERO lookup tables!). -/
def findAct5_2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
      if u % 5 = 3 ∧ u % 25 ≠ 13 then 0 else 1 + findAct5_2 fuel (dbl5 2 u)

/-- Exact doubling distance from `u ∈ U_5(2)` to the `4` active states `{3, 8, 18, 23}`. -/
def dblDist5_2 (u : ℕ) : ℕ :=
  findAct5_2 8 u

/-- Universal odd-`q` `L^∞` fixed-point criticality threshold `γ_{L^∞}(q) = 1 - log(q - 1) / log q`. -/
noncomputable def gammaLInfQ (q : ℕ) : ℝ :=
  1 - Real.log ((q : ℝ) - 1) / Real.log (q : ℝ)

/-- Exact `[MK3A]` `mod 3^k` Renewal Cauchy–Schwarz quadratic form `α(p) E_k[f · (2 F - f)]`. -/
noncomputable def renewalQuad3 (p : ℝ) (k : ℕ) (f : ZMod (3 ^ k) → ℝ) : ℝ :=
  (3 * p / (2 - p)) *
    ((3 ^ k : ℝ)⁻¹ * ∑ x : ZMod (3 ^ k), (2 * resolventP3 (1 - p) k f x - f x) * f x)

/-- Exact `[MJ3A]` `1`-step geometric `2`-doubling orbit-averaging operator `G_p` on `ZMod (3 ^ N)` (`N ≥ 1`). -/
noncomputable def orbitAvgOp3 (p : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (u : ZMod (3 ^ N)) : ℝ :=
  let P := 2 * 3 ^ (N - 1)
  (1 - (1 - p) ^ P)⁻¹ *
    ∑ r ∈ Finset.range P, p * (1 - p) ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)

/-- Exact `[MJ3A]` joint `(U_L, S_L)` moment recurrence `(h_0, h_1, h_2)` on `ZMod (3 ^ L)`. -/
noncomputable def jointMoments3 (v_min : ℕ) (p : ℝ) :
    (L : ℕ) → (ZMod (3 ^ L) → ℝ) × (ZMod (3 ^ L) → ℝ) × (ZMod (3 ^ L) → ℝ)
  | 0 => (fun _ => 1, fun _ => 0, fun _ => 0)
  | L + 1 =>
      let prev := jointMoments3 v_min p L
      let h0 := prev.1
      let h1 := prev.2.1
      let h2 := prev.2.2
      let q := 1 - p
      let q2 := q ^ 2
      let G0 := resolventP3 q L h0
      let G1 := resolventP3 q L (fun x => h1 x + 2 * q2 * G0 (t4Map3 L x))
      let G2 := resolventP3 q L (fun x =>
        h2 x + 4 * q2 * G1 (t4Map3 L x) + 4 * q2 * G0 (t4Map3 L x))
      let va : ℝ := (v_min : ℝ)
      let vb : ℝ := ((v_min + 1 : ℕ) : ℝ)
      let n0 : ZMod (3 ^ (L + 1)) → ℝ := liftEP3 v_min p L G0
      let n1 : ZMod (3 ^ (L + 1)) → ℝ := fun y =>
        if y.val % 3 = 0 then 0
        else if (2 ^ v_min * y.val) % 3 = 1 then
          let x : ZMod (3 ^ L) := ((((2 : ZMod (3 ^ (L + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ L))
          (3 * p) * (G1 x + va * G0 x)
        else
          let x : ZMod (3 ^ L) := ((((2 : ZMod (3 ^ (L + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ L))
          (3 * p * q) * (G1 x + vb * G0 x)
      let n2 : ZMod (3 ^ (L + 1)) → ℝ := fun y =>
        if y.val % 3 = 0 then 0
        else if (2 ^ v_min * y.val) % 3 = 1 then
          let x : ZMod (3 ^ L) := ((((2 : ZMod (3 ^ (L + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ L))
          (3 * p) * (G2 x + 2 * va * G1 x + va ^ 2 * G0 x)
        else
          let x : ZMod (3 ^ L) := ((((2 : ZMod (3 ^ (L + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ L))
          (3 * p * q) * (G2 x + 2 * vb * G1 x + vb ^ 2 * G0 x)
      (n0, n1, n2)

/-- Exact `[MJ3A]` expected conditional variance `E[Var(S_L | U_L)]` from `(h_0, h_1, h_2)` on `ZMod (3 ^ L)`. -/
noncomputable def condVarS3 (v_min : ℕ) (p : ℝ) (L : ℕ) : ℝ :=
  let m := jointMoments3 v_min p L
  (3 ^ L : ℝ)⁻¹ * ∑ u : ZMod (3 ^ L),
    (m.2.2 u - (if m.1 u = 0 then 0 else (m.2.1 u) ^ 2 / m.1 u))

/-! ============================================================================================
    §1. Universal Active-Orbit Doubling-Distance Collapse (`∀ L ≥ 3`), Truncated Telescoping
    Engine, & Unconditional Zero-Table Continuous-Ray `3x + 1` Blowup (`∀ γ ≤ 43/50`)
    ============================================================================================ -/

private lemma nine_dvd_three_pow_b34 {n : ℕ} (hn : 2 ≤ n) : 9 ∣ 3 ^ n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [pow_add]; exact ⟨3 ^ m, by ring⟩

private lemma three_dvd_three_pow_b34 {n : ℕ} (hn : 1 ≤ n) : 3 ∣ 3 ^ n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [pow_add]; exact ⟨3 ^ m, by ring⟩

private lemma mem_U3_iff_b34 {L u : ℕ} : u ∈ U3 L ↔ u < 3 ^ L ∧ u % 3 ≠ 0 := by
  unfold U3 Um
  simp [Finset.mem_filter, Finset.mem_range]

private lemma mem_Act3_iff_b34 {L u : ℕ} :
    u ∈ Act3 L ↔ u < 3 ^ L ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  unfold Act3
  rw [Finset.mem_filter, mem_U3_iff_b34]
  constructor
  · rintro ⟨⟨hlt, _⟩, hact⟩; exact ⟨hlt, hact⟩
  · rintro ⟨hlt, hact⟩; exact ⟨⟨hlt, by omega⟩, hact⟩

private lemma dbl3_lt_b34 (L u : ℕ) : dbl3 L u < 3 ^ L :=
  Nat.mod_lt _ (pow_pos (by decide) L)

private lemma dbl3_iter_eq_of_lt_b34 {L u : ℕ} (hu : u < 3 ^ L) (t : ℕ) :
    (dbl3 L)^[t] u = (2 ^ t * u) % 3 ^ L := by
  induction t generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact (Nat.mod_eq_of_lt hu).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (dbl3_lt_b34 L u)]
    unfold dbl3
    rw [Nat.mul_mod_mod, pow_succ, mul_assoc]

private lemma dbl3_mem_U3_b34 {L u : ℕ} (hL : 1 ≤ L) (hu : u ∈ U3 L) : dbl3 L u ∈ U3 L := by
  rw [mem_U3_iff_b34] at hu ⊢
  refine ⟨dbl3_lt_b34 L u, ?_⟩
  unfold dbl3
  rw [Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 hL)]
  omega

private lemma dbl3_iter_mem_U3_b34 {L u : ℕ} (hL : 1 ≤ L) (hu : u ∈ U3 L) (t : ℕ) :
    (dbl3 L)^[t] u ∈ U3 L := by
  induction t with
  | zero => simpa using hu
  | succ t ih => rw [Function.iterate_succ_apply']; exact dbl3_mem_U3_b34 hL ih

private lemma dbl3_mod9_b34 {L u : ℕ} (hL : 2 ≤ L) : (dbl3 L u) % 9 = (2 * u) % 9 := by
  unfold dbl3
  exact Nat.mod_mod_of_dvd _ (nine_dvd_three_pow_b34 hL)

private lemma dbl3_iter_mod9_b34 {L u : ℕ} (hL : 2 ≤ L) (hu : u < 3 ^ L) (t : ℕ) :
    ((dbl3 L)^[t] u) % 9 = (2 ^ t * u) % 9 := by
  rw [dbl3_iter_eq_of_lt_b34 hu t]
  exact Nat.mod_mod_of_dvd _ (nine_dvd_three_pow_b34 hL)

private lemma dblDist3_of_act_b34 {u : ℕ} (hact : u % 9 = 2 ∨ u % 9 = 8) : dblDist3 u = 0 := by
  unfold dblDist3
  rcases hact with h2 | h8
  · simp [h2]
  · simp [h8]

private lemma dblDist3_step_b34 {L u : ℕ} (hL : 2 ≤ L) (hu : u ∈ U3 L)
    (hinact : ¬ (u % 9 = 2 ∨ u % 9 = 8)) :
    dblDist3 u = dblDist3 (dbl3 L u) + 1 := by
  rw [mem_U3_iff_b34] at hu
  have hm := dbl3_mod9_b34 hL (u := u)
  have hcases : u % 9 = 1 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 := by omega
  rcases hcases with h1 | h4 | h5 | h7
  · have h2 : (dbl3 L u) % 9 = 2 := by omega
    simp [dblDist3, h1, h2]
  · have h8 : (dbl3 L u) % 9 = 8 := by omega
    simp [dblDist3, h4, h8]
  · have h1 : (dbl3 L u) % 9 = 1 := by omega
    simp [dblDist3, h5, h1]
  · have h5 : (dbl3 L u) % 9 = 5 := by omega
    simp [dblDist3, h7, h5]

private lemma dblDist3_hit_mem_Act3_b34 {L u : ℕ} (hL : 2 ≤ L) (hu : u ∈ U3 L) :
    (dbl3 L)^[dblDist3 u] u ∈ Act3 L := by
  have huU := hu
  rw [mem_U3_iff_b34] at hu
  rw [mem_Act3_iff_b34]
  refine ⟨(mem_U3_iff_b34.mp (dbl3_iter_mem_U3_b34 (by omega) huU (dblDist3 u))).1, ?_⟩
  rw [dbl3_iter_mod9_b34 hL hu.1]
  have hcases : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
  rcases hcases with h1 | h2 | h4 | h5 | h7 | h8
  · left; simp only [dblDist3, h1]; omega
  · left; simp only [dblDist3, h2]; omega
  · right; simp only [dblDist3, h4]; omega
  · left; simp only [dblDist3, h5]; omega
  · left; simp only [dblDist3, h7]; omega
  · right; simp only [dblDist3, h8]; omega

private lemma actGap3_eq_succ_dblDist3_b34 {L u : ℕ} (hL : 2 ≤ L) (hu : u ∈ Act3 L) :
    actGap3 u = dblDist3 (dbl3 L u) + 1 := by
  rw [mem_Act3_iff_b34] at hu
  have hm := dbl3_mod9_b34 hL (u := u)
  rcases hu.2 with h2 | h8
  · have h4 : (dbl3 L u) % 9 = 4 := by omega
    simp [actGap3, dblDist3, h2, h4]
  · have h7 : (dbl3 L u) % 9 = 7 := by omega
    simp [actGap3, dblDist3, h8, h7]

private lemma nextAct3_mem_Act3_b34 {L u : ℕ} (hL : 2 ≤ L) (hu : u ∈ Act3 L) :
    nextAct3 L u ∈ Act3 L := by
  unfold nextAct3
  rw [actGap3_eq_succ_dblDist3_b34 hL hu, Function.iterate_succ_apply]
  exact dblDist3_hit_mem_Act3_b34 hL (dbl3_mem_U3_b34 (by omega) (Finset.mem_of_mem_filter _ hu))

private lemma oddLift3_lt_b34 {L u r : ℕ} (hL : 1 ≤ L) (hr : r < 3) :
    oddLift3 L u r < 3 ^ L := by
  unfold oddLift3 oddBase3
  have hM : 0 < 3 ^ (L - 1) := pow_pos (by decide) _
  have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ']
  have hmod : ((2 * u - 1) / 3) % 3 ^ (L - 1) < 3 ^ (L - 1) := Nat.mod_lt _ hM
  rw [hpow]
  have hr2 : r ≤ 2 := by omega
  nlinarith

private lemma oddLift3_mod3_b34 {L u r : ℕ} (hL : 2 ≤ L) (hu : u ∈ Act3 L) :
    (oddLift3 L u r) % 3 = if u % 9 = 2 then 1 else 2 := by
  rw [mem_Act3_iff_b34] at hu
  unfold oddLift3 oddBase3
  have hdvd : 3 ∣ 3 ^ (L - 1) := three_dvd_three_pow_b34 (by omega)
  have h1 : (((2 * u - 1) / 3) % 3 ^ (L - 1) + r * 3 ^ (L - 1)) % 3 =
      ((2 * u - 1) / 3) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, mul_zero, Nat.zero_mod, add_zero,
      Nat.mod_mod, Nat.mod_mod_of_dvd _ hdvd]
  rw [h1]
  rcases hu.2 with h2 | h8
  · simp [h2]; omega
  · simp [h8]; omega

private lemma oddLift3_mem_U3_b34 {L u r : ℕ} (hL : 2 ≤ L) (hu : u ∈ Act3 L) (hr : r < 3) :
    oddLift3 L u r ∈ U3 L := by
  rw [mem_U3_iff_b34]
  refine ⟨oddLift3_lt_b34 (by omega) hr, ?_⟩
  rw [oddLift3_mod3_b34 hL hu]
  split_ifs <;> omega

private lemma oddLift3_mod9_eq_zero_b34 {L u r : ℕ} (hL : 3 ≤ L) :
    (oddLift3 L u r) % 9 = (oddLift3 L u 0) % 9 := by
  unfold oddLift3
  have hdvd : 9 ∣ 3 ^ (L - 1) := nine_dvd_three_pow_b34 (by omega)
  rw [zero_mul, add_zero, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, mul_zero,
    Nat.zero_mod, add_zero, Nat.mod_mod]

private lemma universal_active_orbit_collapse_b34 {L u : ℕ} (hL : 3 ≤ L) (hu : u ∈ Act3 L) :
    (∀ r < 3, dblDist3 (oddLift3 L u r) = liftDist3 L u) ∧
    (∀ r < 3, hitLift3 L u r ∈ Act3 L) ∧
    (targetFiber3 L u < 3 ^ (L - 1) ∧ (targetFiber3 L u % 9 = 2 ∨ targetFiber3 L u % 9 = 8)) ∧
    (∀ f : ℕ → ℝ,
      f (hitLift3 L u 0) * f (hitLift3 L u 1) * f (hitLift3 L u 2) =
        f (targetFiber3 L u) * f (targetFiber3 L u + 3 ^ (L - 1)) *
          f (targetFiber3 L u + 2 * 3 ^ (L - 1))) := by
  have hdist : ∀ r < 3, dblDist3 (oddLift3 L u r) = liftDist3 L u := by
    intro r _
    unfold liftDist3 dblDist3
    rw [oddLift3_mod9_eq_zero_b34 hL]
  have hhit : ∀ r < 3, hitLift3 L u r ∈ Act3 L := by
    intro r hr
    unfold hitLift3
    rw [← hdist r hr]
    exact dblDist3_hit_mem_Act3_b34 (by omega) (oddLift3_mem_U3_b34 (by omega) hu hr)
  have hMpos : 0 < 3 ^ (L - 1) := pow_pos (by decide) _
  have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
  have htf : targetFiber3 L u < 3 ^ (L - 1) ∧
      (targetFiber3 L u % 9 = 2 ∨ targetFiber3 L u % 9 = 8) := by
    refine ⟨Nat.mod_lt _ hMpos, ?_⟩
    unfold targetFiber3
    rw [Nat.mod_mod_of_dvd _ (nine_dvd_three_pow_b34 (by omega))]
    exact (mem_Act3_iff_b34.mp (hhit 0 (by decide))).2
  refine ⟨hdist, hhit, htf, ?_⟩
  intro f
  set M' := 3 ^ (L - 1)
  set d := liftDist3 L u
  set b0 := oddBase3 L u
  set w := targetFiber3 L u
  set h0 := hitLift3 L u 0
  have hh0_lt : h0 < 3 * M' := by
    rw [← hpow]; exact (mem_Act3_iff_b34.mp (hhit 0 (by decide))).1
  have hhit_eq : ∀ r < 3, hitLift3 L u r = (h0 + ((2 ^ d % 3) * r % 3) * M') % (3 * M') := by
    intro r hr
    have hrlt : oddLift3 L u r < 3 ^ L := oddLift3_lt_b34 (by omega) hr
    have h0lt : oddLift3 L u 0 < 3 ^ L := oddLift3_lt_b34 (by omega) (by decide)
    have hr_val : hitLift3 L u r = (2 ^ d * (b0 + r * M')) % (3 * M') := by
      unfold hitLift3
      rw [dbl3_iter_eq_of_lt_b34 hrlt d, hpow]
      rfl
    have h0_val : h0 = (2 ^ d * b0) % (3 * M') := by
      unfold h0 hitLift3
      rw [dbl3_iter_eq_of_lt_b34 h0lt d, hpow, oddLift3]
      simp [b0]
    rw [hr_val, h0_val, Nat.mod_add_mod, mul_add]
    have hmul_mod : (2 ^ d * (r * M')) % (3 * M') = (((2 ^ d % 3) * r % 3) * M') % (3 * M') := by
      rw [← mul_assoc, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
      congr 1
      rw [Nat.mod_mod, Nat.mul_mod (2 ^ d) r, Nat.mul_mod (2 ^ d % 3) r, Nat.mod_mod]
    rw [Nat.add_mod, hmul_mod, ← Nat.add_mod]
  set q0 := h0 / M'
  have hq0_lt : q0 < 3 := by
    have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hh0_lt)
    exact this
  have hh0_decomp : h0 = w + q0 * M' := by
    have hdm := Nat.div_add_mod h0 M'
    change M' * q0 + w = h0 at hdm
    linarith only [hdm, mul_comm M' q0]
  have h2d_mod3 : 2 ^ d % 3 = 1 ∨ 2 ^ d % 3 = 2 := by
    have hd3 : d ≤ 3 := by
      unfold d liftDist3 dblDist3
      have : oddLift3 L u 0 % 9 < 9 := Nat.mod_lt _ (by decide)
      interval_cases (oddLift3 L u 0 % 9) <;> decide
    interval_cases d <;> decide
  have hw_lt : w < M' := htf.1
  have hform : ∀ r < 3, hitLift3 L u r = w + ((q0 + (2 ^ d % 3) * r) % 3) * M' := by
    intro r hr
    rw [hhit_eq r hr, hh0_decomp]
    set k := (2 ^ d % 3) * r % 3
    have h1 : (w + q0 * M' + k * M') % (3 * M') = (w + (q0 + k) * M') % (3 * M') := by
      congr 1; ring
    rw [h1]
    have hdiv : (w + (q0 + k) * M') % (3 * M') = w + ((q0 + k) % 3) * M' := by
      have hq : q0 + k = 3 * ((q0 + k) / 3) + (q0 + k) % 3 := (Nat.div_add_mod (q0 + k) 3).symm
      have hre : w + (q0 + k) * M' = w + ((q0 + k) % 3) * M' + (3 * M') * ((q0 + k) / 3) := by
        calc w + (q0 + k) * M' = w + (3 * ((q0 + k) / 3) + (q0 + k) % 3) * M' := by rw [← hq]
          _ = w + ((q0 + k) % 3) * M' + (3 * M') * ((q0 + k) / 3) := by ring
      rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have hrem : (q0 + k) % 3 ≤ 2 := by omega
      nlinarith
    rw [hdiv]
    congr 2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have he0 := hform 0 (by decide)
  have he1 := hform 1 (by decide)
  have he2 := hform 2 (by decide)
  change f (hitLift3 L u 0) * f (hitLift3 L u 1) * f (hitLift3 L u 2) = f w * f (w + M') * f (w + 2 * M')
  rcases h2d_mod3 with hc1 | hc2 <;> interval_cases q0
  · simp [hc1] at he0 he1 he2; rw [he0, he1, he2]
  · simp [hc1] at he0 he1 he2; rw [he0, he1, he2]; ring
  · simp [hc1] at he0 he1 he2; rw [he0, he1, he2]; ring
  · simp [hc2] at he0 he1 he2; rw [he0, he1, he2]; ring
  · simp [hc2] at he0 he1 he2; rw [he0, he1, he2]; ring
  · simp [hc2] at he0 he1 he2; rw [he0, he1, he2]; ring

private lemma vTrunc3_nonneg_b34 {L : ℕ} {a : ℝ} {β : ℕ → ℝ} (ha : 0 ≤ a)
    (hβ : ∀ w, 0 ≤ β w) (K u : ℕ) : 0 ≤ vTrunc3 L a β K u := by
  induction K generalizing u with
  | zero => simp [vTrunc3]
  | succ K ih =>
    unfold vTrunc3
    exact add_nonneg (mul_nonneg (pow_nonneg ha _) (hβ _)) (mul_nonneg (pow_nonneg ha _) (ih _))

private lemma vTrunc3_pos_b34 {L : ℕ} {a : ℝ} {β : ℕ → ℝ} (hL : 3 ≤ L) (ha : 0 < a)
    (hβ_nn : ∀ w, 0 ≤ β w)
    (hβ_pos : ∀ w, w < 3 ^ (L - 1) → (w % 9 = 2 ∨ w % 9 = 8) → 0 < β w)
    {K : ℕ} (hK : 1 ≤ K) {u : ℕ} (hu : u ∈ Act3 L) : 0 < vTrunc3 L a β K u := by
  rcases Nat.exists_eq_add_of_le' hK with ⟨K', rfl⟩
  unfold vTrunc3
  have htf := (universal_active_orbit_collapse_b34 hL hu).2.2.1
  have h1 : 0 < a ^ liftDist3 L u * β (targetFiber3 L u) :=
    mul_pos (pow_pos ha _) (hβ_pos _ htf.1 htf.2)
  have h2 : 0 ≤ a ^ actGap3 u * vTrunc3 L a β K' (nextAct3 L u) :=
    mul_nonneg (pow_nonneg (le_of_lt ha) _) (vTrunc3_nonneg_b34 (le_of_lt ha) hβ_nn K' _)
  linarith only [h1, h2]

private lemma vTrunc3_le_succ_b34 {L : ℕ} {a : ℝ} {β : ℕ → ℝ} (ha : 0 ≤ a)
    (hβ : ∀ w, 0 ≤ β w) (K u : ℕ) : vTrunc3 L a β K u ≤ vTrunc3 L a β (K + 1) u := by
  induction K generalizing u with
  | zero =>
    unfold vTrunc3
    exact add_nonneg (mul_nonneg (pow_nonneg ha _) (hβ _)) (by simp [vTrunc3])
  | succ K ih =>
    change a ^ liftDist3 L u * β (targetFiber3 L u) +
        a ^ actGap3 u * vTrunc3 L a β K (nextAct3 L u) ≤
      a ^ liftDist3 L u * β (targetFiber3 L u) +
        a ^ actGap3 u * vTrunc3 L a β (K + 1) (nextAct3 L u)
    have hmul : a ^ actGap3 u * vTrunc3 L a β K (nextAct3 L u) ≤
        a ^ actGap3 u * vTrunc3 L a β (K + 1) (nextAct3 L u) :=
      mul_le_mul_of_nonneg_left (ih (nextAct3 L u)) (pow_nonneg ha _)
    linarith only [hmul]

private lemma vTrunc3_mono_a_b34 {L : ℕ} {a1 a2 : ℝ} {β : ℕ → ℝ}
    (ha1 : 0 ≤ a1) (ha12 : a1 ≤ a2) (hβ : ∀ w, 0 ≤ β w) (K u : ℕ) :
    vTrunc3 L a1 β K u ≤ vTrunc3 L a2 β K u := by
  induction K generalizing u with
  | zero => simp [vTrunc3]
  | succ K ih =>
    unfold vTrunc3
    have h1 : a1 ^ liftDist3 L u * β (targetFiber3 L u) ≤
        a2 ^ liftDist3 L u * β (targetFiber3 L u) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha1 ha12 _) (hβ _)
    have h2 : a1 ^ actGap3 u * vTrunc3 L a1 β K (nextAct3 L u) ≤
        a2 ^ actGap3 u * vTrunc3 L a2 β K (nextAct3 L u) :=
      mul_le_mul (pow_le_pow_left₀ ha1 ha12 _) (ih _)
        (vTrunc3_nonneg_b34 ha1 hβ K _) (pow_nonneg (le_trans ha1 ha12) _)
    linarith only [h1, h2]

private lemma universal_vTrunc3_bellman_engine_b34 {L K : ℕ} (hL : 3 ≤ L) (hK : 1 ≤ K)
    (γ lam : ℝ) (hlam : 1 < lam) (β : ℕ → ℝ)
    (hβ_nn : ∀ w, 0 ≤ β w)
    (hβ_pos : ∀ w, w < 3 ^ (L - 1) → (w % 9 = 2 ∨ w % 9 = 8) → 0 < β w)
    (htriples : ∀ w, w < 3 ^ (L - 1) → (w % 9 = 2 ∨ w % 9 = 8) →
      (β w) ^ 3 ≤
        (((3 : ℝ) / 2) ^ γ / lam) ^ 3 *
          vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β K w *
          vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 3 ^ (L - 1)) *
          vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 2 * 3 ^ (L - 1))) :
    let a := (2 : ℝ) ^ (-γ) / lam
    let z := zExt3 L a (vTrunc3 L a β K)
    (∀ u ∈ U3 L, 0 < z u) ∧
    (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → bellmanOp L γ geomMean3 z u = lam * z u) ∧
    (∀ u ∈ U3 L, lam * z u ≤ bellmanOp L γ geomMean3 z u) := by
  have hlam_pos : 0 < lam := by linarith only [hlam]
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((3 : ℝ) / 2) ^ γ / lam
  have ha_pos : 0 < a := div_pos (Real.rpow_pos_of_pos (by norm_num) (-γ)) hlam_pos
  have hb_pos : 0 < b := div_pos (Real.rpow_pos_of_pos (by norm_num) γ) hlam_pos
  set v : ℕ → ℝ := vTrunc3 L a β K
  set z : ℕ → ℝ := zExt3 L a v
  have hz_pos : ∀ u ∈ U3 L, 0 < z u := by
    intro u hu
    unfold z zExt3
    exact mul_pos (pow_pos ha_pos _)
      (vTrunc3_pos_b34 hL ha_pos hβ_nn hβ_pos hK (dblDist3_hit_mem_Act3_b34 (by omega) hu))
  have hinact_eq : ∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) →
      bellmanOp L γ geomMean3 z u = lam * z u := by
    intro u hu hinact
    unfold bellmanOp
    simp only [hinact, ↓reduceIte, add_zero]
    unfold z zExt3
    have hstep := dblDist3_step_b34 (by omega) hu hinact
    have hiter : (dbl3 L)^[dblDist3 u] u = (dbl3 L)^[dblDist3 (dbl3 L u)] (dbl3 L u) := by
      rw [hstep, Function.iterate_succ_apply]
    rw [hiter, hstep, pow_succ']
    have h2eq : (2 : ℝ) ^ (-γ) = lam * a := by
      dsimp only [a]; field_simp [hlam_ne]
    rw [h2eq]; ring
  refine ⟨hz_pos, hinact_eq, ?_⟩
  intro u hu
  by_cases hact : u % 9 = 2 ∨ u % 9 = 8
  · have huAct : u ∈ Act3 L := by
      rw [mem_Act3_iff_b34]; exact ⟨(mem_U3_iff_b34.mp hu).1, hact⟩
    have hzu : z u = v u := by
      unfold z zExt3
      rw [dblDist3_of_act_b34 hact, pow_zero, one_mul, Function.iterate_zero, id_eq]
    have hzdbl : a * z (dbl3 L u) = a ^ actGap3 u * v (nextAct3 L u) := by
      unfold z zExt3 nextAct3
      rw [actGap3_eq_succ_dblDist3_b34 (by omega) huAct, Function.iterate_succ_apply, pow_succ']
      ring
    have hcol := universal_active_orbit_collapse_b34 hL huAct
    have hzlift : ∀ r < 3, z (oddLift3 L u r) = a ^ liftDist3 L u * v (hitLift3 L u r) := by
      intro r hr
      unfold z zExt3 hitLift3
      rw [hcol.1 r hr]
    have hprod_eq : z (oddLift3 L u 0) * z (oddLift3 L u 1) * z (oddLift3 L u 2) =
        (a ^ liftDist3 L u) ^ 3 *
          (v (targetFiber3 L u) * v (targetFiber3 L u + 3 ^ (L - 1)) *
            v (targetFiber3 L u + 2 * 3 ^ (L - 1))) := by
      rw [hzlift 0 (by decide), hzlift 1 (by decide), hzlift 2 (by decide)]
      have hp := hcol.2.2.2 v
      calc (a ^ liftDist3 L u * v (hitLift3 L u 0)) * (a ^ liftDist3 L u * v (hitLift3 L u 1)) *
            (a ^ liftDist3 L u * v (hitLift3 L u 2))
          = (a ^ liftDist3 L u) ^ 3 * (v (hitLift3 L u 0) * v (hitLift3 L u 1) * v (hitLift3 L u 2)) := by ring
        _ = (a ^ liftDist3 L u) ^ 3 *
              (v (targetFiber3 L u) * v (targetFiber3 L u + 3 ^ (L - 1)) *
                v (targetFiber3 L u + 2 * 3 ^ (L - 1))) := by rw [hp]
    have htf := hcol.2.2.1
    have htrip := htriples (targetFiber3 L u) htf.1 htf.2
    have hbeta_le : a ^ liftDist3 L u * β (targetFiber3 L u) ≤
        b * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) := by
      unfold geomMean3
      have hLHS_nn : 0 ≤ a ^ liftDist3 L u * β (targetFiber3 L u) :=
        mul_nonneg (pow_nonneg (le_of_lt ha_pos) _) (hβ_nn _)
      have hRHS_nn : 0 ≤ b * (z (oddLift3 L u 0) * z (oddLift3 L u 1) * z (oddLift3 L u 2)) ^ ((1 : ℝ) / 3) :=
        mul_nonneg (le_of_lt hb_pos) (Real.rpow_nonneg (by
          have h0 := hz_pos _ (oddLift3_mem_U3_b34 (r := 0) (by omega) huAct (by decide))
          have h1 := hz_pos _ (oddLift3_mem_U3_b34 (r := 1) (by omega) huAct (by decide))
          have h2 := hz_pos _ (oddLift3_mem_U3_b34 (r := 2) (by omega) huAct (by decide))
          positivity) _)
      have hcube : (a ^ liftDist3 L u * β (targetFiber3 L u)) ^ 3 ≤
          (b * (z (oddLift3 L u 0) * z (oddLift3 L u 1) * z (oddLift3 L u 2)) ^ ((1 : ℝ) / 3)) ^ 3 := by
        have hP_nn : 0 ≤ z (oddLift3 L u 0) * z (oddLift3 L u 1) * z (oddLift3 L u 2) := by
          have h0 := hz_pos _ (oddLift3_mem_U3_b34 (r := 0) (by omega) huAct (by decide))
          have h1 := hz_pos _ (oddLift3_mem_U3_b34 (r := 1) (by omega) huAct (by decide))
          have h2 := hz_pos _ (oddLift3_mem_U3_b34 (r := 2) (by omega) huAct (by decide))
          positivity
        have hrpow3 : ((z (oddLift3 L u 0) * z (oddLift3 L u 1) * z (oddLift3 L u 2)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
            z (oddLift3 L u 0) * z (oddLift3 L u 1) * z (oddLift3 L u 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP_nn]; norm_num
        rw [mul_pow, mul_pow, hrpow3, hprod_eq]
        have hmul := mul_le_mul_of_nonneg_left htrip
          (pow_nonneg (pow_nonneg (le_of_lt ha_pos) (liftDist3 L u)) 3)
        have hrew : b ^ 3 * ((a ^ liftDist3 L u) ^ 3 *
            (v (targetFiber3 L u) * v (targetFiber3 L u + 3 ^ (L - 1)) *
              v (targetFiber3 L u + 2 * 3 ^ (L - 1)))) =
            (a ^ liftDist3 L u) ^ 3 *
              (b ^ 3 * v (targetFiber3 L u) * v (targetFiber3 L u + 3 ^ (L - 1)) *
                v (targetFiber3 L u + 2 * 3 ^ (L - 1))) := by ring
        linarith only [hmul, hrew]
      by_contra hlt
      have hgt : b * (z (oddLift3 L u 0) * z (oddLift3 L u 1) * z (oddLift3 L u 2)) ^ ((1 : ℝ) / 3) <
          a ^ liftDist3 L u * β (targetFiber3 L u) := lt_of_not_ge hlt
      have hgt3 := pow_lt_pow_left₀ hgt hRHS_nn (by decide : 3 ≠ 0)
      linarith only [hcube, hgt3]
    have hv_step : v u ≤ a ^ liftDist3 L u * β (targetFiber3 L u) + a ^ actGap3 u * v (nextAct3 L u) := by
      have hle := vTrunc3_le_succ_b34 (L := L) (le_of_lt ha_pos) hβ_nn K u
      exact hle
    have hbell : bellmanOp L γ geomMean3 z u =
        lam * (a * z (dbl3 L u) + b * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))) := by
      unfold bellmanOp
      simp only [hact, ↓reduceIte]
      have h2eq : (2 : ℝ) ^ (-γ) = lam * a := by dsimp only [a]; field_simp [hlam_ne]
      have h3eq : ((3 : ℝ) / 2) ^ γ = lam * b := by dsimp only [b]; field_simp [hlam_ne]
      rw [h2eq, h3eq]; ring
    change lam * z u ≤ bellmanOp L γ geomMean3 z u
    rw [hbell, hzu]
    have hineq : v u ≤ a * z (dbl3 L u) +
        b * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) := by
      rw [hzdbl]; linarith only [hv_step, hbeta_le]
    exact mul_le_mul_of_nonneg_left hineq (le_of_lt hlam_pos)
  · rw [hinact_eq u hu hact]

private lemma geomMean3_super_eig_to_kappaQ_b34 {L : ℕ} (hL : 2 ≤ L) {γ lam : ℝ}
    (hlam : 1 < lam) {z : ℕ → ℝ} (hz : ∀ u ∈ U3 L, 0 < z u)
    (hcert : ∀ u ∈ U3 L, lam * z u ≤ bellmanOp L γ geomMean3 z u) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
      (∀ k : ℕ, L ≤ k →
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
        C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p) := by
  have hh3_pos : 0 < h3 γ := by
    unfold h3 hGen
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) (-γ)
    have h2 : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ / 3 :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) γ) (by norm_num)
    linarith only [h1, h2]
  have hlam_pos : 0 < lam := by linarith only [hlam]
  set dbar : ℝ := Real.log (h3 γ / lam)
  have hpois : ∀ u ∈ U3 L,
      (0 : ℝ) - pbKernelOp L γ z (fun _ => 0) u ≤ dbar - pbDefect L γ z u := by
    intro u hu
    have hK0 : pbKernelOp L γ z (fun _ => 0) u = 0 := by
      unfold pbKernelOp; split_ifs <;> ring
    rw [hK0, sub_zero]
    unfold pbDefect dbar
    rw [Real.log_div (ne_of_gt hh3_pos) (ne_of_gt hlam_pos)]
    have hdiv : lam ≤ bellmanOp L γ geomMean3 z u / z u :=
      (le_div_iff₀ (hz u hu)).mpr (hcert u hu)
    have hlog : Real.log lam ≤ Real.log (bellmanOp L γ geomMean3 z u / z u) :=
      Real.log_le_log hlam_pos hdiv
    linarith only [hlog]
  have hexp : 1 < h3 γ * Real.exp (-dbar) := by
    dsimp only [dbar]
    rw [Real.exp_neg, Real.exp_log (div_pos hh3_pos hlam_pos)]
    have hh3_ne : h3 γ ≠ 0 := ne_of_gt hh3_pos
    have heq : h3 γ * (h3 γ / lam)⁻¹ = lam := by field_simp [hh3_ne]
    rw [heq]; exact hlam
  exact exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.2.2 hL γ dbar hz hpois hexp

/-- Pure-`ℚ` counterpart of `vTrunc3` for instant exact rational certificate evaluation. -/
private def vTrunc3Q (L : ℕ) (a : ℚ) (β : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | K + 1, u =>
      a ^ liftDist3 L u * β (targetFiber3 L u) +
        a ^ actGap3 u * vTrunc3Q L a β K (nextAct3 L u)

private lemma vTrunc3Q_cast_b34 (L : ℕ) (a : ℚ) (β : ℕ → ℚ) (K u : ℕ) :
    ((vTrunc3Q L a β K u : ℚ) : ℝ) = vTrunc3 L (a : ℝ) (fun w => (β w : ℝ)) K u := by
  induction K generalizing u with
  | zero => simp [vTrunc3Q, vTrunc3]
  | succ K ih =>
    unfold vTrunc3Q vTrunc3
    push_cast
    rw [ih]

private lemma rat_le_two_neg_rpow_div_b34 {a0 lam : ℝ} {p q : ℕ}
    (_ha0 : 0 ≤ a0) (hlam : 0 < lam) (hq : 0 < q)
    (hpow : (a0 * lam) ^ q * (2 : ℝ) ^ p ≤ 1) :
    a0 ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) / lam := by
  rw [le_div_iff₀ hlam]
  have hr_pos : 0 < (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have hrq : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q = ((2 : ℝ) ^ p)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : -((p : ℝ) / (q : ℝ)) * (q : ℝ) = -(p : ℝ) := by field_simp [hq_ne]
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hle_q : (a0 * lam) ^ q ≤ ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q := by
    rw [hrq, ← one_div]
    exact (le_div_iff₀ h2p_pos).mpr (by linarith only [hpow])
  by_contra hlt
  have hgt : (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) < a0 * lam := lt_of_not_ge hlt
  have hgt_q : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q < (a0 * lam) ^ q :=
    pow_lt_pow_left₀ hgt (le_of_lt hr_pos) (by omega)
  linarith only [hle_q, hgt_q]

private lemma rat_le_div_rpow_div_b34 {num den : ℕ} {b0 lam : ℝ} {p q : ℕ}
    (hnum : 0 < num) (hden : 0 < den) (_hb0 : 0 ≤ b0) (hlam : 0 < lam) (hq : 0 < q)
    (hpow : (b0 * lam) ^ q * (den : ℝ) ^ p ≤ (num : ℝ) ^ p) :
    b0 ≤ ((num : ℝ) / (den : ℝ)) ^ ((p : ℝ) / (q : ℝ)) / lam := by
  rw [le_div_iff₀ hlam]
  have hnum_pos : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hfrac_pos : (0 : ℝ) < (num : ℝ) / (den : ℝ) := div_pos hnum_pos hden_pos
  have hr_pos : 0 < ((num : ℝ) / (den : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := Real.rpow_pos_of_pos hfrac_pos _
  have hrq : (((num : ℝ) / (den : ℝ)) ^ ((p : ℝ) / (q : ℝ))) ^ q =
      (num : ℝ) ^ p / (den : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hfrac_pos)]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : ((p : ℝ) / (q : ℝ)) * (q : ℝ) = (p : ℝ) := by field_simp [hq_ne]
    rw [hexp, Real.rpow_natCast, div_pow]
  have hle_q : (b0 * lam) ^ q ≤ (((num : ℝ) / (den : ℝ)) ^ ((p : ℝ) / (q : ℝ))) ^ q := by
    rw [hrq]
    exact (le_div_iff₀ (pow_pos hden_pos p)).mpr hpow
  by_contra hlt
  have hgt : ((num : ℝ) / (den : ℝ)) ^ ((p : ℝ) / (q : ℝ)) < b0 * lam := lt_of_not_ge hlt
  have hgt_q : (((num : ℝ) / (den : ℝ)) ^ ((p : ℝ) / (q : ℝ))) ^ q < (b0 * lam) ^ q :=
    pow_lt_pow_left₀ hgt (le_of_lt hr_pos) (by omega)
  linarith only [hle_q, hgt_q]

private lemma b3_a_pow_anti_b34 {lam γ1 γ2 : ℝ} (hlam : 0 < lam) (hγ : γ1 ≤ γ2)
    {e : ℕ} (he : 2 ≤ e) :
    (((3 : ℝ) / 2) ^ γ2 / lam) ^ 3 * ((2 : ℝ) ^ (-γ2) / lam) ^ e ≤
      (((3 : ℝ) / 2) ^ γ1 / lam) ^ 3 * ((2 : ℝ) ^ (-γ1) / lam) ^ e := by
  have hident : ∀ γ : ℝ,
      (((3 : ℝ) / 2) ^ γ / lam) ^ 3 * ((2 : ℝ) ^ (-γ) / lam) ^ e =
        (lam ^ (3 + e))⁻¹ * ((27 : ℝ) / (8 * (2 : ℝ) ^ e)) ^ γ := by
    intro γ
    have h2ne : (2 : ℝ) ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) γ)
    have h3pos : (0 : ℝ) < (3 : ℝ) := by norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
    have hbase : ((27 : ℝ) / (8 * (2 : ℝ) ^ e)) ^ γ =
        ((3 : ℝ) ^ γ) ^ 3 / (((2 : ℝ) ^ γ) ^ 3 * ((2 : ℝ) ^ γ) ^ e) := by
      have h27 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [Real.div_rpow (by positivity) (by positivity), h27, h8,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (3 : ℝ) 3, ← Real.rpow_mul (le_of_lt h3pos),
        mul_comm ((3 : ℕ) : ℝ) γ, Real.rpow_mul (le_of_lt h3pos), Real.rpow_natCast,
        ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (le_of_lt h2pos),
        mul_comm ((3 : ℕ) : ℝ) γ, Real.rpow_mul (le_of_lt h2pos), Real.rpow_natCast,
        ← Real.rpow_natCast (2 : ℝ) e, ← Real.rpow_mul (le_of_lt h2pos),
        mul_comm ((e : ℕ) : ℝ) γ, Real.rpow_mul (le_of_lt h2pos), Real.rpow_natCast]
    rw [hbase, Real.div_rpow (le_of_lt h3pos) (le_of_lt h2pos), Real.rpow_neg (le_of_lt h2pos),
      div_pow, div_pow, div_pow, inv_pow, pow_add]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    field_simp [h2ne, hlam_ne]
  rw [hident γ2, hident γ1]
  have hbase_le1 : (27 : ℝ) / (8 * (2 : ℝ) ^ e) ≤ 1 := by
    have h2e : (4 : ℝ) ≤ (2 : ℝ) ^ e := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ e := pow_le_pow_right₀ (by norm_num) he
    rw [div_le_one (by positivity)]
    linarith only [h2e]
  have hbase_pos : (0 : ℝ) < (27 : ℝ) / (8 * (2 : ℝ) ^ e) := by positivity
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hγ) (by positivity)

private lemma vTrunc3_factor_pow_b34 {L e K u : ℕ} {a : ℝ} {β : ℕ → ℝ}
    (he1 : e ≤ liftDist3 L u) (he2 : e ≤ actGap3 u) :
    vTrunc3 L a β (K + 1) u =
      a ^ e * (a ^ (liftDist3 L u - e) * β (targetFiber3 L u) +
        a ^ (actGap3 u - e) * vTrunc3 L a β K (nextAct3 L u)) := by
  conv_lhs => unfold vTrunc3
  rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le he1,
    ← mul_assoc, ← pow_add, Nat.add_sub_of_le he2]

private lemma L3_continuous_ray_cert_b34 (γ : ℝ) (hγ : γ ≤ (41 : ℝ) / 50) :
    let lam : ℝ := 1001 / 1000
    let a : ℝ := (2 : ℝ) ^ (-γ) / lam
    let β : ℕ → ℝ := fun w => if w = 2 then 1 else 9 / 8
    let z : ℕ → ℝ := zExt3 3 a (vTrunc3 3 a β 4)
    (∀ u ∈ U3 3, 0 < z u) ∧
    (∀ u ∈ U3 3, lam * z u ≤ bellmanOp 3 γ geomMean3 z u) := by
  set lam : ℝ := 1001 / 1000
  have hlam : (1 : ℝ) < lam := by norm_num [lam]
  have hlam_pos : (0 : ℝ) < lam := by linarith only [hlam]
  set βQ : ℕ → ℚ := fun w => if w = 2 then 1 else 9 / 8
  set β : ℕ → ℝ := fun w => if w = 2 then 1 else 9 / 8
  have hβ_cast : ∀ w, (βQ w : ℝ) = β w := by
    intro w; dsimp only [βQ, β]; split_ifs <;> norm_num
  have hβ_nn : ∀ w, 0 ≤ β w := by intro w; dsimp only [β]; split_ifs <;> norm_num
  have hβ_pos : ∀ w, w < 3 ^ (3 - 1) → (w % 9 = 2 ∨ w % 9 = 8) → 0 < β w := by
    intro w _ _; dsimp only [β]; split_ifs <;> norm_num
  set g0 : ℝ := (41 : ℝ) / 50
  set a_g := (2 : ℝ) ^ (-γ) / lam
  set b_g := ((3 : ℝ) / 2) ^ γ / lam
  set a_g0 := (2 : ℝ) ^ (-g0) / lam
  set b_g0 := ((3 : ℝ) / 2) ^ g0 / lam
  have hag0_le_ag : a_g0 ≤ a_g :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ])) (le_of_lt hlam_pos)
  have hag0_pos : 0 < a_g0 := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hlam_pos
  have ha0_le : ((2829 / 5000 : ℚ) : ℝ) ≤ a_g0 := by
    have hpow : (((2829 / 5000 : ℚ) : ℝ) * lam) ^ 50 * (2 : ℝ) ^ 41 ≤ 1 := by
      dsimp only [lam]; norm_num
    simpa [g0, a_g0] using rat_le_two_neg_rpow_div_b34 (p := 41) (q := 50)
      (by norm_num) hlam_pos (by decide) hpow
  have hb0_le : ((1393 / 1000 : ℚ) : ℝ) ≤ b_g0 := by
    have hpow : (((1393 / 1000 : ℚ) : ℝ) * lam) ^ 50 * (2 : ℝ) ^ 41 ≤ (3 : ℝ) ^ 41 := by
      dsimp only [lam]; norm_num
    simpa [g0, b_g0] using rat_le_div_rpow_div_b34 (num := 3) (den := 2) (p := 41) (q := 50)
      (by decide) (by decide) (by norm_num) hlam_pos (by decide) hpow
  have heng := universal_vTrunc3_bellman_engine_b34 (L := 3) (K := 4) (by decide) (by decide)
    γ lam hlam β hβ_nn hβ_pos ?_
  · exact ⟨heng.1, heng.2.2⟩
  · intro w hwlt hwact
    have hw_cases : w = 2 ∨ w = 8 := by omega
    rcases hw_cases with rfl | rfl
    · -- Triple w = 2: {2, 11, 20}, each has liftDist3 ≥ 1, so factor a^3!
      have hfac : ∀ u ∈ ({2, 11, 20} : Finset ℕ), ∀ a : ℝ,
          vTrunc3 3 a β 4 u =
            a * (a ^ (liftDist3 3 u - 1) * β (targetFiber3 3 u) +
              a ^ (actGap3 u - 1) * vTrunc3 3 a β 3 (nextAct3 3 u)) := by
        intro u hu a
        have he1 : 1 ≤ liftDist3 3 u := by
          fin_cases hu <;> decide
        have he2 : 1 ≤ actGap3 u := by
          fin_cases hu <;> decide
        simpa [pow_one] using vTrunc3_factor_pow_b34 (L := 3) (e := 1) (K := 3) (a := a) (β := β) he1 he2
      let R : ℕ → ℝ → ℝ := fun u a =>
        a ^ (liftDist3 3 u - 1) * β (targetFiber3 3 u) +
          a ^ (actGap3 u - 1) * vTrunc3 3 a β 3 (nextAct3 3 u)
      have hR_nn : ∀ u a, 0 ≤ a → 0 ≤ R u a := fun u a ha =>
        add_nonneg (mul_nonneg (pow_nonneg ha _) (hβ_nn _))
          (mul_nonneg (pow_nonneg ha _) (vTrunc3_nonneg_b34 ha hβ_nn 3 _))
      have hR_mono : ∀ u, R u a_g0 ≤ R u a_g := fun u =>
        add_le_add
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hag0_pos) hag0_le_ag _) (hβ_nn _))
          (mul_le_mul (pow_le_pow_left₀ (le_of_lt hag0_pos) hag0_le_ag _)
            (vTrunc3_mono_a_b34 (le_of_lt hag0_pos) hag0_le_ag hβ_nn 3 _)
            (vTrunc3_nonneg_b34 (le_of_lt hag0_pos) hβ_nn 3 _)
            (pow_nonneg (le_trans (le_of_lt hag0_pos) hag0_le_ag) _))
      have hmon : b_g0 ^ 3 * vTrunc3 3 a_g0 β 4 2 * vTrunc3 3 a_g0 β 4 11 * vTrunc3 3 a_g0 β 4 20 ≤
          b_g ^ 3 * vTrunc3 3 a_g β 4 2 * vTrunc3 3 a_g β 4 11 * vTrunc3 3 a_g β 4 20 := by
        rw [hfac 2 (by decide) a_g0, hfac 11 (by decide) a_g0, hfac 20 (by decide) a_g0,
          hfac 2 (by decide) a_g, hfac 11 (by decide) a_g, hfac 20 (by decide) a_g]
        have hrew : ∀ (b a r2 r11 r20 : ℝ),
            b ^ 3 * (a * r2) * (a * r11) * (a * r20) = (b ^ 3 * a ^ 3) * (r2 * r11 * r20) := by
          intros; ring
        rw [hrew, hrew]
        have hba := b3_a_pow_anti_b34 hlam_pos hγ (e := 3) (by decide)
        have hRprod : R 2 a_g0 * R 11 a_g0 * R 20 a_g0 ≤ R 2 a_g * R 11 a_g * R 20 a_g :=
          mul_le_mul
            (mul_le_mul (hR_mono 2) (hR_mono 11) (hR_nn 11 _ (le_of_lt hag0_pos))
              (hR_nn 2 _ (le_trans (le_of_lt hag0_pos) hag0_le_ag)))
            (hR_mono 20) (hR_nn 20 _ (le_of_lt hag0_pos))
            (mul_nonneg (hR_nn 2 _ (le_trans (le_of_lt hag0_pos) hag0_le_ag))
              (hR_nn 11 _ (le_trans (le_of_lt hag0_pos) hag0_le_ag)))
        exact mul_le_mul hba hRprod
          (mul_nonneg (mul_nonneg (hR_nn 2 _ (le_of_lt hag0_pos)) (hR_nn 11 _ (le_of_lt hag0_pos)))
            (hR_nn 20 _ (le_of_lt hag0_pos)))
          (mul_nonneg (pow_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt hlam_pos)) 3)
            (pow_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt hlam_pos)) 3))
      have hq : (βQ 2) ^ 3 ≤
          (1393 / 1000 : ℚ) ^ 3 * vTrunc3Q 3 (2829 / 5000) βQ 4 2 *
            vTrunc3Q 3 (2829 / 5000) βQ 4 11 * vTrunc3Q 3 (2829 / 5000) βQ 4 20 := by
        dsimp only [βQ]
        norm_num [vTrunc3Q, liftDist3, targetFiber3, actGap3, nextAct3, hitLift3, oddLift3,
          oddBase3, dblDist3, dbl3]
      have hqR : (β 2) ^ 3 ≤
          ((1393 / 1000 : ℚ) : ℝ) ^ 3 * vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 2 *
            vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 11 *
            vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 20 := by
        have hcast : ((βQ 2 : ℝ)) ^ 3 ≤
            ((1393 / 1000 : ℚ) : ℝ) ^ 3 * ((vTrunc3Q 3 (2829 / 5000) βQ 4 2 : ℚ) : ℝ) *
              ((vTrunc3Q 3 (2829 / 5000) βQ 4 11 : ℚ) : ℝ) *
              ((vTrunc3Q 3 (2829 / 5000) βQ 4 20 : ℚ) : ℝ) := by exact_mod_cast hq
        simp only [hβ_cast, vTrunc3Q_cast_b34] at hcast
        simpa [hβ_cast] using hcast
      have hpt : ((1393 / 1000 : ℚ) : ℝ) ^ 3 * vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 2 *
            vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 11 *
            vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 20 ≤
          b_g0 ^ 3 * vTrunc3 3 a_g0 β 4 2 * vTrunc3 3 a_g0 β 4 11 * vTrunc3 3 a_g0 β 4 20 := by
        have ha0_nn : (0 : ℝ) ≤ ((2829 / 5000 : ℚ) : ℝ) := by norm_num
        have hv2 := vTrunc3_mono_a_b34 (L := 3) ha0_nn ha0_le hβ_nn 4 2
        have hv11 := vTrunc3_mono_a_b34 (L := 3) ha0_nn ha0_le hβ_nn 4 11
        have hv20 := vTrunc3_mono_a_b34 (L := 3) ha0_nn ha0_le hβ_nn 4 20
        have hb3 : ((1393 / 1000 : ℚ) : ℝ) ^ 3 ≤ b_g0 ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hb0_le 3
        have hn2 := vTrunc3_nonneg_b34 (L := 3) ha0_nn hβ_nn 4 2
        have hn11 := vTrunc3_nonneg_b34 (L := 3) ha0_nn hβ_nn 4 11
        have hn20 := vTrunc3_nonneg_b34 (L := 3) ha0_nn hβ_nn 4 20
        have hb_nn : 0 ≤ b_g0 ^ 3 := pow_nonneg (le_trans (by norm_num) hb0_le) 3
        have hn2' := vTrunc3_nonneg_b34 (L := 3) (le_of_lt hag0_pos) hβ_nn 4 2
        have hn11' := vTrunc3_nonneg_b34 (L := 3) (le_of_lt hag0_pos) hβ_nn 4 11
        exact mul_le_mul
          (mul_le_mul (mul_le_mul hb3 hv2 hn2 hb_nn) hv11 hn11 (mul_nonneg hb_nn hn2'))
          hv20 hn20 (mul_nonneg (mul_nonneg hb_nn hn2') hn11')
      have hres := le_trans hqR (le_trans hpt hmon)
      simpa only [Nat.reduceSub, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul] using hres
    · -- Triple w = 8: {8, 17, 26}, liftDist3 3 8 = 2, factor a^2 from v(8)!
      have hfac8 : ∀ a : ℝ, vTrunc3 3 a β 4 8 =
          a ^ 2 * (a ^ (liftDist3 3 8 - 2) * β (targetFiber3 3 8) +
            a ^ (actGap3 8 - 2) * vTrunc3 3 a β 3 (nextAct3 3 8)) := fun a =>
        vTrunc3_factor_pow_b34 (L := 3) (e := 2) (K := 3) (a := a) (β := β) (by decide) (by decide)
      let R8 : ℝ → ℝ := fun a =>
        a ^ (liftDist3 3 8 - 2) * β (targetFiber3 3 8) +
          a ^ (actGap3 8 - 2) * vTrunc3 3 a β 3 (nextAct3 3 8)
      have hR8_nn : ∀ a, 0 ≤ a → 0 ≤ R8 a := fun a ha =>
        add_nonneg (mul_nonneg (pow_nonneg ha _) (hβ_nn _))
          (mul_nonneg (pow_nonneg ha _) (vTrunc3_nonneg_b34 ha hβ_nn 3 _))
      have hR8_mono : R8 a_g0 ≤ R8 a_g :=
        add_le_add
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hag0_pos) hag0_le_ag _) (hβ_nn _))
          (mul_le_mul (pow_le_pow_left₀ (le_of_lt hag0_pos) hag0_le_ag _)
            (vTrunc3_mono_a_b34 (le_of_lt hag0_pos) hag0_le_ag hβ_nn 3 _)
            (vTrunc3_nonneg_b34 (le_of_lt hag0_pos) hβ_nn 3 _)
            (pow_nonneg (le_trans (le_of_lt hag0_pos) hag0_le_ag) _))
      have hmon : b_g0 ^ 3 * vTrunc3 3 a_g0 β 4 8 * vTrunc3 3 a_g0 β 4 17 * vTrunc3 3 a_g0 β 4 26 ≤
          b_g ^ 3 * vTrunc3 3 a_g β 4 8 * vTrunc3 3 a_g β 4 17 * vTrunc3 3 a_g β 4 26 := by
        rw [hfac8 a_g0, hfac8 a_g]
        have hrew : ∀ (b a r8 v17 v26 : ℝ),
            b ^ 3 * (a ^ 2 * r8) * v17 * v26 = (b ^ 3 * a ^ 2) * (r8 * v17 * v26) := by
          intros; ring
        rw [hrew, hrew]
        have hba := b3_a_pow_anti_b34 hlam_pos hγ (e := 2) (by decide)
        have h17 := vTrunc3_mono_a_b34 (L := 3) (le_of_lt hag0_pos) hag0_le_ag hβ_nn 4 17
        have h26 := vTrunc3_mono_a_b34 (L := 3) (le_of_lt hag0_pos) hag0_le_ag hβ_nn 4 26
        have hn17 := vTrunc3_nonneg_b34 (L := 3) (le_of_lt hag0_pos) hβ_nn 4 17
        have hn26 := vTrunc3_nonneg_b34 (L := 3) (le_of_lt hag0_pos) hβ_nn 4 26
        have hag_nn : 0 ≤ a_g := le_trans (le_of_lt hag0_pos) hag0_le_ag
        have hRprod : R8 a_g0 * vTrunc3 3 a_g0 β 4 17 * vTrunc3 3 a_g0 β 4 26 ≤
            R8 a_g * vTrunc3 3 a_g β 4 17 * vTrunc3 3 a_g β 4 26 :=
          mul_le_mul
            (mul_le_mul hR8_mono h17 hn17 (hR8_nn _ hag_nn))
            h26 hn26
            (mul_nonneg (hR8_nn _ hag_nn) (vTrunc3_nonneg_b34 hag_nn hβ_nn 4 17))
        exact mul_le_mul hba hRprod
          (mul_nonneg (mul_nonneg (hR8_nn _ (le_of_lt hag0_pos)) hn17) hn26)
          (mul_nonneg (pow_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt hlam_pos)) 3)
            (pow_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt hlam_pos)) 2))
      have hq : (βQ 8) ^ 3 ≤
          (1393 / 1000 : ℚ) ^ 3 * vTrunc3Q 3 (2829 / 5000) βQ 4 8 *
            vTrunc3Q 3 (2829 / 5000) βQ 4 17 * vTrunc3Q 3 (2829 / 5000) βQ 4 26 := by
        dsimp only [βQ]
        norm_num [vTrunc3Q, liftDist3, targetFiber3, actGap3, nextAct3, hitLift3, oddLift3,
          oddBase3, dblDist3, dbl3]
      have hqR : (β 8) ^ 3 ≤
          ((1393 / 1000 : ℚ) : ℝ) ^ 3 * vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 8 *
            vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 17 *
            vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 26 := by
        have hcast : ((βQ 8 : ℝ)) ^ 3 ≤
            ((1393 / 1000 : ℚ) : ℝ) ^ 3 * ((vTrunc3Q 3 (2829 / 5000) βQ 4 8 : ℚ) : ℝ) *
              ((vTrunc3Q 3 (2829 / 5000) βQ 4 17 : ℚ) : ℝ) *
              ((vTrunc3Q 3 (2829 / 5000) βQ 4 26 : ℚ) : ℝ) := by exact_mod_cast hq
        simp only [hβ_cast, vTrunc3Q_cast_b34] at hcast
        simpa [hβ_cast] using hcast
      have hpt : ((1393 / 1000 : ℚ) : ℝ) ^ 3 * vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 8 *
            vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 17 *
            vTrunc3 3 ((2829 / 5000 : ℚ) : ℝ) β 4 26 ≤
          b_g0 ^ 3 * vTrunc3 3 a_g0 β 4 8 * vTrunc3 3 a_g0 β 4 17 * vTrunc3 3 a_g0 β 4 26 := by
        have ha0_nn : (0 : ℝ) ≤ ((2829 / 5000 : ℚ) : ℝ) := by norm_num
        have hv8 := vTrunc3_mono_a_b34 (L := 3) ha0_nn ha0_le hβ_nn 4 8
        have hv17 := vTrunc3_mono_a_b34 (L := 3) ha0_nn ha0_le hβ_nn 4 17
        have hv26 := vTrunc3_mono_a_b34 (L := 3) ha0_nn ha0_le hβ_nn 4 26
        have hb3 : ((1393 / 1000 : ℚ) : ℝ) ^ 3 ≤ b_g0 ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hb0_le 3
        have hn8 := vTrunc3_nonneg_b34 (L := 3) ha0_nn hβ_nn 4 8
        have hn17 := vTrunc3_nonneg_b34 (L := 3) ha0_nn hβ_nn 4 17
        have hn26 := vTrunc3_nonneg_b34 (L := 3) ha0_nn hβ_nn 4 26
        have hb_nn : 0 ≤ b_g0 ^ 3 := pow_nonneg (le_trans (by norm_num) hb0_le) 3
        have hn8' := vTrunc3_nonneg_b34 (L := 3) (le_of_lt hag0_pos) hβ_nn 4 8
        have hn17' := vTrunc3_nonneg_b34 (L := 3) (le_of_lt hag0_pos) hβ_nn 4 17
        exact mul_le_mul
          (mul_le_mul (mul_le_mul hb3 hv8 hn8 hb_nn) hv17 hn17 (mul_nonneg hb_nn hn8'))
          hv26 hn26 (mul_nonneg (mul_nonneg hb_nn hn8') hn17')
      have hres := le_trans hqR (le_trans hpt hmon)
      simpa only [Nat.reduceSub, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul] using hres

/-- Universal `L = 4, K = 4` monotone interval certifier: checks ALL `6` fiber triples on `[γ_lo, γ_hi]`
from just `6` pure-`ℚ` inequalities and rational endpoint bounds `(a0, b0_lo, b0_hi)`! -/
private lemma L4_interval_engine_b34 {γ_lo γ_hi γ : ℝ} (hlo : γ_lo ≤ γ) (hhi : γ ≤ γ_hi)
    {a0 b0_lo b0_hi : ℚ} (ha0_nn : (0 : ℚ) ≤ a0) (hb0_lo_nn : (0 : ℚ) ≤ b0_lo)
    (hb0_hi_nn : (0 : ℚ) ≤ b0_hi)
    (ha0_le : (a0 : ℝ) ≤ (2 : ℝ) ^ (-γ_hi) / (1001 / 1000 : ℝ))
    (hb0_lo_le : (b0_lo : ℝ) ≤ ((3 : ℝ) / 2) ^ γ_lo / (1001 / 1000 : ℝ))
    (hb0_hi_le : (b0_hi : ℝ) ≤ ((3 : ℝ) / 2) ^ γ_hi / (1001 / 1000 : ℝ))
    (βQ : ℕ → ℚ) (hβ_pos : ∀ w, (0 : ℚ) < βQ w)
    (hcheck_dec : ∀ w ∈ ({2, 11, 20, 8} : Finset ℕ),
      (βQ w) ^ 3 ≤
        b0_hi ^ 3 * vTrunc3Q 4 a0 βQ 4 w *
          vTrunc3Q 4 a0 βQ 4 (w + 27) * vTrunc3Q 4 a0 βQ 4 (w + 54))
    (hcheck_split : ∀ w ∈ ({17, 26} : Finset ℕ),
      let c0 := βQ (targetFiber3 4 w)
      let c1 := βQ (targetFiber3 4 (w + 27))
      let c2 := βQ (targetFiber3 4 (w + 54))
      let cprod := c0 * c1 * c2
      let vprod := vTrunc3Q 4 a0 βQ 4 w * vTrunc3Q 4 a0 βQ 4 (w + 27) * vTrunc3Q 4 a0 βQ 4 (w + 54)
      (βQ w) ^ 3 ≤ b0_lo ^ 3 * cprod + b0_hi ^ 3 * (vprod - cprod)) :
    let lam : ℝ := 1001 / 1000
    let a : ℝ := (2 : ℝ) ^ (-γ) / lam
    let β : ℕ → ℝ := fun w => (βQ w : ℝ)
    let z : ℕ → ℝ := zExt3 4 a (vTrunc3 4 a β 4)
    (∀ u ∈ U3 4, 0 < z u) ∧
    (∀ u ∈ U3 4, lam * z u ≤ bellmanOp 4 γ geomMean3 z u) := by
  set lam : ℝ := 1001 / 1000
  have hlam : (1 : ℝ) < lam := by norm_num [lam]
  have hlam_pos : (0 : ℝ) < lam := by linarith only [hlam]
  set β : ℕ → ℝ := fun w => (βQ w : ℝ)
  have hβ_nn : ∀ w, 0 ≤ β w := fun w => by dsimp only [β]; exact_mod_cast le_of_lt (hβ_pos w)
  have hβ_posR : ∀ w, w < 3 ^ (4 - 1) → (w % 9 = 2 ∨ w % 9 = 8) → 0 < β w :=
    fun w _ _ => by dsimp only [β]; exact_mod_cast hβ_pos w
  set a_g := (2 : ℝ) ^ (-γ) / lam
  set b_g := ((3 : ℝ) / 2) ^ γ / lam
  set a_hi := (2 : ℝ) ^ (-γ_hi) / lam
  set b_lo := ((3 : ℝ) / 2) ^ γ_lo / lam
  set b_hi := ((3 : ℝ) / 2) ^ γ_hi / lam
  have ha_hi_pos : 0 < a_hi := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hlam_pos
  have ha_hi_le_g : a_hi ≤ a_g :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hhi])) (le_of_lt hlam_pos)
  have hb_lo_le_g : b_lo ≤ b_g :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo) (le_of_lt hlam_pos)
  have ha0_nnR : (0 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast ha0_nn
  have hb0_lo_nnR : (0 : ℝ) ≤ (b0_lo : ℝ) := by exact_mod_cast hb0_lo_nn
  have hb0_hi_nnR : (0 : ℝ) ≤ (b0_hi : ℝ) := by exact_mod_cast hb0_hi_nn
  have heng := universal_vTrunc3_bellman_engine_b34 (L := 4) (K := 4) (by decide) (by decide)
    γ lam hlam β hβ_nn hβ_posR ?_
  · exact ⟨heng.1, heng.2.2⟩
  · intro w hwlt hwact
    have hw_cases : w ∈ ({2, 11, 20, 8} : Finset ℕ) ∨ w ∈ ({17, 26} : Finset ℕ) := by
      have : w = 2 ∨ w = 8 ∨ w = 11 ∨ w = 17 ∨ w = 20 ∨ w = 26 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hw_cases with hdec | hspl
    · -- Triples {2, 11, 20, 8}: every member u ∈ {w, w+27, w+54} has liftDist3 4 u ≥ 1, factor a^3!
      have hfac_u : ∀ u, 1 ≤ liftDist3 4 u → 1 ≤ actGap3 u → ∀ a : ℝ,
          vTrunc3 4 a β 4 u =
            a * (a ^ (liftDist3 4 u - 1) * β (targetFiber3 4 u) +
              a ^ (actGap3 u - 1) * vTrunc3 4 a β 3 (nextAct3 4 u)) := fun u h1 h2 a => by
        simpa [pow_one] using vTrunc3_factor_pow_b34 (L := 4) (e := 1) (K := 3) (a := a) (β := β) h1 h2
      have hd0 : 1 ≤ liftDist3 4 w ∧ 1 ≤ actGap3 w := by fin_cases hdec <;> decide
      have hd1 : 1 ≤ liftDist3 4 (w + 27) ∧ 1 ≤ actGap3 (w + 27) := by fin_cases hdec <;> decide
      have hd2 : 1 ≤ liftDist3 4 (w + 54) ∧ 1 ≤ actGap3 (w + 54) := by fin_cases hdec <;> decide
      let R : ℕ → ℝ → ℝ := fun u a =>
        a ^ (liftDist3 4 u - 1) * β (targetFiber3 4 u) +
          a ^ (actGap3 u - 1) * vTrunc3 4 a β 3 (nextAct3 4 u)
      have hR_nn : ∀ u a, 0 ≤ a → 0 ≤ R u a := fun u a ha =>
        add_nonneg (mul_nonneg (pow_nonneg ha _) (hβ_nn _))
          (mul_nonneg (pow_nonneg ha _) (vTrunc3_nonneg_b34 ha hβ_nn 3 _))
      have hR_mono : ∀ u, R u a_hi ≤ R u a_g := fun u =>
        add_le_add
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt ha_hi_pos) ha_hi_le_g _) (hβ_nn _))
          (mul_le_mul (pow_le_pow_left₀ (le_of_lt ha_hi_pos) ha_hi_le_g _)
            (vTrunc3_mono_a_b34 (le_of_lt ha_hi_pos) ha_hi_le_g hβ_nn 3 _)
            (vTrunc3_nonneg_b34 (le_of_lt ha_hi_pos) hβ_nn 3 _)
            (pow_nonneg (le_trans (le_of_lt ha_hi_pos) ha_hi_le_g) _))
      have hmon : b_hi ^ 3 * vTrunc3 4 a_hi β 4 w * vTrunc3 4 a_hi β 4 (w + 27) *
            vTrunc3 4 a_hi β 4 (w + 54) ≤
          b_g ^ 3 * vTrunc3 4 a_g β 4 w * vTrunc3 4 a_g β 4 (w + 27) *
            vTrunc3 4 a_g β 4 (w + 54) := by
        rw [hfac_u w hd0.1 hd0.2 a_hi, hfac_u (w + 27) hd1.1 hd1.2 a_hi,
          hfac_u (w + 54) hd2.1 hd2.2 a_hi,
          hfac_u w hd0.1 hd0.2 a_g, hfac_u (w + 27) hd1.1 hd1.2 a_g,
          hfac_u (w + 54) hd2.1 hd2.2 a_g]
        have hrew : ∀ (b a r0 r1 r2 : ℝ),
            b ^ 3 * (a * r0) * (a * r1) * (a * r2) = (b ^ 3 * a ^ 3) * (r0 * r1 * r2) := by
          intros; ring
        rw [hrew, hrew]
        have hba := b3_a_pow_anti_b34 hlam_pos hhi (e := 3) (by decide)
        have hag_nn : 0 ≤ a_g := le_trans (le_of_lt ha_hi_pos) ha_hi_le_g
        have hRprod : R w a_hi * R (w + 27) a_hi * R (w + 54) a_hi ≤
            R w a_g * R (w + 27) a_g * R (w + 54) a_g :=
          mul_le_mul
            (mul_le_mul (hR_mono w) (hR_mono (w + 27))
              (hR_nn _ _ (le_of_lt ha_hi_pos)) (hR_nn _ _ hag_nn))
            (hR_mono (w + 54)) (hR_nn _ _ (le_of_lt ha_hi_pos))
            (mul_nonneg (hR_nn _ _ hag_nn) (hR_nn _ _ hag_nn))
        exact mul_le_mul hba hRprod
          (mul_nonneg (mul_nonneg (hR_nn _ _ (le_of_lt ha_hi_pos)) (hR_nn _ _ (le_of_lt ha_hi_pos)))
            (hR_nn _ _ (le_of_lt ha_hi_pos)))
          (mul_nonneg (pow_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt hlam_pos)) 3)
            (pow_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt hlam_pos)) 3))
      have hqR : (β w) ^ 3 ≤
          (b0_hi : ℝ) ^ 3 * vTrunc3 4 (a0 : ℝ) β 4 w *
            vTrunc3 4 (a0 : ℝ) β 4 (w + 27) * vTrunc3 4 (a0 : ℝ) β 4 (w + 54) := by
        have hcast : ((βQ w : ℝ)) ^ 3 ≤
            (b0_hi : ℝ) ^ 3 * ((vTrunc3Q 4 a0 βQ 4 w : ℚ) : ℝ) *
              ((vTrunc3Q 4 a0 βQ 4 (w + 27) : ℚ) : ℝ) *
              ((vTrunc3Q 4 a0 βQ 4 (w + 54) : ℚ) : ℝ) := by
          exact_mod_cast hcheck_dec w hdec
        simpa only [vTrunc3Q_cast_b34] using hcast
      have hpt : (b0_hi : ℝ) ^ 3 * vTrunc3 4 (a0 : ℝ) β 4 w *
            vTrunc3 4 (a0 : ℝ) β 4 (w + 27) * vTrunc3 4 (a0 : ℝ) β 4 (w + 54) ≤
          b_hi ^ 3 * vTrunc3 4 a_hi β 4 w * vTrunc3 4 a_hi β 4 (w + 27) *
            vTrunc3 4 a_hi β 4 (w + 54) := by
        have hv0 := vTrunc3_mono_a_b34 (L := 4) ha0_nnR ha0_le hβ_nn 4 w
        have hv1 := vTrunc3_mono_a_b34 (L := 4) ha0_nnR ha0_le hβ_nn 4 (w + 27)
        have hv2 := vTrunc3_mono_a_b34 (L := 4) ha0_nnR ha0_le hβ_nn 4 (w + 54)
        have hb3 : (b0_hi : ℝ) ^ 3 ≤ b_hi ^ 3 := pow_le_pow_left₀ hb0_hi_nnR hb0_hi_le 3
        have hn0 := vTrunc3_nonneg_b34 (L := 4) ha0_nnR hβ_nn 4 w
        have hn1 := vTrunc3_nonneg_b34 (L := 4) ha0_nnR hβ_nn 4 (w + 27)
        have hn2 := vTrunc3_nonneg_b34 (L := 4) ha0_nnR hβ_nn 4 (w + 54)
        have hb_nn : 0 ≤ b_hi ^ 3 := pow_nonneg (le_trans hb0_hi_nnR hb0_hi_le) 3
        have hn0' := vTrunc3_nonneg_b34 (L := 4) (le_of_lt ha_hi_pos) hβ_nn 4 w
        have hn1' := vTrunc3_nonneg_b34 (L := 4) (le_of_lt ha_hi_pos) hβ_nn 4 (w + 27)
        exact mul_le_mul
          (mul_le_mul (mul_le_mul hb3 hv0 hn0 hb_nn) hv1 hn1 (mul_nonneg hb_nn hn0'))
          hv2 hn2 (mul_nonneg (mul_nonneg hb_nn hn0') hn1')
      have hres := le_trans hqR (le_trans hpt hmon)
      simpa only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using hres
    · -- Triples {17, 26}: liftDist3 = 0, actGap3 = 4 on all 3 members! Split c0*c1*c2 + a^4 * Q(a)!
      have h0_4 : liftDist3 4 w = 0 ∧ actGap3 w = 4 := by fin_cases hspl <;> decide
      have h1_4 : liftDist3 4 (w + 27) = 0 ∧ actGap3 (w + 27) = 4 := by fin_cases hspl <;> decide
      have h2_4 : liftDist3 4 (w + 54) = 0 ∧ actGap3 (w + 54) = 4 := by fin_cases hspl <;> decide
      set c0 := β (targetFiber3 4 w)
      set c1 := β (targetFiber3 4 (w + 27))
      set c2 := β (targetFiber3 4 (w + 54))
      let t0 : ℝ → ℝ := fun a => vTrunc3 4 a β 3 (nextAct3 4 w)
      let t1 : ℝ → ℝ := fun a => vTrunc3 4 a β 3 (nextAct3 4 (w + 27))
      let t2 : ℝ → ℝ := fun a => vTrunc3 4 a β 3 (nextAct3 4 (w + 54))
      have hv_split : ∀ a : ℝ,
          vTrunc3 4 a β 4 w = c0 + a ^ 4 * t0 a ∧
          vTrunc3 4 a β 4 (w + 27) = c1 + a ^ 4 * t1 a ∧
          vTrunc3 4 a β 4 (w + 54) = c2 + a ^ 4 * t2 a := by
        intro a
        refine ⟨?_, ?_, ?_⟩
        · unfold vTrunc3; rw [h0_4.1, h0_4.2, pow_zero, one_mul]
        · unfold vTrunc3; rw [h1_4.1, h1_4.2, pow_zero, one_mul]
        · unfold vTrunc3; rw [h2_4.1, h2_4.2, pow_zero, one_mul]
      let Q : ℝ → ℝ := fun a =>
        c0 * c1 * t2 a + c0 * c2 * t1 a + c1 * c2 * t0 a +
          a ^ 4 * (c0 * t1 a * t2 a + c1 * t0 a * t2 a + c2 * t0 a * t1 a) +
          a ^ 8 * (t0 a * t1 a * t2 a)
      have hprod_Q : ∀ a : ℝ,
          vTrunc3 4 a β 4 w * vTrunc3 4 a β 4 (w + 27) * vTrunc3 4 a β 4 (w + 54) =
            c0 * c1 * c2 + a ^ 4 * Q a := by
        intro a
        obtain ⟨s0, s1, s2⟩ := hv_split a
        rw [s0, s1, s2]; dsimp only [Q]; ring
      have hc0_nn : 0 ≤ c0 := hβ_nn _
      have hc1_nn : 0 ≤ c1 := hβ_nn _
      have hc2_nn : 0 ≤ c2 := hβ_nn _
      have ht_nn : ∀ a, 0 ≤ a → 0 ≤ t0 a ∧ 0 ≤ t1 a ∧ 0 ≤ t2 a := fun a ha =>
        ⟨vTrunc3_nonneg_b34 ha hβ_nn 3 _, vTrunc3_nonneg_b34 ha hβ_nn 3 _,
         vTrunc3_nonneg_b34 ha hβ_nn 3 _⟩
      have hQ_nn : ∀ a, 0 ≤ a → 0 ≤ Q a := by
        intro a ha
        obtain ⟨h0n, h1n, h2n⟩ := ht_nn a ha
        dsimp only [Q]; positivity
      have hQ_mono : ∀ {a1 a2 : ℝ}, 0 ≤ a1 → a1 ≤ a2 → Q a1 ≤ Q a2 := by
        intro a1 a2 ha1 ha12
        have ha2 : 0 ≤ a2 := le_trans ha1 ha12
        obtain ⟨n0, n1, n2⟩ := ht_nn a1 ha1
        obtain ⟨n0', n1', n2'⟩ := ht_nn a2 ha2
        have m0 : t0 a1 ≤ t0 a2 := vTrunc3_mono_a_b34 ha1 ha12 hβ_nn 3 _
        have m1 : t1 a1 ≤ t1 a2 := vTrunc3_mono_a_b34 ha1 ha12 hβ_nn 3 _
        have m2 : t2 a1 ≤ t2 a2 := vTrunc3_mono_a_b34 ha1 ha12 hβ_nn 3 _
        have mp4 : a1 ^ 4 ≤ a2 ^ 4 := pow_le_pow_left₀ ha1 ha12 4
        have mp8 : a1 ^ 8 ≤ a2 ^ 8 := pow_le_pow_left₀ ha1 ha12 8
        have hp01 : t0 a1 * t1 a1 ≤ t0 a2 * t1 a2 := mul_le_mul m0 m1 n1 n0'
        have hp02 : t0 a1 * t2 a1 ≤ t0 a2 * t2 a2 := mul_le_mul m0 m2 n2 n0'
        have hp12 : t1 a1 * t2 a1 ≤ t1 a2 * t2 a2 := mul_le_mul m1 m2 n2 n1'
        have hp012 : t0 a1 * t1 a1 * t2 a1 ≤ t0 a2 * t1 a2 * t2 a2 :=
          mul_le_mul hp01 m2 n2 (mul_nonneg n0' n1')
        have hmid : c0 * t1 a1 * t2 a1 + c1 * t0 a1 * t2 a1 + c2 * t0 a1 * t1 a1 ≤
            c0 * t1 a2 * t2 a2 + c1 * t0 a2 * t2 a2 + c2 * t0 a2 * t1 a2 := by
          have g0 : c0 * (t1 a1 * t2 a1) ≤ c0 * (t1 a2 * t2 a2) := mul_le_mul_of_nonneg_left hp12 hc0_nn
          have g1 : c1 * (t0 a1 * t2 a1) ≤ c1 * (t0 a2 * t2 a2) := mul_le_mul_of_nonneg_left hp02 hc1_nn
          have g2 : c2 * (t0 a1 * t1 a1) ≤ c2 * (t0 a2 * t1 a2) := mul_le_mul_of_nonneg_left hp01 hc2_nn
          linarith only [g0, g1, g2]
        have hterm1 : c0 * c1 * t2 a1 ≤ c0 * c1 * t2 a2 :=
          mul_le_mul_of_nonneg_left m2 (mul_nonneg hc0_nn hc1_nn)
        have hterm2 : c0 * c2 * t1 a1 ≤ c0 * c2 * t1 a2 :=
          mul_le_mul_of_nonneg_left m1 (mul_nonneg hc0_nn hc2_nn)
        have hterm3 : c1 * c2 * t0 a1 ≤ c1 * c2 * t0 a2 :=
          mul_le_mul_of_nonneg_left m0 (mul_nonneg hc1_nn hc2_nn)
        have hterm4 : a1 ^ 4 * (c0 * t1 a1 * t2 a1 + c1 * t0 a1 * t2 a1 + c2 * t0 a1 * t1 a1) ≤
            a2 ^ 4 * (c0 * t1 a2 * t2 a2 + c1 * t0 a2 * t2 a2 + c2 * t0 a2 * t1 a2) :=
          mul_le_mul mp4 hmid (by positivity) (pow_nonneg ha2 4)
        have hterm5 : a1 ^ 8 * (t0 a1 * t1 a1 * t2 a1) ≤ a2 ^ 8 * (t0 a2 * t1 a2 * t2 a2) :=
          mul_le_mul mp8 hp012 (by positivity) (pow_nonneg ha2 8)
        dsimp only [Q]
        linarith only [hterm1, hterm2, hterm3, hterm4, hterm5]
      have htermA : (b0_lo : ℝ) ^ 3 * (c0 * c1 * c2) ≤ b_g ^ 3 * (c0 * c1 * c2) := by
        have hb3 : (b0_lo : ℝ) ^ 3 ≤ b_g ^ 3 :=
          pow_le_pow_left₀ hb0_lo_nnR (le_trans hb0_lo_le hb_lo_le_g) 3
        exact mul_le_mul_of_nonneg_right hb3 (by positivity)
      have htermB : (b0_hi : ℝ) ^ 3 * ((a0 : ℝ) ^ 4 * Q (a0 : ℝ)) ≤ b_g ^ 3 * (a_g ^ 4 * Q a_g) := by
        have h1 : (b0_hi : ℝ) ^ 3 * ((a0 : ℝ) ^ 4 * Q (a0 : ℝ)) ≤
            b_hi ^ 3 * (a_hi ^ 4 * Q a_hi) :=
          mul_le_mul (pow_le_pow_left₀ hb0_hi_nnR hb0_hi_le 3)
            (mul_le_mul (pow_le_pow_left₀ ha0_nnR ha0_le 4) (hQ_mono ha0_nnR ha0_le)
              (hQ_nn _ ha0_nnR) (pow_nonneg (le_of_lt ha_hi_pos) 4))
            (mul_nonneg (pow_nonneg ha0_nnR 4) (hQ_nn _ ha0_nnR))
            (pow_nonneg (le_trans hb0_hi_nnR hb0_hi_le) 3)
        have h2 : (b_hi ^ 3 * a_hi ^ 4) * Q a_hi ≤ (b_g ^ 3 * a_g ^ 4) * Q a_g :=
          mul_le_mul (b3_a_pow_anti_b34 hlam_pos hhi (e := 4) (by decide))
            (hQ_mono (le_of_lt ha_hi_pos) ha_hi_le_g)
            (hQ_nn _ (le_of_lt ha_hi_pos))
            (mul_nonneg (pow_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt hlam_pos)) 3)
              (pow_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt hlam_pos)) 4))
        linarith only [h1, h2]
      have hqR : (β w) ^ 3 ≤
          (b0_lo : ℝ) ^ 3 * (c0 * c1 * c2) +
            (b0_hi : ℝ) ^ 3 * (vTrunc3 4 (a0 : ℝ) β 4 w * vTrunc3 4 (a0 : ℝ) β 4 (w + 27) *
              vTrunc3 4 (a0 : ℝ) β 4 (w + 54) - c0 * c1 * c2) := by
        have hcast : ((βQ w : ℝ)) ^ 3 ≤
            (b0_lo : ℝ) ^ 3 * ((βQ (targetFiber3 4 w) : ℝ) * (βQ (targetFiber3 4 (w + 27)) : ℝ) *
              (βQ (targetFiber3 4 (w + 54)) : ℝ)) +
            (b0_hi : ℝ) ^ 3 * (((vTrunc3Q 4 a0 βQ 4 w : ℚ) : ℝ) *
              ((vTrunc3Q 4 a0 βQ 4 (w + 27) : ℚ) : ℝ) *
              ((vTrunc3Q 4 a0 βQ 4 (w + 54) : ℚ) : ℝ) -
              ((βQ (targetFiber3 4 w) : ℝ) * (βQ (targetFiber3 4 (w + 27)) : ℝ) *
                (βQ (targetFiber3 4 (w + 54)) : ℝ))) := by
          exact_mod_cast hcheck_split w hspl
        simpa only [vTrunc3Q_cast_b34] using hcast
      have hsub_eq : vTrunc3 4 (a0 : ℝ) β 4 w * vTrunc3 4 (a0 : ℝ) β 4 (w + 27) *
            vTrunc3 4 (a0 : ℝ) β 4 (w + 54) - c0 * c1 * c2 = (a0 : ℝ) ^ 4 * Q (a0 : ℝ) := by
        rw [hprod_Q (a0 : ℝ)]; ring
      rw [hsub_eq] at hqR
      have hfinal : (β w) ^ 3 ≤ b_g ^ 3 * (c0 * c1 * c2 + a_g ^ 4 * Q a_g) := by
        linarith only [hqR, htermA, htermB]
      rw [← hprod_Q a_g] at hfinal
      have hfinal' : (β w) ^ 3 ≤
          b_g ^ 3 * vTrunc3 4 a_g β 4 w * vTrunc3 4 a_g β 4 (w + 27) *
            vTrunc3 4 a_g β 4 (w + 54) := by
        linarith only [hfinal]
      simpa only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul] using hfinal'

private def beta4_int1_b34 (w : ℕ) : ℚ :=
  if w = 2 then 1
  else if w = 11 then 3 / 4
  else if w = 20 then 38 / 25
  else if w = 8 then 3 / 5
  else if w = 17 then 77 / 50
  else 169 / 100

private def beta4_int2_b34 (w : ℕ) : ℚ :=
  if w = 2 then 1
  else if w = 11 then 3 / 4
  else if w = 20 then 77 / 50
  else if w = 8 then 3 / 5
  else if w = 17 then 157 / 100
  else 173 / 100

private lemma L4_int1_cert_b34 (γ : ℝ) (hlo : (41 : ℝ) / 50 ≤ γ) (hhi : γ ≤ (17 : ℝ) / 20) :
    ∃ z : ℕ → ℝ, (∀ u ∈ U3 4, 0 < z u) ∧
      ∀ u ∈ U3 4, (1001 / 1000 : ℝ) * z u ≤ bellmanOp 4 γ geomMean3 z u := by
  have hlam_pos : (0 : ℝ) < 1001 / 1000 := by norm_num
  have ha0 : ((277 / 500 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-((17 : ℝ) / 20)) / (1001 / 1000 : ℝ) := by
    have hp : (((277 / 500 : ℚ) : ℝ) * (1001 / 1000 : ℝ)) ^ 20 * (2 : ℝ) ^ 17 ≤ 1 := by norm_num
    simpa using rat_le_two_neg_rpow_div_b34 (p := 17) (q := 20) (by norm_num) hlam_pos (by decide) hp
  have hb0_lo : ((1393 / 1000 : ℚ) : ℝ) ≤ ((3 : ℝ) / 2) ^ ((41 : ℝ) / 50) / (1001 / 1000 : ℝ) := by
    have hp : (((1393 / 1000 : ℚ) : ℝ) * (1001 / 1000 : ℝ)) ^ 50 * (2 : ℝ) ^ 41 ≤ (3 : ℝ) ^ 41 := by norm_num
    simpa using rat_le_div_rpow_div_b34 (num := 3) (den := 2) (p := 41) (q := 50)
      (by decide) (by decide) (by norm_num) hlam_pos (by decide) hp
  have hb0_hi : ((141 / 100 : ℚ) : ℝ) ≤ ((3 : ℝ) / 2) ^ ((17 : ℝ) / 20) / (1001 / 1000 : ℝ) := by
    have hp : (((141 / 100 : ℚ) : ℝ) * (1001 / 1000 : ℝ)) ^ 20 * (2 : ℝ) ^ 17 ≤ (3 : ℝ) ^ 17 := by norm_num
    simpa using rat_le_div_rpow_div_b34 (num := 3) (den := 2) (p := 17) (q := 20)
      (by decide) (by decide) (by norm_num) hlam_pos (by decide) hp
  have hβ_pos : ∀ w, (0 : ℚ) < beta4_int1_b34 w := by
    intro w; unfold beta4_int1_b34; split_ifs <;> norm_num
  have hdec : ∀ w ∈ ({2, 11, 20, 8} : Finset ℕ),
      (beta4_int1_b34 w) ^ 3 ≤
        (141 / 100 : ℚ) ^ 3 * vTrunc3Q 4 (277 / 500) beta4_int1_b34 4 w *
          vTrunc3Q 4 (277 / 500) beta4_int1_b34 4 (w + 27) *
          vTrunc3Q 4 (277 / 500) beta4_int1_b34 4 (w + 54) := by
    intro w hw; fin_cases hw <;>
      norm_num [beta4_int1_b34, vTrunc3Q, liftDist3, targetFiber3, actGap3, nextAct3, hitLift3,
        oddLift3, oddBase3, dblDist3, dbl3]
  have hspl : ∀ w ∈ ({17, 26} : Finset ℕ),
      let c0 := beta4_int1_b34 (targetFiber3 4 w)
      let c1 := beta4_int1_b34 (targetFiber3 4 (w + 27))
      let c2 := beta4_int1_b34 (targetFiber3 4 (w + 54))
      let cprod := c0 * c1 * c2
      let vprod := vTrunc3Q 4 (277 / 500) beta4_int1_b34 4 w *
        vTrunc3Q 4 (277 / 500) beta4_int1_b34 4 (w + 27) *
        vTrunc3Q 4 (277 / 500) beta4_int1_b34 4 (w + 54)
      (beta4_int1_b34 w) ^ 3 ≤ (1393 / 1000 : ℚ) ^ 3 * cprod + (141 / 100 : ℚ) ^ 3 * (vprod - cprod) := by
    intro w hw; fin_cases hw <;>
      norm_num [beta4_int1_b34, vTrunc3Q, liftDist3, targetFiber3, actGap3, nextAct3, hitLift3,
        oddLift3, oddBase3, dblDist3, dbl3]
  exact ⟨_, L4_interval_engine_b34 hlo hhi (by norm_num) (by norm_num) (by norm_num)
    ha0 hb0_lo hb0_hi beta4_int1_b34 hβ_pos hdec hspl⟩

private lemma L4_int2_cert_b34 (γ : ℝ) (hlo : (17 : ℝ) / 20 ≤ γ) (hhi : γ ≤ (43 : ℝ) / 50) :
    ∃ z : ℕ → ℝ, (∀ u ∈ U3 4, 0 < z u) ∧
      ∀ u ∈ U3 4, (1001 / 1000 : ℝ) * z u ≤ bellmanOp 4 γ geomMean3 z u := by
  have hlam_pos : (0 : ℝ) < 1001 / 1000 := by norm_num
  have ha0 : ((11 / 20 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-((43 : ℝ) / 50)) / (1001 / 1000 : ℝ) := by
    have hp : (((11 / 20 : ℚ) : ℝ) * (1001 / 1000 : ℝ)) ^ 50 * (2 : ℝ) ^ 43 ≤ 1 := by norm_num
    simpa using rat_le_two_neg_rpow_div_b34 (p := 43) (q := 50) (by norm_num) hlam_pos (by decide) hp
  have hb0_lo : ((141 / 100 : ℚ) : ℝ) ≤ ((3 : ℝ) / 2) ^ ((17 : ℝ) / 20) / (1001 / 1000 : ℝ) := by
    have hp : (((141 / 100 : ℚ) : ℝ) * (1001 / 1000 : ℝ)) ^ 20 * (2 : ℝ) ^ 17 ≤ (3 : ℝ) ^ 17 := by norm_num
    simpa using rat_le_div_rpow_div_b34 (num := 3) (den := 2) (p := 17) (q := 20)
      (by decide) (by decide) (by norm_num) hlam_pos (by decide) hp
  have hb0_hi : ((283 / 200 : ℚ) : ℝ) ≤ ((3 : ℝ) / 2) ^ ((43 : ℝ) / 50) / (1001 / 1000 : ℝ) := by
    have hp : (((283 / 200 : ℚ) : ℝ) * (1001 / 1000 : ℝ)) ^ 50 * (2 : ℝ) ^ 43 ≤ (3 : ℝ) ^ 43 := by norm_num
    simpa using rat_le_div_rpow_div_b34 (num := 3) (den := 2) (p := 43) (q := 50)
      (by decide) (by decide) (by norm_num) hlam_pos (by decide) hp
  have hβ_pos : ∀ w, (0 : ℚ) < beta4_int2_b34 w := by
    intro w; unfold beta4_int2_b34; split_ifs <;> norm_num
  have hdec : ∀ w ∈ ({2, 11, 20, 8} : Finset ℕ),
      (beta4_int2_b34 w) ^ 3 ≤
        (283 / 200 : ℚ) ^ 3 * vTrunc3Q 4 (11 / 20) beta4_int2_b34 4 w *
          vTrunc3Q 4 (11 / 20) beta4_int2_b34 4 (w + 27) *
          vTrunc3Q 4 (11 / 20) beta4_int2_b34 4 (w + 54) := by
    intro w hw; fin_cases hw <;>
      norm_num [beta4_int2_b34, vTrunc3Q, liftDist3, targetFiber3, actGap3, nextAct3, hitLift3,
        oddLift3, oddBase3, dblDist3, dbl3]
  have hspl : ∀ w ∈ ({17, 26} : Finset ℕ),
      let c0 := beta4_int2_b34 (targetFiber3 4 w)
      let c1 := beta4_int2_b34 (targetFiber3 4 (w + 27))
      let c2 := beta4_int2_b34 (targetFiber3 4 (w + 54))
      let cprod := c0 * c1 * c2
      let vprod := vTrunc3Q 4 (11 / 20) beta4_int2_b34 4 w *
        vTrunc3Q 4 (11 / 20) beta4_int2_b34 4 (w + 27) *
        vTrunc3Q 4 (11 / 20) beta4_int2_b34 4 (w + 54)
      (beta4_int2_b34 w) ^ 3 ≤ (141 / 100 : ℚ) ^ 3 * cprod + (283 / 200 : ℚ) ^ 3 * (vprod - cprod) := by
    intro w hw; fin_cases hw <;>
      norm_num [beta4_int2_b34, vTrunc3Q, liftDist3, targetFiber3, actGap3, nextAct3, hitLift3,
        oddLift3, oddBase3, dblDist3, dbl3]
  exact ⟨_, L4_interval_engine_b34 hlo hhi (by norm_num) (by norm_num) (by norm_num)
    ha0 hb0_lo hb0_hi beta4_int2_b34 hβ_pos hdec hspl⟩

/-- **Theorem 1 (Universal Active-Orbit Doubling-Distance Collapse & Unconditional Zero-Table
Continuous-Ray `3x + 1` Blowup SHATTERING Krasikov–Lagarias `0.84` TO `∀ γ ≤ 43/50 = 0.86`!)**:
1. **Universal `∀ L ≥ 3` Active-Orbit Doubling-Distance Collapse**: all three odd lifts
   `oddLift3 L u r` (`r = 0, 1, 2`) of every `u ∈ Act_3(L)` share the exact same doubling distance
   `liftDist3 L u` and land on a permutation of `{w, w + 3^(L-1), w + 2 * 3^(L-1)}` (`w = targetFiber3 L u`);
2. **Universal `∀ L ≥ 3, K ≥ 1` Truncated Telescoping Super-Eigenvalue Engine** with literal equality
   on every inactive state and unconditional `kappaQ k q p → +∞` bridge;
3. **Unconditional Zero-Table Continuous-Ray `L = 3` (`∀ γ ≤ 41/50`) & `L = 4` (`∀ γ ∈ [41/50, 43/50]`)**
   geometric-mean Bellman super-eigenvalues with uniform `λ = 1001/1000`;
4. **UNCONDITIONAL CONTINUOUS-RAY EXPONENTIAL `L^q` BLOWUP SHATTERING KL `0.84` TO `∀ γ ≤ 43/50` (`0.86`)**:
   across the entire unbounded ray `(-∞, 43/50]` (ZERO finite tables, ZERO `π_B`, ZERO `φ`, ZERO calculus!). -/
theorem unconditional_zero_table_continuous_ray_eighty_six_shattering_kl84 :
    (∀ (L u : ℕ), 3 ≤ L → u ∈ Act3 L →
      (∀ r < 3, dblDist3 (oddLift3 L u r) = liftDist3 L u) ∧
      (∀ r < 3, hitLift3 L u r ∈ Act3 L) ∧
      (targetFiber3 L u < 3 ^ (L - 1) ∧ (targetFiber3 L u % 9 = 2 ∨ targetFiber3 L u % 9 = 8)) ∧
      (∀ f : ℕ → ℝ,
        f (hitLift3 L u 0) * f (hitLift3 L u 1) * f (hitLift3 L u 2) =
          f (targetFiber3 L u) * f (targetFiber3 L u + 3 ^ (L - 1)) *
            f (targetFiber3 L u + 2 * 3 ^ (L - 1)))) ∧
    (∀ (L K : ℕ) (γ lam : ℝ) (β : ℕ → ℝ),
      3 ≤ L → 1 ≤ K → 1 < lam → (∀ w, 0 ≤ β w) →
      (∀ w, w < 3 ^ (L - 1) → (w % 9 = 2 ∨ w % 9 = 8) → 0 < β w) →
      (∀ w, w < 3 ^ (L - 1) → (w % 9 = 2 ∨ w % 9 = 8) →
        (β w) ^ 3 ≤
          (((3 : ℝ) / 2) ^ γ / lam) ^ 3 *
            vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β K w *
            vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 3 ^ (L - 1)) *
            vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 2 * 3 ^ (L - 1))) →
      ∃ z : ℕ → ℝ, (∀ u ∈ U3 L, 0 < z u) ∧
        (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → bellmanOp L γ geomMean3 z u = lam * z u) ∧
        (∀ u ∈ U3 L, lam * z u ≤ bellmanOp L γ geomMean3 z u)) ∧
    ((∀ γ : ℝ, γ ≤ 41 / 50 →
        ∃ z : ℕ → ℝ, (∀ u ∈ U3 3, 0 < z u) ∧
          ∀ u ∈ U3 3, (1001 / 1000 : ℝ) * z u ≤ bellmanOp 3 γ geomMean3 z u) ∧
      (∀ γ : ℝ, 41 / 50 ≤ γ → γ ≤ 43 / 50 →
        ∃ z : ℕ → ℝ, (∀ u ∈ U3 4, 0 < z u) ∧
          ∀ u ∈ U3 4, (1001 / 1000 : ℝ) * z u ≤ bellmanOp 4 γ geomMean3 z u)) ∧
    (∀ γ : ℝ, γ ≤ 43 / 50 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 4 ∧
        ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          (∀ k : ℕ, L ≤ k →
            (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
          (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) := by
  have hL3 : ∀ γ : ℝ, γ ≤ 41 / 50 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U3 3, 0 < z u) ∧
        ∀ u ∈ U3 3, (1001 / 1000 : ℝ) * z u ≤ bellmanOp 3 γ geomMean3 z u :=
    fun γ hγ => ⟨_, L3_continuous_ray_cert_b34 γ hγ⟩
  have hL4 : ∀ γ : ℝ, 41 / 50 ≤ γ → γ ≤ 43 / 50 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U3 4, 0 < z u) ∧
        ∀ u ∈ U3 4, (1001 / 1000 : ℝ) * z u ≤ bellmanOp 4 γ geomMean3 z u := by
    intro γ hlo hhi
    by_cases hmid : γ ≤ 17 / 20
    · exact L4_int1_cert_b34 γ hlo hmid
    · exact L4_int2_cert_b34 γ (le_of_not_ge hmid) hhi
  refine ⟨fun L u hL hu => universal_active_orbit_collapse_b34 hL hu,
    fun L K γ lam β hL hK hlam hnn hpos htrip =>
      ⟨_, universal_vTrunc3_bellman_engine_b34 hL hK γ lam hlam β hnn hpos htrip⟩,
    ⟨hL3, hL4⟩, ?_⟩
  intro γ hγ
  by_cases h41 : γ ≤ 41 / 50
  · obtain ⟨z, hz, hcert⟩ := hL3 γ h41
    exact ⟨3, by decide, by decide,
      geomMean3_super_eig_to_kappaQ_b34 (L := 3) (by decide) (by norm_num) hz hcert⟩
  · obtain ⟨z, hz, hcert⟩ := hL4 γ (le_of_not_ge h41) hγ
    exact ⟨4, by decide, by decide,
      geomMean3_super_eig_to_kappaQ_b34 (L := 4) (by decide) (by norm_num) hz hcert⟩

/-! ============================================================================================
    §2. Continuous-Ray `5x + 1` Super-Eigenvalue (`∀ γ ≤ 8/17`), Universal Odd-`q` `L^∞`
    Criticality & `u = 3^L - 1` Blowup, & Universal All-`L` `P_B` `mod 9` Jump-Rate Identity
    ============================================================================================ -/

private def u5Act_b34 (a : ℝ) (u : ℕ) : ℝ :=
  let u3 := a ^ 3 + a ^ 5 + a ^ 10 + a ^ 16
  let u8 := 1 + a ^ 4 * u3
  let u18 := a ^ 2 + a ^ 8 * u8
  let u23 := a + a ^ 4 * u18
  if u = 3 then u3 else if u = 8 then u8 else if u = 18 then u18 else u23

private def z5_b34 (a : ℝ) (u : ℕ) : ℝ :=
  a ^ dblDist5_2 u * u5Act_b34 a ((dbl5 2)^[dblDist5_2 u] u)

private lemma mem_U5_two_iff_b34 {u : ℕ} : u ∈ U5 2 ↔ u < 25 ∧ u % 5 ≠ 0 := by
  unfold U5; simp [Finset.mem_filter, Finset.mem_range]

private lemma dblDist5_2_step_b34 {u : ℕ} (hlt : u < 25) (h5 : u % 5 ≠ 0)
    (hinact : ¬ (u % 5 = 3 ∧ u % 25 ≠ 13)) :
    dblDist5_2 u = dblDist5_2 (dbl5 2 u) + 1 := by
  interval_cases u <;> simp_all [dblDist5_2, findAct5_2, dbl5]

private lemma z5_eval_b34 {a : ℝ} {u d w : ℕ}
    (hd : dblDist5_2 u = d) (hw : (dbl5 2)^[d] u = w) :
    z5_b34 a u = a ^ d * u5Act_b34 a w := by
  unfold z5_b34; rw [hd, hw]

private lemma five_x_plus_one_core_prod_b34 (γ : ℝ) (hγ : γ ≤ (8 : ℝ) / 17) :
    let lam : ℝ := 1001 / 1000
    let a : ℝ := (2 : ℝ) ^ (-γ) / lam
    let b : ℝ := ((5 : ℝ) / 2) ^ γ / lam
    let u3 := a ^ 3 + a ^ 5 + a ^ 10 + a ^ 16
    let u8 := 1 + a ^ 4 * u3
    let u18 := a ^ 2 + a ^ 8 * u8
    let u23 := a + a ^ 4 * u18
    (1 : ℝ) ≤ b * (a ^ 4 * u3 * u8 ^ 2 * u18 * u23) ^ ((1 : ℝ) / 5) := by
  set lam : ℝ := 1001 / 1000
  have hlam_pos : (0 : ℝ) < lam := by norm_num [lam]
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((5 : ℝ) / 2) ^ γ / lam
  have ha_pos : 0 < a := div_pos (Real.rpow_pos_of_pos (by norm_num) (-γ)) hlam_pos
  have hb_pos : 0 < b := div_pos (Real.rpow_pos_of_pos (by norm_num) γ) hlam_pos
  set g0 : ℝ := (8 : ℝ) / 17
  set a_g0 : ℝ := (2 : ℝ) ^ (-g0) / lam
  set b_g0 : ℝ := ((5 : ℝ) / 2) ^ g0 / lam
  have ha_g0_pos : 0 < a_g0 := div_pos (Real.rpow_pos_of_pos (by norm_num) (-g0)) hlam_pos
  have ha_g0_le : a_g0 ≤ a :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ])) (le_of_lt hlam_pos)
  have ha0_le : ((18 / 25 : ℚ) : ℝ) ≤ a_g0 := by
    have hp : (((18 / 25 : ℚ) : ℝ) * lam) ^ 17 * (2 : ℝ) ^ 8 ≤ 1 := by dsimp only [lam]; norm_num
    simpa [g0, a_g0] using rat_le_two_neg_rpow_div_b34 (p := 8) (q := 17)
      (by norm_num) hlam_pos (by decide) hp
  have hb0_le : ((1537 / 1000 : ℚ) : ℝ) ≤ b_g0 := by
    have hp : (((1537 / 1000 : ℚ) : ℝ) * lam) ^ 17 * (2 : ℝ) ^ 8 ≤ (5 : ℝ) ^ 8 := by
      dsimp only [lam]; norm_num
    simpa [g0, b_g0] using rat_le_div_rpow_div_b34 (num := 5) (den := 2) (p := 8) (q := 17)
      (by decide) (by decide) (by norm_num) hlam_pos (by decide) hp
  let u3f : ℝ → ℝ := fun x => x ^ 3 + x ^ 5 + x ^ 10 + x ^ 16
  let u8f : ℝ → ℝ := fun x => 1 + x ^ 4 * u3f x
  let u18f : ℝ → ℝ := fun x => x ^ 2 + x ^ 8 * u8f x
  let u23f : ℝ → ℝ := fun x => x + x ^ 4 * u18f x
  let r3f : ℝ → ℝ := fun x => 1 + x ^ 2 + x ^ 7 + x ^ 13
  let r18f : ℝ → ℝ := fun x => 1 + x ^ 6 * u8f x
  let r23f : ℝ → ℝ := fun x => 1 + x ^ 3 * u18f x
  have hfac_prod : ∀ x : ℝ,
      x ^ 4 * u3f x * (u8f x) ^ 2 * u18f x * u23f x =
        x ^ 10 * (r3f x * (u8f x) ^ 2 * r18f x * r23f x) := by
    intro x; dsimp only [u3f, u8f, u18f, u23f, r3f, r18f, r23f]; ring
  have hb5a10_anti : b_g0 ^ 5 * a_g0 ^ 10 ≤ b ^ 5 * a ^ 10 := by
    have hident : ∀ t : ℝ,
        (((5 : ℝ) / 2) ^ t / lam) ^ 5 * ((2 : ℝ) ^ (-t) / lam) ^ 10 =
          (lam ^ 15)⁻¹ * ((3125 : ℝ) / 32768) ^ t := by
      intro t
      have h2ne : (2 : ℝ) ^ t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) t)
      have h5pos : (0 : ℝ) < (5 : ℝ) := by norm_num
      have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
      have hbase : ((3125 : ℝ) / 32768) ^ t = ((5 : ℝ) ^ t) ^ 5 / ((2 : ℝ) ^ t) ^ 15 := by
        have h3125 : (3125 : ℝ) = (5 : ℝ) ^ (5 : ℕ) := by norm_num
        have h32768 : (32768 : ℝ) = (2 : ℝ) ^ (15 : ℕ) := by norm_num
        rw [Real.div_rpow (by positivity) (by positivity), h3125, h32768,
          ← Real.rpow_natCast (5 : ℝ) 5, ← Real.rpow_mul (le_of_lt h5pos),
          mul_comm ((5 : ℕ) : ℝ) t, Real.rpow_mul (le_of_lt h5pos), Real.rpow_natCast,
          ← Real.rpow_natCast (2 : ℝ) 15, ← Real.rpow_mul (le_of_lt h2pos),
          mul_comm ((15 : ℕ) : ℝ) t, Real.rpow_mul (le_of_lt h2pos), Real.rpow_natCast]
      rw [hbase, Real.div_rpow (le_of_lt h5pos) (le_of_lt h2pos), Real.rpow_neg (le_of_lt h2pos)]
      field_simp [h2ne, hlam_ne]
    rw [hident g0, hident γ]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hγ) (by positivity)
  have hR_mono : ∀ {x1 x2 : ℝ}, 0 ≤ x1 → x1 ≤ x2 →
      r3f x1 * (u8f x1) ^ 2 * r18f x1 * r23f x1 ≤ r3f x2 * (u8f x2) ^ 2 * r18f x2 * r23f x2 := by
    intro x1 x2 hx1 hx12
    have hx2 : 0 ≤ x2 := le_trans hx1 hx12
    have hp : ∀ n : ℕ, x1 ^ n ≤ x2 ^ n := fun n => pow_le_pow_left₀ hx1 hx12 n
    have h1 : r3f x1 ≤ r3f x2 := by dsimp only [r3f]; linarith only [hp 2, hp 7, hp 13]
    have hu3 : u3f x1 ≤ u3f x2 := by dsimp only [u3f]; linarith only [hp 3, hp 5, hp 10, hp 16]
    have hu3_nn : 0 ≤ u3f x1 := by dsimp only [u3f]; positivity
    have hu8 : u8f x1 ≤ u8f x2 := by
      dsimp only [u8f]
      have hm := mul_le_mul (hp 4) hu3 hu3_nn (pow_nonneg hx2 4)
      linarith only [hm]
    have hu8_nn : 0 ≤ u8f x1 := by dsimp only [u8f]; positivity
    have hu18 : u18f x1 ≤ u18f x2 := by
      dsimp only [u18f]
      have hm := mul_le_mul (hp 8) hu8 hu8_nn (pow_nonneg hx2 8)
      linarith only [hp 2, hm]
    have hu18_nn : 0 ≤ u18f x1 := by dsimp only [u18f]; positivity
    have hr18 : r18f x1 ≤ r18f x2 := by
      dsimp only [r18f]
      have hm := mul_le_mul (hp 6) hu8 hu8_nn (pow_nonneg hx2 6)
      linarith only [hm]
    have hr23 : r23f x1 ≤ r23f x2 := by
      dsimp only [r23f]
      have hm := mul_le_mul (hp 3) hu18 hu18_nn (pow_nonneg hx2 3)
      linarith only [hm]
    have hr3_nn : 0 ≤ r3f x1 := by dsimp only [r3f]; positivity
    have hr3_nn2 : 0 ≤ r3f x2 := le_trans hr3_nn h1
    have hr18_nn : 0 ≤ r18f x1 := by dsimp only [r18f]; positivity
    have hr18_nn2 : 0 ≤ r18f x2 := le_trans hr18_nn hr18
    have hr23_nn : 0 ≤ r23f x1 := by dsimp only [r23f]; positivity
    have hu8_sq : (u8f x1) ^ 2 ≤ (u8f x2) ^ 2 := pow_le_pow_left₀ hu8_nn hu8 2
    exact mul_le_mul
      (mul_le_mul (mul_le_mul h1 hu8_sq (sq_nonneg _) hr3_nn2) hr18 hr18_nn
        (mul_nonneg hr3_nn2 (sq_nonneg _)))
      hr23 hr23_nn
      (mul_nonneg (mul_nonneg hr3_nn2 (sq_nonneg _)) hr18_nn2)
  have hP_ge1 : (1 : ℝ) ≤ b ^ 5 * a ^ 4 * u3f a * (u8f a) ^ 2 * u18f a * u23f a := by
    have hq_num : (1 : ℝ) ≤
        ((1537 / 1000 : ℚ) : ℝ) ^ 5 * ((18 / 25 : ℚ) : ℝ) ^ 4 *
          u3f ((18 / 25 : ℚ) : ℝ) * (u8f ((18 / 25 : ℚ) : ℝ)) ^ 2 *
          u18f ((18 / 25 : ℚ) : ℝ) * u23f ((18 / 25 : ℚ) : ℝ) := by
      dsimp only [u3f, u8f, u18f, u23f]; norm_num
    have h1 : ((1537 / 1000 : ℚ) : ℝ) ^ 5 * ((18 / 25 : ℚ) : ℝ) ^ 4 *
          u3f ((18 / 25 : ℚ) : ℝ) * (u8f ((18 / 25 : ℚ) : ℝ)) ^ 2 *
          u18f ((18 / 25 : ℚ) : ℝ) * u23f ((18 / 25 : ℚ) : ℝ) ≤
        b_g0 ^ 5 * a_g0 ^ 4 * u3f a_g0 * (u8f a_g0) ^ 2 * u18f a_g0 * u23f a_g0 := by
      have hrew : ∀ (bb xx : ℝ),
          bb ^ 5 * xx ^ 4 * u3f xx * (u8f xx) ^ 2 * u18f xx * u23f xx =
            bb ^ 5 * xx ^ 10 * (r3f xx * (u8f xx) ^ 2 * r18f xx * r23f xx) := by
        intro bb xx; have := hfac_prod xx; linarith only [this]
      rw [hrew, hrew]
      have ha0_nn : (0 : ℝ) ≤ ((18 / 25 : ℚ) : ℝ) := by norm_num
      have hba : ((1537 / 1000 : ℚ) : ℝ) ^ 5 * ((18 / 25 : ℚ) : ℝ) ^ 10 ≤ b_g0 ^ 5 * a_g0 ^ 10 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) hb0_le 5)
          (pow_le_pow_left₀ ha0_nn ha0_le 10) (by positivity)
          (pow_nonneg (le_trans (by norm_num) hb0_le) 5)
      exact mul_le_mul hba (hR_mono ha0_nn ha0_le)
        (by dsimp only [r3f, u8f, u3f, r18f, r23f, u18f]; positivity)
        (mul_nonneg (pow_nonneg (le_trans (by norm_num) hb0_le) 5)
          (pow_nonneg (le_of_lt ha_g0_pos) 10))
    have h2 : b_g0 ^ 5 * a_g0 ^ 4 * u3f a_g0 * (u8f a_g0) ^ 2 * u18f a_g0 * u23f a_g0 ≤
        b ^ 5 * a ^ 4 * u3f a * (u8f a) ^ 2 * u18f a * u23f a := by
      have hrew : ∀ (bb xx : ℝ),
          bb ^ 5 * xx ^ 4 * u3f xx * (u8f xx) ^ 2 * u18f xx * u23f xx =
            (bb ^ 5 * xx ^ 10) * (r3f xx * (u8f xx) ^ 2 * r18f xx * r23f xx) := by
        intro bb xx; have := hfac_prod xx; linarith only [this]
      rw [hrew, hrew]
      exact mul_le_mul hb5a10_anti (hR_mono (le_of_lt ha_g0_pos) ha_g0_le)
        (by dsimp only [r3f, u8f, u3f, r18f, r23f, u18f]; positivity)
        (mul_nonneg (pow_nonneg (le_of_lt hb_pos) 5) (pow_nonneg (le_of_lt ha_pos) 10))
    exact le_trans hq_num (le_trans h1 h2)
  have hP_pos : 0 < a ^ 4 * u3f a * (u8f a) ^ 2 * u18f a * u23f a := by
    dsimp only [u3f, u8f, u18f, u23f]; positivity
  have hRHS_pos : 0 < b * (a ^ 4 * u3f a * (u8f a) ^ 2 * u18f a * u23f a) ^ ((1 : ℝ) / 5) :=
    mul_pos hb_pos (Real.rpow_pos_of_pos hP_pos _)
  have hpow5 : (1 : ℝ) ^ 5 ≤
      (b * (a ^ 4 * u3f a * (u8f a) ^ 2 * u18f a * u23f a) ^ ((1 : ℝ) / 5)) ^ 5 := by
    have hr5 : ((a ^ 4 * u3f a * (u8f a) ^ 2 * u18f a * u23f a) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) =
        a ^ 4 * u3f a * (u8f a) ^ 2 * u18f a * u23f a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hP_pos)]; norm_num
    rw [one_pow, mul_pow, hr5]
    linarith only [hP_ge1]
  by_contra hlt
  have hlt' : b * (a ^ 4 * u3f a * (u8f a) ^ 2 * u18f a * u23f a) ^ ((1 : ℝ) / 5) < 1 :=
    lt_of_not_ge hlt
  have hlt5 : (b * (a ^ 4 * u3f a * (u8f a) ^ 2 * u18f a * u23f a) ^ ((1 : ℝ) / 5)) ^ 5 < 1 ^ 5 :=
    pow_lt_pow_left₀ hlt' (le_of_lt hRHS_pos) (by decide)
  linarith only [hpow5, hlt5]

private lemma five_x_plus_one_active_step_b34 {a b : ℝ} (ha_pos : 0 < a)
    (hG_ge1 : (1 : ℝ) ≤ b * (a ^ 4 * (a ^ 3 + a ^ 5 + a ^ 10 + a ^ 16) *
      (1 + a ^ 4 * (a ^ 3 + a ^ 5 + a ^ 10 + a ^ 16)) ^ 2 *
      (a ^ 2 + a ^ 8 * (1 + a ^ 4 * (a ^ 3 + a ^ 5 + a ^ 10 + a ^ 16))) *
      (a + a ^ 4 * (a ^ 2 + a ^ 8 * (1 + a ^ 4 * (a ^ 3 + a ^ 5 + a ^ 10 + a ^ 16))))) ^ ((1 : ℝ) / 5))
    {u : ℕ} (hu4 : u = 3 ∨ u = 8 ∨ u = 18 ∨ u = 23) :
    z5_b34 a u ≤ a * z5_b34 a (dbl5 2 u) +
      b * geomMean5 (z5_b34 a (oddLift5 2 u 0)) (z5_b34 a (oddLift5 2 u 1))
        (z5_b34 a (oddLift5 2 u 2)) (z5_b34 a (oddLift5 2 u 3))
        (z5_b34 a (oddLift5 2 u 4)) := by
  set u3 := a ^ 3 + a ^ 5 + a ^ 10 + a ^ 16
  set u8 := 1 + a ^ 4 * u3
  set u18 := a ^ 2 + a ^ 8 * u8
  set u23 := a + a ^ 4 * u18
  have hpos_core : 0 ≤ a ^ 4 * u3 * u8 ^ 2 * u18 * u23 := by positivity
  have hrpow_pull : ∀ (k : ℕ),
      ((a ^ k) ^ 5 * (a ^ 4 * u3 * u8 ^ 2 * u18 * u23)) ^ ((1 : ℝ) / 5) =
        a ^ k * (a ^ 4 * u3 * u8 ^ 2 * u18 * u23) ^ ((1 : ℝ) / 5) := by
    intro k
    rw [Real.mul_rpow (pow_nonneg (pow_nonneg (le_of_lt ha_pos) k) 5) hpos_core,
      ← Real.rpow_natCast (a ^ k) 5, ← Real.rpow_mul (pow_nonneg (le_of_lt ha_pos) k)]
    norm_num
  have hu3 : u5Act_b34 a 3 = u3 := by simp [u5Act_b34, u3]
  have hu8 : u5Act_b34 a 8 = u8 := by simp [u5Act_b34, u8, u3]
  have hu18 : u5Act_b34 a 18 = u18 := by simp [u5Act_b34, u18, u8, u3]
  have hu23 : u5Act_b34 a 23 = u23 := by simp [u5Act_b34, u23, u18, u8, u3]
  rcases hu4 with rfl | rfl | rfl | rfl
  · have hz3 : z5_b34 a 3 = u3 := by
      rw [z5_eval_b34 (d := 0) (w := 3) (by decide) (by decide), pow_zero, one_mul, hu3]
    have hzd : z5_b34 a (dbl5 2 3) = a ^ 3 * u23 := by
      rw [z5_eval_b34 (d := 3) (w := 23) (by decide) (by decide), hu23]
    have hl0 : z5_b34 a (oddLift5 2 3 0) = a ^ 3 * u8 := by
      rw [z5_eval_b34 (d := 3) (w := 8) (by decide) (by decide), hu8]
    have hl1 : z5_b34 a (oddLift5 2 3 1) = a ^ 3 * u23 := by
      rw [z5_eval_b34 (d := 3) (w := 23) (by decide) (by decide), hu23]
    have hl2 : z5_b34 a (oddLift5 2 3 2) = a ^ 7 * u8 := by
      rw [z5_eval_b34 (d := 7) (w := 8) (by decide) (by decide), hu8]
    have hl3 : z5_b34 a (oddLift5 2 3 3) = a ^ 3 * u3 := by
      rw [z5_eval_b34 (d := 3) (w := 3) (by decide) (by decide), hu3]
    have hl4 : z5_b34 a (oddLift5 2 3 4) = a ^ 3 * u18 := by
      rw [z5_eval_b34 (d := 3) (w := 18) (by decide) (by decide), hu18]
    unfold geomMean5
    rw [hz3, hzd, hl0, hl1, hl2, hl3, hl4]
    have harg : a ^ 3 * u8 * (a ^ 3 * u23) * (a ^ 7 * u8) * (a ^ 3 * u3) * (a ^ 3 * u18) =
        (a ^ 3) ^ 5 * (a ^ 4 * u3 * u8 ^ 2 * u18 * u23) := by ring
    rw [harg, hrpow_pull 3]
    have h1 : a ^ 3 ≤ b * (a ^ 3 * (a ^ 4 * u3 * u8 ^ 2 * u18 * u23) ^ ((1 : ℝ) / 5)) := by
      have := mul_le_mul_of_nonneg_left hG_ge1 (pow_nonneg (le_of_lt ha_pos) 3)
      linarith only [this]
    have hrec : a * (a ^ 3 * u23) + a ^ 3 = u3 + a ^ 20 * u3 := by
      dsimp only [u23, u18, u8, u3]; ring
    have htail : 0 ≤ a ^ 20 * u3 := by positivity
    linarith only [h1, hrec, htail]
  · have hz8 : z5_b34 a 8 = u8 := by
      rw [z5_eval_b34 (d := 0) (w := 8) (by decide) (by decide), pow_zero, one_mul, hu8]
    have hzd : z5_b34 a (dbl5 2 8) = a ^ 3 * u3 := by
      rw [z5_eval_b34 (d := 3) (w := 3) (by decide) (by decide), hu3]
    have hl0 : z5_b34 a (oddLift5 2 8 0) = u3 := by
      rw [z5_eval_b34 (d := 0) (w := 3) (by decide) (by decide), pow_zero, one_mul, hu3]
    have hl1 : z5_b34 a (oddLift5 2 8 1) = u8 := by
      rw [z5_eval_b34 (d := 0) (w := 8) (by decide) (by decide), pow_zero, one_mul, hu8]
    have hl2 : z5_b34 a (oddLift5 2 8 2) = a ^ 4 * u8 := by
      rw [z5_eval_b34 (d := 4) (w := 8) (by decide) (by decide), hu8]
    have hl3 : z5_b34 a (oddLift5 2 8 3) = u18 := by
      rw [z5_eval_b34 (d := 0) (w := 18) (by decide) (by decide), pow_zero, one_mul, hu18]
    have hl4 : z5_b34 a (oddLift5 2 8 4) = u23 := by
      rw [z5_eval_b34 (d := 0) (w := 23) (by decide) (by decide), pow_zero, one_mul, hu23]
    unfold geomMean5
    rw [hz8, hzd, hl0, hl1, hl2, hl3, hl4]
    have harg : u3 * u8 * (a ^ 4 * u8) * u18 * u23 =
        a ^ 4 * u3 * u8 ^ 2 * u18 * u23 := by ring
    rw [harg]
    have hrec : a * (a ^ 3 * u3) + 1 = u8 := by dsimp only [u8]; ring
    linarith only [hG_ge1, hrec]
  · have hz18 : z5_b34 a 18 = u18 := by
      rw [z5_eval_b34 (d := 0) (w := 18) (by decide) (by decide), pow_zero, one_mul, hu18]
    have hzd : z5_b34 a (dbl5 2 18) = a ^ 7 * u8 := by
      rw [z5_eval_b34 (d := 7) (w := 8) (by decide) (by decide), hu8]
    have hl0 : z5_b34 a (oddLift5 2 18 0) = a ^ 2 * u8 := by
      rw [z5_eval_b34 (d := 2) (w := 8) (by decide) (by decide), hu8]
    have hl1 : z5_b34 a (oddLift5 2 18 1) = a ^ 2 * u3 := by
      rw [z5_eval_b34 (d := 2) (w := 3) (by decide) (by decide), hu3]
    have hl2 : z5_b34 a (oddLift5 2 18 2) = a ^ 2 * u23 := by
      rw [z5_eval_b34 (d := 2) (w := 23) (by decide) (by decide), hu23]
    have hl3 : z5_b34 a (oddLift5 2 18 3) = a ^ 2 * u18 := by
      rw [z5_eval_b34 (d := 2) (w := 18) (by decide) (by decide), hu18]
    have hl4 : z5_b34 a (oddLift5 2 18 4) = a ^ 6 * u8 := by
      rw [z5_eval_b34 (d := 6) (w := 8) (by decide) (by decide), hu8]
    unfold geomMean5
    rw [hz18, hzd, hl0, hl1, hl2, hl3, hl4]
    have harg : a ^ 2 * u8 * (a ^ 2 * u3) * (a ^ 2 * u23) * (a ^ 2 * u18) * (a ^ 6 * u8) =
        (a ^ 2) ^ 5 * (a ^ 4 * u3 * u8 ^ 2 * u18 * u23) := by ring
    rw [harg, hrpow_pull 2]
    have h1 : a ^ 2 ≤ b * (a ^ 2 * (a ^ 4 * u3 * u8 ^ 2 * u18 * u23) ^ ((1 : ℝ) / 5)) := by
      have := mul_le_mul_of_nonneg_left hG_ge1 (pow_nonneg (le_of_lt ha_pos) 2)
      linarith only [this]
    have hrec : a * (a ^ 7 * u8) + a ^ 2 = u18 := by dsimp only [u18]; ring
    linarith only [h1, hrec]
  · have hz23 : z5_b34 a 23 = u23 := by
      rw [z5_eval_b34 (d := 0) (w := 23) (by decide) (by decide), pow_zero, one_mul, hu23]
    have hzd : z5_b34 a (dbl5 2 23) = a ^ 3 * u18 := by
      rw [z5_eval_b34 (d := 3) (w := 18) (by decide) (by decide), hu18]
    have hl0 : z5_b34 a (oddLift5 2 23 0) = a * u8 := by
      rw [z5_eval_b34 (d := 1) (w := 8) (by decide) (by decide), pow_one, hu8]
    have hl1 : z5_b34 a (oddLift5 2 23 1) = a * u18 := by
      rw [z5_eval_b34 (d := 1) (w := 18) (by decide) (by decide), pow_one, hu18]
    have hl2 : z5_b34 a (oddLift5 2 23 2) = a * u3 := by
      rw [z5_eval_b34 (d := 1) (w := 3) (by decide) (by decide), pow_one, hu3]
    have hl3 : z5_b34 a (oddLift5 2 23 3) = a ^ 5 * u8 := by
      rw [z5_eval_b34 (d := 5) (w := 8) (by decide) (by decide), hu8]
    have hl4 : z5_b34 a (oddLift5 2 23 4) = a * u23 := by
      rw [z5_eval_b34 (d := 1) (w := 23) (by decide) (by decide), pow_one, hu23]
    unfold geomMean5
    rw [hz23, hzd, hl0, hl1, hl2, hl3, hl4]
    have harg : a * u8 * (a * u18) * (a * u3) * (a ^ 5 * u8) * (a * u23) =
        (a ^ 1) ^ 5 * (a ^ 4 * u3 * u8 ^ 2 * u18 * u23) := by ring
    rw [harg, hrpow_pull 1, pow_one]
    have h1 : a ≤ b * (a * (a ^ 4 * u3 * u8 ^ 2 * u18 * u23) ^ ((1 : ℝ) / 5)) := by
      have := mul_le_mul_of_nonneg_left hG_ge1 (le_of_lt ha_pos)
      linarith only [this]
    have hrec : a * (a ^ 3 * u18) + a = u23 := by dsimp only [u23]; ring
    linarith only [h1, hrec]

private lemma five_x_plus_one_continuous_ray_cert_b34 (γ : ℝ) (hγ : γ ≤ (8 : ℝ) / 17) :
    ∃ y : ℕ → ℝ, (∀ u ∈ U5 2, 0 < y u) ∧
      ∀ u ∈ U5 2, (1001 / 1000 : ℝ) * y u ≤ bellmanOp5 2 γ geomMean5 y u := by
  set lam : ℝ := 1001 / 1000
  have hlam_pos : (0 : ℝ) < lam := by norm_num [lam]
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((5 : ℝ) / 2) ^ γ / lam
  have ha_pos : 0 < a := div_pos (Real.rpow_pos_of_pos (by norm_num) (-γ)) hlam_pos
  have hG_ge1 := five_x_plus_one_core_prod_b34 γ hγ
  refine ⟨z5_b34 a, ?_, ?_⟩
  · intro u _
    unfold z5_b34
    have hpos_act : ∀ x, 0 < u5Act_b34 a x := by
      intro x; unfold u5Act_b34; dsimp only; split_ifs <;> positivity
    exact mul_pos (pow_pos ha_pos _) (hpos_act _)
  · intro u hu
    rw [mem_U5_two_iff_b34] at hu
    have h2eq : (2 : ℝ) ^ (-γ) = lam * a := by dsimp only [a]; field_simp [hlam_ne]
    have h5eq : ((5 : ℝ) / 2) ^ γ = lam * b := by dsimp only [b]; field_simp [hlam_ne]
    by_cases hact : u % 5 = 3 ∧ u % 25 ≠ 13
    · have hu4 : u = 3 ∨ u = 8 ∨ u = 18 ∨ u = 23 := by omega
      have hbell_eq : bellmanOp5 2 γ geomMean5 (z5_b34 a) u =
          lam * (a * z5_b34 a (dbl5 2 u) +
            b * geomMean5 (z5_b34 a (oddLift5 2 u 0)) (z5_b34 a (oddLift5 2 u 1))
              (z5_b34 a (oddLift5 2 u 2)) (z5_b34 a (oddLift5 2 u 3))
              (z5_b34 a (oddLift5 2 u 4))) := by
        unfold bellmanOp5
        split_ifs
        rw [h2eq, h5eq]; ring
      rw [hbell_eq]
      exact mul_le_mul_of_nonneg_left (five_x_plus_one_active_step_b34 ha_pos hG_ge1 hu4) (le_of_lt hlam_pos)
    · unfold bellmanOp5
      simp only [hact, ↓reduceIte, add_zero]
      rw [h2eq]
      have hdstep : dblDist5_2 u = dblDist5_2 (dbl5 2 u) + 1 :=
        dblDist5_2_step_b34 hu.1 hu.2 hact
      unfold z5_b34
      have hiter : (dbl5 2)^[dblDist5_2 u] u = (dbl5 2)^[dblDist5_2 (dbl5 2 u)] (dbl5 2 u) := by
        rw [hdstep, Function.iterate_succ_apply]
      rw [hiter, hdstep, pow_succ']; ring_nf; exact le_rfl

private lemma universal_linf_criticality_b34 (q : ℕ) (hq : 3 ≤ q) (γ : ℝ) :
    ((q : ℝ) * pWeightQ q γ > 1 ↔ γ > gammaLInfQ q) ∧
    (q : ℝ) * pWeightQ q (gammaLInfQ q) = 1 := by
  have hphase := universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 q hq γ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq_gt1]
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hiff : 1 < (q : ℝ) * pWeightQ q γ ↔ gammaLInfQ q < γ := by
    rw [hphase.2.2.1, ← div_eq_mul_inv]
    have hden_pos : 0 < 1 + (q : ℝ) ^ (1 - γ) := by
      have := Real.rpow_pos_of_pos hq_pos (1 - γ); linarith only [this]
    rw [one_lt_div hden_pos]
    constructor
    · intro hlt
      have hqp : (q : ℝ) ^ (1 - γ) < (q : ℝ) - 1 := by linarith only [hlt]
      have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hq_pos (1 - γ)) hqp
      rw [Real.log_rpow hq_pos] at hlog
      have hdiv : 1 - γ < Real.log ((q : ℝ) - 1) / Real.log (q : ℝ) :=
        (lt_div_iff₀ hlogq_pos).mpr hlog
      unfold gammaLInfQ; linarith only [hdiv]
    · intro hlt
      unfold gammaLInfQ at hlt
      have hdiv : 1 - γ < Real.log ((q : ℝ) - 1) / Real.log (q : ℝ) := by linarith only [hlt]
      have hlog : (1 - γ) * Real.log (q : ℝ) < Real.log ((q : ℝ) - 1) :=
        (lt_div_iff₀ hlogq_pos).mp hdiv
      rw [← Real.log_rpow hq_pos] at hlog
      have hqp : (q : ℝ) ^ (1 - γ) < (q : ℝ) - 1 :=
        (Real.log_lt_log_iff (Real.rpow_pos_of_pos hq_pos (1 - γ)) hqm1_pos).mp hlog
      linarith only [hqp]
  have heq : (q : ℝ) * pWeightQ q (gammaLInfQ q) = 1 := by
    have hp := (universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 q hq (gammaLInfQ q)).2.2.1
    rw [hp, ← div_eq_mul_inv]
    have hpow : (q : ℝ) ^ (1 - gammaLInfQ q) = (q : ℝ) - 1 := by
      unfold gammaLInfQ
      have hsub : 1 - (1 - Real.log ((q : ℝ) - 1) / Real.log (q : ℝ)) =
          Real.log ((q : ℝ) - 1) / Real.log (q : ℝ) := by ring
      rw [hsub, Real.rpow_def_of_pos hq_pos]
      have hlog_ne : Real.log (q : ℝ) ≠ 0 := ne_of_gt hlogq_pos
      have hmul : Real.log (q : ℝ) * (Real.log ((q : ℝ) - 1) / Real.log (q : ℝ)) =
          Real.log ((q : ℝ) - 1) := by field_simp [hlog_ne]
      rw [hmul, Real.exp_log hqm1_pos]
    rw [hpow]
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    field_simp [hqne]; ring
  exact ⟨hiff, heq⟩

/-- Reconcile Stage 637 `hP3` with Stage 638 `hP3` (`t4Iter3 N r x = (t4Map3 N)^[r] x`). -/
private lemma t4Iter3_eq_iter_b34 (N r : ℕ) (x : ZMod (3 ^ N)) :
    WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.t4Iter3 N r x =
      (t4Map3 N)^[r] x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    change WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.t4Iter3 N r (4 * x + 1) =
      (t4Map3 N)^[r] (t4Map3 N x)
    exact ih (t4Map3 N x)

private lemma resolventP3_637_eq_638_b34 (q : ℝ) (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventP3 q N f x =
      WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.resolventP3 q N f x := by
  unfold resolventP3 WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.resolventP3
  have hsum : ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] x) =
      ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r *
        f (WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.t4Iter3 N r x) :=
    Finset.sum_congr rfl fun r _ => by rw [t4Iter3_eq_iter_b34]
  rw [hsum]

private lemma hP3_637_eq_638_b34 (v_min : ℕ) (p : ℝ) (N : ℕ) :
    ∀ x : ZMod (3 ^ N), hP3 v_min p N x =
      WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.hP3 v_min p N x := by
  induction N with
  | zero => intro x; rfl
  | succ N ih =>
    intro x
    change liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N)) x =
      WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.liftEP3 v_min p N
        (WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.resolventP3 (1 - p) N
          (WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.hP3 v_min p N)) x
    have hf : resolventP3 (1 - p) N (hP3 v_min p N) =
        WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.resolventP3 (1 - p) N
          (WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.hP3 v_min p N) := by
      funext y
      rw [resolventP3_637_eq_638_b34]
      have hfun : hP3 v_min p N =
          WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.hP3 v_min p N :=
        funext ih
      rw [hfun]
    rw [hf]
    rfl

private lemma pWeightQ3_eq_one_sub_b34 (γ : ℝ) :
    pWeightQ 3 γ = 1 - (2 : ℝ) ^ (-γ) / h3 γ := by
  unfold pWeightQ hValQ h3 hGen
  have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 :=
    add_pos (Real.rpow_pos_of_pos (by norm_num) (-γ))
      (div_pos (Real.rpow_pos_of_pos (by norm_num) γ) (by norm_num))
  have hh_ne : (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 ≠ 0 := ne_of_gt hh_pos
  norm_num
  field_simp [hh_ne]
  ring

private lemma perronZ_eq_perronZP3_637_b34 (γ : ℝ) {L : ℕ} (hL : 1 ≤ L) {u : ℕ} (hu : u ∈ U3 L) :
    perronZP3 (pWeightQ 3 γ) L (u : ZMod (3 ^ L)) = perronZ γ L u := by
  rw [pWeightQ3_eq_one_sub_b34]
  have hrec := (one_hypothesis_pure_entropy_zero_table_knockout_and_l2_wavelet_bloch_bridges.2.2.1 γ L hL).1 u hu
  rw [← hrec]
  unfold perronZP3 WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3
  rw [hP3_637_eq_638_b34]

private lemma resolventP3_nonneg_b34 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ}
    {f : ZMod (3 ^ N) → ℝ} (hf : ∀ x, 0 ≤ f x) (y : ZMod (3 ^ N)) :
    0 ≤ resolventP3 q N f y := by
  unfold resolventP3
  have hq2lt1 : q ^ 2 < 1 := by nlinarith only [hq0, hq1]
  have hden : 0 < 1 - (q ^ 2) ^ (3 ^ N) := by
    have hp : (q ^ 2) ^ (3 ^ N) < 1 :=
      pow_lt_one₀ (sq_nonneg q) hq2lt1 (ne_of_gt (pow_pos (by decide) N))
    linarith only [hp]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hden))
    (Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg (sq_nonneg q) r) (hf _))

private lemma hP3_nonneg_b34 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) :
    ∀ x : ZMod (3 ^ N), 0 ≤ hP3 v_min p N x := by
  induction N with
  | zero => intro x; simp [hP3]
  | succ N ih =>
    intro x
    change 0 ≤ liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N)) x
    unfold liftEP3
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by linarith only [hp0])
        (resolventP3_nonneg_b34 (by linarith only [hp1]) (by linarith only [hp0]) ih _)
    · exact mul_nonneg (by nlinarith only [hp0, hp1])
        (resolventP3_nonneg_b34 (by linarith only [hp1]) (by linarith only [hp0]) ih _)

private lemma resolventP3_ge_self_strict_b34 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ}
    {f : ZMod (3 ^ N) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) {y : ZMod (3 ^ N)} (hfy : 0 < f y) :
    f y < resolventP3 q N f y := by
  unfold resolventP3
  have hq2pos : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2lt1 : q ^ 2 < 1 := by nlinarith only [hq0, hq1]
  have hpow_pos : 0 < (q ^ 2) ^ (3 ^ N) := pow_pos hq2pos _
  have hpow_lt1 : (q ^ 2) ^ (3 ^ N) < 1 :=
    pow_lt_one₀ (sq_nonneg q) hq2lt1 (ne_of_gt (pow_pos (by decide) N))
  have hden_pos : 0 < 1 - (q ^ 2) ^ (3 ^ N) := by linarith only [hpow_lt1]
  have hsum_ge : f y ≤ ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] y) := by
    have h0mem : 0 ∈ Finset.range (3 ^ N) := Finset.mem_range.mpr (pow_pos (by decide) N)
    have hsingle := Finset.single_le_sum (f := fun r => (q ^ 2) ^ r * f ((t4Map3 N)^[r] y))
      (fun r _ => mul_nonneg (pow_nonneg (sq_nonneg q) r) (hf_nn _)) h0mem
    simpa only [pow_zero, one_mul, Function.iterate_zero, id_eq] using hsingle
  have hinv_gt1 : 1 < (1 - (q ^ 2) ^ (3 ^ N))⁻¹ := by
    rw [one_lt_inv₀ hden_pos]; linarith only [hpow_pos]
  calc f y = 1 * f y := (one_mul _).symm
    _ < (1 - (q ^ 2) ^ (3 ^ N))⁻¹ * f y := mul_lt_mul_of_pos_right hinv_gt1 hfy
    _ ≤ (1 - (q ^ 2) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (q ^ 2) ^ r * f ((t4Map3 N)^[r] y) :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (le_of_lt hden_pos))

private lemma hP3_minus_one_step_b34 {p : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1) (L : ℕ) (hL : 1 ≤ L) :
    hP3 1 p (L + 1) (-1 : ZMod (3 ^ (L + 1))) =
      (3 * p) * resolventP3 (1 - p) L (hP3 1 p L) (-1 : ZMod (3 ^ L)) := by
  change liftEP3 1 p L (resolventP3 (1 - p) L (hP3 1 p L)) (-1 : ZMod (3 ^ (L + 1))) = _
  have hval : (-1 : ZMod (3 ^ (L + 1))).val = 3 ^ (L + 1) - 1 := by
    have h1le : 1 ≤ 3 ^ (L + 1) := pow_pos (by decide : 0 < 3) _
    have h0 : (((3 ^ (L + 1) - 1) + 1 : ℕ) : ZMod (3 ^ (L + 1))) = 0 := by
      rw [Nat.sub_add_cancel h1le, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_one] at h0
    have hm1 : (((3 ^ (L + 1) - 1 : ℕ) : ZMod (3 ^ (L + 1)))) = (-1 : ZMod (3 ^ (L + 1))) :=
      eq_neg_of_add_eq_zero_left h0
    have : NeZero (3 ^ (L + 1)) := ⟨ne_of_gt (pow_pos (by decide : 0 < 3) _)⟩
    rw [← hm1, ZMod.val_natCast_of_lt (by omega)]
  have h3dvd : 3 ∣ 3 ^ (L + 1) := three_dvd_three_pow_b34 (by omega)
  have hm3 : (-1 : ZMod (3 ^ (L + 1))).val % 3 = 2 := by
    rw [hval]
    rcases h3dvd with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      have : 0 < 3 ^ (L + 1) := pow_pos (by decide) _
      omega
    omega
  have hact : (2 ^ 1 * (-1 : ZMod (3 ^ (L + 1))).val) % 3 = 1 := by omega
  unfold liftEP3
  have hne0 : (-1 : ZMod (3 ^ (L + 1))).val % 3 ≠ 0 := by omega
  simp only [hne0, hact, ↓reduceIte]
  congr 2
  have harg_eq : ((2 : ZMod (3 ^ (L + 1))) ^ 1 * (-1 : ZMod (3 ^ (L + 1))) - 1) =
      ((3 * (3 ^ L - 1) : ℕ) : ZMod (3 ^ (L + 1))) := by
    have hpow : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [pow_succ']
    have h1le : 1 ≤ 3 ^ L := pow_pos (by decide : 0 < 3) L
    have hsub : 3 * (3 ^ L - 1) + 3 = 3 ^ (L + 1) := by omega
    have h0 : ((3 * (3 ^ L - 1) + 3 : ℕ) : ZMod (3 ^ (L + 1))) = 0 := by
      rw [hsub, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_ofNat] at h0
    have hneg : ((3 * (3 ^ L - 1) : ℕ) : ZMod (3 ^ (L + 1))) = -3 :=
      eq_neg_of_add_eq_zero_left h0
    rw [hneg]; ring
  rw [harg_eq]
  have hlt : 3 * (3 ^ L - 1) < 3 ^ (L + 1) := by
    have hpow : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [pow_succ']
    have h1le : 1 ≤ 3 ^ L := pow_pos (by decide : 0 < 3) L
    omega
  have : NeZero (3 ^ (L + 1)) := ⟨ne_of_gt (pow_pos (by decide : 0 < 3) _)⟩
  rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (by decide)]
  have h1le : 1 ≤ 3 ^ L := pow_pos (by decide : 0 < 3) L
  have h0L : (((3 ^ L - 1) + 1 : ℕ) : ZMod (3 ^ L)) = 0 := by
    rw [Nat.sub_add_cancel h1le, ZMod.natCast_self]
  push_cast at h0L
  exact eq_neg_of_add_eq_zero_left h0L

private lemma perronZ_minus_one_blowup_b34 (γ : ℝ) :
    (∀ L : ℕ, 1 ≤ L →
      (2 / (2 - pWeightQ 3 γ)) * (3 * pWeightQ 3 γ) ^ (L - 1) ≤ perronZ γ L (3 ^ L - 1)) ∧
    (∀ L : ℕ, 1 ≤ L →
      (3 * pWeightQ 3 γ) * perronZ γ L (3 ^ L - 1) < perronZ γ (L + 1) (3 ^ (L + 1) - 1)) ∧
    (gammaLInfQ 3 < γ → ¬ ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ u ∈ U3 L, perronZ γ L u ≤ C) := by
  have hp := universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 3 (by decide) γ
  set p := pWeightQ 3 γ
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2.1
  have hmem : ∀ L : ℕ, 1 ≤ L → 3 ^ L - 1 ∈ U3 L := by
    intro L hL
    rw [mem_U3_iff_b34]
    have hpos : 0 < 3 ^ L := pow_pos (by decide) L
    have hdvd : 3 ∣ 3 ^ L := three_dvd_three_pow_b34 hL
    rcases hdvd with ⟨k, hk⟩
    exact ⟨by omega, by omega⟩
  have hcast_m1 : ∀ L : ℕ, 1 ≤ L → (((3 ^ L - 1 : ℕ) : ZMod (3 ^ L))) = (-1 : ZMod (3 ^ L)) := by
    intro L _
    have h1le : 1 ≤ 3 ^ L := pow_pos (by decide : 0 < 3) L
    have h0L : (((3 ^ L - 1) + 1 : ℕ) : ZMod (3 ^ L)) = 0 := by
      rw [Nat.sub_add_cancel h1le, ZMod.natCast_self]
    push_cast at h0L
    exact eq_neg_of_add_eq_zero_left h0L
  have hpos_m1 : ∀ L : ℕ, 1 ≤ L → 0 < hP3 1 p L (-1 : ZMod (3 ^ L)) := by
    intro L hL
    induction L with
    | zero => omega
    | succ L ih =>
      rcases L with _ | L
      · have h1 := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.2.1 p hp0 hp1).2.1
        unfold perronZP3 at h1
        have hm1 : (-1 : ZMod (3 ^ 1)) = (2 : ZMod (3 ^ 1)) := by decide
        rw [hm1]
        have h2p_ne : 2 - p ≠ 0 := by linarith only [hp1]
        have : hP3 1 p 1 2 = 3 / (2 - p) := by
          field_simp [h2p_ne] at h1 ⊢; linarith only [h1]
        rw [this]
        exact div_pos (by norm_num) (by linarith only [hp1])
      · rw [hP3_minus_one_step_b34 hp0 hp1 (L + 1) (by omega)]
        have hprev := ih (by omega)
        have hres := resolventP3_ge_self_strict_b34 (q := 1 - p) (by linarith only [hp1]) (by linarith only [hp0])
          (hP3_nonneg_b34 1 hp0 hp1 (L + 1)) hprev
        exact mul_pos (by linarith only [hp0]) (lt_trans hprev hres)
  have hstep : ∀ L : ℕ, 1 ≤ L →
      (3 * p) * perronZ γ L (3 ^ L - 1) < perronZ γ (L + 1) (3 ^ (L + 1) - 1) := by
    intro L hL
    rw [← perronZ_eq_perronZP3_637_b34 γ hL (hmem L hL),
      ← perronZ_eq_perronZP3_637_b34 γ (by omega) (hmem (L + 1) (by omega)),
      hcast_m1 L hL, hcast_m1 (L + 1) (by omega)]
    unfold perronZP3
    rw [hP3_minus_one_step_b34 hp0 hp1 L hL]
    have hlt := resolventP3_ge_self_strict_b34 (q := 1 - p) (by linarith only [hp1]) (by linarith only [hp0])
      (hP3_nonneg_b34 1 hp0 hp1 L) (hpos_m1 L hL)
    have hmul := mul_lt_mul_of_pos_left hlt (by linarith only [hp0] : (0 : ℝ) < (2 / 3) * (3 * p))
    linarith only [hmul]
  have hlower : ∀ L : ℕ, 1 ≤ L →
      (2 / (2 - p)) * (3 * p) ^ (L - 1) ≤ perronZ γ L (3 ^ L - 1) := by
    intro L hL
    induction L with
    | zero => omega
    | succ L ih =>
      rcases L with _ | L
      · simp only [Nat.sub_self, pow_zero, mul_one]
        rw [← perronZ_eq_perronZP3_637_b34 γ (by decide) (hmem 1 (by decide))]
        have h1 := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.2.1 p hp0 hp1).2.1
        have heq : (((3 ^ 1 - 1 : ℕ) : ZMod (3 ^ 1))) = 2 := by decide
        rw [heq, h1]
      · have hih := ih (by omega)
        have hst := le_of_lt (hstep (L + 1) (by omega))
        have hpow : (3 * p) ^ (L + 1) = (3 * p) * (3 * p) ^ L := pow_succ' _ L
        calc (2 / (2 - p)) * (3 * p) ^ (L + 1 + 1 - 1)
            = (3 * p) * ((2 / (2 - p)) * (3 * p) ^ (L + 1 - 1)) := by
              simp only [Nat.add_sub_cancel]; rw [hpow]; ring
          _ ≤ (3 * p) * perronZ γ (L + 1) (3 ^ (L + 1) - 1) :=
              mul_le_mul_of_nonneg_left hih (by linarith only [hp0])
          _ ≤ perronZ γ (L + 1 + 1) (3 ^ (L + 1 + 1) - 1) := hst
  refine ⟨hlower, hstep, ?_⟩
  intro hgt ⟨C, hC⟩
  have h3p_gt1 : 1 < 3 * p := (universal_linf_criticality_b34 3 (by decide) γ).1.mpr hgt
  set δ : ℝ := 3 * p - 1
  have hδ : 0 < δ := by linarith only [h3p_gt1]
  have hc0_pos : 0 < 2 / (2 - p) := div_pos (by norm_num) (by linarith only [hp1])
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / (2 / (2 - p) * δ))
  have hL2 : 2 ≤ N + 2 := by omega
  have hbd := hC (N + 2) hL2 (3 ^ (N + 2) - 1) (hmem (N + 2) (by omega))
  have hlow := hlower (N + 2) (by omega)
  have hbern : 1 + ((N + 1 : ℕ) : ℝ) * δ ≤ (3 * p) ^ (N + 1) := by
    have h1 := one_add_mul_le_pow (by linarith only [hδ] : (-2 : ℝ) ≤ δ) (N + 1)
    have : 1 + δ = 3 * p := by dsimp only [δ]; ring
    rwa [this] at h1
  have hN' : max C 0 < (2 / (2 - p)) * ((N : ℝ) * δ) := by
    have hpos_den : 0 < 2 / (2 - p) * δ := mul_pos hc0_pos hδ
    have hmul := (div_lt_iff₀ hpos_den).mp hN
    linarith only [hmul]
  have hN1 : (N : ℝ) * δ < 1 + ((N + 1 : ℕ) : ℝ) * δ := by
    push_cast; linarith only [hδ]
  have hstrict : C < (2 / (2 - p)) * (3 * p) ^ (N + 1) := by
    have hleC : C ≤ max C 0 := le_max_left C 0
    have hmul1 : (2 / (2 - p)) * ((N : ℝ) * δ) < (2 / (2 - p)) * (1 + ((N + 1 : ℕ) : ℝ) * δ) :=
      mul_lt_mul_of_pos_left hN1 hc0_pos
    have hmul2 : (2 / (2 - p)) * (1 + ((N + 1 : ℕ) : ℝ) * δ) ≤ (2 / (2 - p)) * (3 * p) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left hbern (le_of_lt hc0_pos)
    linarith only [hleC, hN', hmul1, hmul2]
  rw [show N + 2 - 1 = N + 1 from rfl] at hlow
  linarith only [hbd, hlow, hstrict]

private lemma half3_mul2_mod_b34 {L v : ℕ} (hv : v < 3 ^ L) :
    (2 * half3 L v) % 3 ^ L = v ∧ half3 L v < 3 ^ L := by
  unfold half3 halfModOdd
  have hodd : (3 ^ L) % 2 = 1 := by
    have hall : ∀ n : ℕ, (3 ^ n) % 2 = 1 := by
      intro n; induction n with
      | zero => decide
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    exact hall L
  split_ifs with hev
  · refine ⟨?_, by omega⟩
    have : 2 * (v / 2) = v := by omega
    rw [this, Nat.mod_eq_of_lt hv]
  · refine ⟨?_, by omega⟩
    have : 2 * ((v + 3 ^ L) / 2) = v + 3 ^ L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private lemma half3_dbl3_b34 {L u : ℕ} (hu : u < 3 ^ L) :
    half3 L (dbl3 L u) = u := by
  have hlt := dbl3_lt_b34 L u
  have h2 := half3_mul2_mod_b34 hlt
  unfold dbl3 at h2
  have hcop : Nat.Coprime 2 (3 ^ L) := Nat.Coprime.pow_right L (by decide)
  have hmod : (2 * half3 L ((2 * u) % 3 ^ L)) % 3 ^ L = (2 * u) % 3 ^ L := h2.1
  have hEq : half3 L ((2 * u) % 3 ^ L) ≡ u [MOD 3 ^ L] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
  exact (Nat.ModEq.eq_of_lt_of_lt hEq h2.2 hu)

private lemma dbl3_half3_b34 {L v : ℕ} (hv : v < 3 ^ L) :
    dbl3 L (half3 L v) = v := (half3_mul2_mod_b34 hv).1

private lemma parentAct3_oddLift3_b34 {L w r : ℕ} (hL : 2 ≤ L) (hw : w ∈ Act3 L) (_hr : r < 3) :
    parentAct3 L (oddLift3 L w r) = w := by
  unfold parentAct3
  have hwlt : w < 3 ^ L := (mem_Act3_iff_b34.mp hw).1
  have h3v1 : (3 * oddLift3 L w r + 1) % 3 ^ L = dbl3 L w := by
    unfold oddLift3 oddBase3 dbl3
    have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
    have hdiv3 : 3 * ((2 * w - 1) / 3) = 2 * w - 1 := by
      have hw9 := (mem_Act3_iff_b34.mp hw).2
      omega
    have hwpos : 1 ≤ 2 * w := by
      have hw9 := (mem_Act3_iff_b34.mp hw).2
      omega
    have hmul : (3 * (((2 * w - 1) / 3) % 3 ^ (L - 1) + r * 3 ^ (L - 1)) + 1) % 3 ^ L =
        (3 * (((2 * w - 1) / 3) % 3 ^ (L - 1)) + 1) % 3 ^ L := by
      have hadd : 3 * (((2 * w - 1) / 3) % 3 ^ (L - 1) + r * 3 ^ (L - 1)) + 1 =
          3 * (((2 * w - 1) / 3) % 3 ^ (L - 1)) + 1 + r * 3 ^ L := by
        rw [hpow]; ring
      rw [hadd, Nat.add_mul_mod_self_right]
    rw [hmul, hpow]
    have hmod3 : (3 * (((2 * w - 1) / 3) % 3 ^ (L - 1))) % (3 * 3 ^ (L - 1)) =
        (3 * ((2 * w - 1) / 3)) % (3 * 3 ^ (L - 1)) := by
      rw [Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left]
    rw [Nat.add_mod, hmod3, ← Nat.add_mod, hdiv3, Nat.sub_add_cancel hwpos]
  rw [h3v1, half3_dbl3_b34 hwlt]

private lemma oddLift3_of_parentAct3_b34 {L v : ℕ} (hL : 2 ≤ L) (hv : v ∈ U3 L) :
    parentAct3 L v ∈ Act3 L ∧
      (v % 3 = 2 ↔ parentAct3 L v % 9 = 8) ∧
      ∃ r < 3, oddLift3 L (parentAct3 L v) r = v := by
  rw [mem_U3_iff_b34] at hv
  set w := parentAct3 L v
  have h2w : (2 * w) % 3 ^ L = (3 * v + 1) % 3 ^ L ∧ w < 3 ^ L :=
    half3_mul2_mod_b34 (Nat.mod_lt _ (pow_pos (by decide) L))
  have h2w_mod9 : (2 * w) % 9 = (3 * v + 1) % 9 := by
    have h1 := congrArg (· % 9) h2w.1
    rw [Nat.mod_mod_of_dvd _ (nine_dvd_three_pow_b34 hL),
      Nat.mod_mod_of_dvd _ (nine_dvd_three_pow_b34 hL)] at h1
    exact h1
  have hw_act : w % 9 = 2 ∨ w % 9 = 8 := by omega
  have hw_mem : w ∈ Act3 L := mem_Act3_iff_b34.mpr ⟨h2w.2, hw_act⟩
  have hiff : v % 3 = 2 ↔ w % 9 = 8 := by omega
  refine ⟨hw_mem, hiff, ?_⟩
  have hMpos : 0 < 3 ^ (L - 1) := pow_pos (by decide) _
  have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
  set r := v / 3 ^ (L - 1)
  have hr_lt : r < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact hv.1)
  refine ⟨r, hr_lt, ?_⟩
  have hv_mod : v % 3 ^ (L - 1) = oddBase3 L w := by
    unfold oddBase3
    have h2w_eq : (2 * w - 1) % 3 ^ L = (3 * v) % 3 ^ L := by
      have hwpos : 1 ≤ 2 * w := by omega
      have heq1 : ((2 * w - 1) + 1) % 3 ^ L = (3 * v + 1) % 3 ^ L := by
        rw [Nat.sub_add_cancel hwpos]; exact h2w.1
      have hmod1 : (2 * w - 1) ≡ 3 * v [MOD 3 ^ L] :=
        Nat.ModEq.add_right_cancel' 1 heq1
      exact hmod1
    have hdiv3 : 3 * ((2 * w - 1) / 3) = 2 * w - 1 := by omega
    rw [← hdiv3, hpow] at h2w_eq
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2w_eq
    have hEq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h2w_eq
    exact hEq.symm
  unfold oddLift3
  rw [← hv_mod]
  have hdiv := Nat.div_add_mod v (3 ^ (L - 1))
  change (3 ^ (L - 1)) * r + v % 3 ^ (L - 1) = v at hdiv
  linarith only [hdiv, mul_comm (3 ^ (L - 1)) r]

private lemma hP3_pos_on_units_b34 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) : ∀ x : ZMod (3 ^ N), (N = 0 ∨ x.val % 3 ≠ 0) → 0 < hP3 v_min p N x := by
  induction N with
  | zero =>
    intro x _; simp [hP3]
  | succ N ih =>
    intro x hx
    have hx3 : x.val % 3 ≠ 0 := hx.resolve_left (Nat.succ_ne_zero N)
    have hres_pos : ∀ y : ZMod (3 ^ N), 0 < resolventP3 (1 - p) N (hP3 v_min p N) y := by
      intro y
      unfold resolventP3
      set q := 1 - p
      have hq0 : 0 < q := by linarith only [hp1]
      have hq1 : q < 1 := by linarith only [hp0]
      have hq2lt1 : q ^ 2 < 1 := by nlinarith only [hq0, hq1]
      have hden : 0 < 1 - (q ^ 2) ^ (3 ^ N) := by
        have hp : (q ^ 2) ^ (3 ^ N) < 1 :=
          pow_lt_one₀ (sq_nonneg q) hq2lt1 (ne_of_gt (pow_pos (by decide) N))
        linarith only [hp]
      apply mul_pos (inv_pos.mpr hden)
      by_cases hN0 : N = 0
      · subst hN0
        have h0mem : 0 ∈ Finset.range (3 ^ 0) := by decide
        have hsingle := Finset.single_le_sum
          (f := fun r => (q ^ 2) ^ r * hP3 v_min p 0 ((t4Map3 0)^[r] y))
          (fun r _ => mul_nonneg (pow_nonneg (sq_nonneg q) r) (hP3_nonneg_b34 v_min hp0 hp1 0 _)) h0mem
        have hval0 : (q ^ 2) ^ 0 * hP3 v_min p 0 ((t4Map3 0)^[0] y) = 1 := by simp [hP3]
        linarith only [hsingle, hval0]
      · by_cases hy3 : y.val % 3 ≠ 0
        · have h0mem : 0 ∈ Finset.range (3 ^ N) := Finset.mem_range.mpr (pow_pos (by decide) N)
          have hsingle := Finset.single_le_sum
            (f := fun r => (q ^ 2) ^ r * hP3 v_min p N ((t4Map3 N)^[r] y))
            (fun r _ => mul_nonneg (pow_nonneg (sq_nonneg q) r) (hP3_nonneg_b34 v_min hp0 hp1 N _)) h0mem
          have hpos0 : 0 < (q ^ 2) ^ 0 * hP3 v_min p N ((t4Map3 N)^[0] y) := by
            simp only [pow_zero, one_mul, Function.iterate_zero, id_eq]
            exact ih y (Or.inr hy3)
          linarith only [hsingle, hpos0]
        · have hy3' : y.val % 3 = 0 := Classical.not_not.mp hy3
          have hNge1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
          have h1mem : 1 ∈ Finset.range (3 ^ N) := by
            rw [Finset.mem_range]
            have : 3 ^ 1 ≤ 3 ^ N := pow_le_pow_right₀ (by decide) hNge1
            omega
          have hsingle := Finset.single_le_sum
            (f := fun r => (q ^ 2) ^ r * hP3 v_min p N ((t4Map3 N)^[r] y))
            (fun r _ => mul_nonneg (pow_nonneg (sq_nonneg q) r) (hP3_nonneg_b34 v_min hp0 hp1 N _)) h1mem
          have ht4_mod : (t4Map3 N y).val % 3 = 1 := by
            unfold t4Map3
            have hcast : (4 * y + 1 : ZMod (3 ^ N)) = ((4 * y.val + 1 : ℕ) : ZMod (3 ^ N)) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 hNge1)]
            omega
          have hpos1 : 0 < (q ^ 2) ^ 1 * hP3 v_min p N ((t4Map3 N)^[1] y) := by
            simp only [pow_one, Function.iterate_one]
            exact mul_pos (sq_pos_of_pos hq0) (ih (t4Map3 N y) (Or.inr (by omega)))
          linarith only [hsingle, hpos1]
    change 0 < liftEP3 v_min p N (resolventP3 (1 - p) N (hP3 v_min p N)) x
    unfold liftEP3
    simp only [hx3, ↓reduceIte]
    split_ifs
    · exact mul_pos (by linarith only [hp0]) (hres_pos _)
    · exact mul_pos (by nlinarith only [hp0, hp1]) (hres_pos _)

private lemma perronZ_pos_b34 (γ : ℝ) {L : ℕ} (hL : 1 ≤ L) {u : ℕ} (hu : u ∈ U3 L) :
    0 < perronZ γ L u := by
  rw [← perronZ_eq_perronZP3_637_b34 γ hL hu]
  unfold perronZP3
  have hp := universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 3 (by decide) γ
  have hu_lt : u < 3 ^ L := (mem_U3_iff_b34.mp hu).1
  have hu3 : u % 3 ≠ 0 := (mem_U3_iff_b34.mp hu).2
  have : NeZero (3 ^ L) := ⟨ne_of_gt (pow_pos (by decide) L)⟩
  have hval : ((u : ZMod (3 ^ L))).val % 3 ≠ 0 := by
    rw [ZMod.val_natCast_of_lt hu_lt]; exact hu3
  exact mul_pos (by norm_num) (hP3_pos_on_units_b34 1 hp.1 hp.2.1 L _ (Or.inr hval))

private lemma pActB_pos_of_act_b34 (γ : ℝ) {L : ℕ} (hL : 2 ≤ L) {u : ℕ} (hu : u ∈ Act3 L) :
    0 < pActB γ L u := by
  unfold pActB pbActWeight bellmanOp
  have huAct := (mem_Act3_iff_b34.mp hu).2
  have huU : u ∈ U3 L := Finset.mem_of_mem_filter _ hu
  simp only [huAct, ↓reduceIte]
  have h0 := perronZ_pos_b34 γ (by omega) (oddLift3_mem_U3_b34 (r := 0) hL hu (by decide))
  have h1 := perronZ_pos_b34 γ (by omega) (oddLift3_mem_U3_b34 (r := 1) hL hu (by decide))
  have h2 := perronZ_pos_b34 γ (by omega) (oddLift3_mem_U3_b34 (r := 2) hL hu (by decide))
  have hd := perronZ_pos_b34 γ (by omega) (dbl3_mem_U3_b34 (by omega) huU)
  have hgm : 0 < geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
      (perronZ γ L (oddLift3 L u 2)) := by
    unfold geomMean3; exact Real.rpow_pos_of_pos (by positivity) _
  have hb : 0 < ((3 : ℝ) / 2) ^ γ * geomMean3 (perronZ γ L (oddLift3 L u 0))
      (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2)) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) γ) hgm
  have ha : 0 < (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) (-γ)) hd
  exact div_pos hb (add_pos ha hb)

private lemma all_L_pb_mod9_stationary_identity_b34 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ)
    {πB : ℕ → ℝ} (hsum : ∑ u ∈ U3 L, πB u = 1)
    (hstat : ∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) :
    2 * (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), πB u) +
      (∑ u ∈ (U3 L).filter (fun u => u % 9 = 8), πB u * pActB γ L u) = 1 := by
  set S1 := (U3 L).filter (fun u => u % 3 = 1)
  set S2 := (U3 L).filter (fun u => u % 3 = 2)
  set S8 := (U3 L).filter (fun u => u % 9 = 8)
  have hpart : ∑ u ∈ S1, πB u + ∑ u ∈ S2, πB u = 1 := by
    have hunion : S1 ∪ S2 = U3 L := by
      ext u; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, mem_U3_iff_b34]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; omega
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [S1, S2, Finset.mem_filter] at h1 h2
      omega
    rw [← Finset.sum_union hdisj, hunion, hsum]
  have hS2_eq : ∑ v ∈ S2, πB v =
      (∑ v ∈ S2, πB (half3 L v) * pDblB γ L (half3 L v)) +
      (∑ v ∈ S2, πB (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => (hstat v (Finset.mem_of_mem_filter _ hv)).symm
  -- First sum: `half3 L` bijects `S2` onto `S1`, and `pDblB = 1` on `S1`!
  have hsum1 : ∑ v ∈ S2, πB (half3 L v) * pDblB γ L (half3 L v) = ∑ u ∈ S1, πB u := by
    refine Finset.sum_nbij (half3 L) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [S1, S2, Finset.mem_filter, mem_U3_iff_b34] at hv ⊢
      have h2 := half3_mul2_mod_b34 hv.1.1
      have hm3 : (2 * half3 L v) % 3 = v % 3 := by
        have := congrArg (· % 3) h2.1
        rwa [Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 (by omega))] at this
      exact ⟨⟨h2.2, by omega⟩, by omega⟩
    · intro v1 hv1 v2 hv2 heq
      have h1 := (mem_U3_iff_b34.mp (Finset.mem_of_mem_filter _ hv1)).1
      have h2 := (mem_U3_iff_b34.mp (Finset.mem_of_mem_filter _ hv2)).1
      rw [← dbl3_half3_b34 h1, ← dbl3_half3_b34 h2, heq]
    · intro u hu
      simp only [Finset.mem_coe, S1, Finset.mem_filter, mem_U3_iff_b34] at hu
      refine ⟨dbl3 L u, ?_, half3_dbl3_b34 hu.1.1⟩
      simp only [S2, Finset.mem_coe, Finset.mem_filter, mem_U3_iff_b34]
      have hm3 : (dbl3 L u) % 3 = (2 * u) % 3 :=
        Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 (by omega))
      exact ⟨⟨dbl3_lt_b34 L u, by omega⟩, by omega⟩
    · intro v hv
      simp only [S2, Finset.mem_filter, mem_U3_iff_b34] at hv
      have h2 := half3_mul2_mod_b34 hv.1.1
      have hm3 : (2 * half3 L v) % 3 = v % 3 := by
        have := congrArg (· % 3) h2.1
        rwa [Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 (by omega))] at this
      have hinact : ¬ (half3 L v % 9 = 2 ∨ half3 L v % 9 = 8) := by omega
      have hpdbl : pDblB γ L (half3 L v) = 1 := by
        unfold pDblB pbDoubleWeight bellmanOp
        simp only [hinact, ↓reduceIte, add_zero]
        rw [dbl3_half3_b34 hv.1.1]
        have hpos_z : 0 < perronZ γ L v := perronZ_pos_b34 γ (by omega) (mem_U3_iff_b34.mpr hv.1)
        have hpos_w : 0 < (2 : ℝ) ^ (-γ) * perronZ γ L v :=
          mul_pos (Real.rpow_pos_of_pos (by norm_num) (-γ)) hpos_z
        exact div_self (ne_of_gt hpos_w)
      rw [hpdbl, mul_one]
  -- Second sum: `parentAct3 L` maps `S2` 3-to-1 onto `S8` via `(w, r) ↦ oddLift3 L w r`!
  have hsum2 : ∑ v ∈ S2, πB (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3) =
      ∑ w ∈ S8, πB w * pActB γ L w := by
    have hbij : ∑ v ∈ S2, πB (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3) =
        ∑ p ∈ S8 ×ˢ Finset.range 3, πB p.1 * (pActB γ L p.1 / 3) := by
      symm
      refine Finset.sum_nbij (fun p => oddLift3 L p.1 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range, S8, Finset.mem_filter] at hp
        have hwAct : p.1 ∈ Act3 L := by
          rw [mem_Act3_iff_b34]; exact ⟨(mem_U3_iff_b34.mp hp.1.1).1, Or.inr hp.1.2⟩
        simp only [S2, Finset.mem_filter]
        refine ⟨oddLift3_mem_U3_b34 hL hwAct hp.2, ?_⟩
        have hne2 : p.1 % 9 ≠ 2 := by omega
        rw [oddLift3_mod3_b34 hL hwAct]; simp only [hne2, ↓reduceIte]
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, S8, Finset.mem_filter] at hp1 hp2
        have hw1 : p1.1 ∈ Act3 L :=
          mem_Act3_iff_b34.mpr ⟨(mem_U3_iff_b34.mp hp1.1.1).1, Or.inr hp1.1.2⟩
        have hw2 : p2.1 ∈ Act3 L :=
          mem_Act3_iff_b34.mpr ⟨(mem_U3_iff_b34.mp hp2.1.1).1, Or.inr hp2.1.2⟩
        have hfst : p1.1 = p2.1 := by
          have := congrArg (parentAct3 L) heq
          rwa [parentAct3_oddLift3_b34 hL hw1 hp1.2, parentAct3_oddLift3_b34 hL hw2 hp2.2] at this
        have hsnd : p1.2 = p2.2 := by
          dsimp only at heq
          rw [hfst] at heq
          unfold oddLift3 at heq
          have hMpos : 0 < 3 ^ (L - 1) := pow_pos (by decide) _
          have hmul : p1.2 * 3 ^ (L - 1) = p2.2 * 3 ^ (L - 1) := Nat.add_left_cancel heq
          exact Nat.eq_of_mul_eq_mul_right hMpos hmul
        exact Prod.ext hfst hsnd
      · intro v hv
        simp only [S2, Finset.mem_coe, Finset.mem_filter] at hv
        obtain ⟨hwAct, hiff, r, hr, hlift⟩ := oddLift3_of_parentAct3_b34 hL hv.1
        refine ⟨(parentAct3 L v, r), ?_, hlift⟩
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, S8, Finset.mem_filter]
        exact ⟨⟨Finset.mem_of_mem_filter _ hwAct, hiff.mp hv.2⟩, hr⟩
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range, S8, Finset.mem_filter] at hp
        have hwAct : p.1 ∈ Act3 L :=
          mem_Act3_iff_b34.mpr ⟨(mem_U3_iff_b34.mp hp.1.1).1, Or.inr hp.1.2⟩
        rw [parentAct3_oddLift3_b34 hL hwAct hp.2]
    rw [hbij, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  linarith only [hpart, hS2_eq, hsum1, hsum2]

/-- **Theorem 2 (First Unconditional Continuous-Ray `5x + 1` Super-Eigenvalue `∀ γ ≤ 8/17`,
Universal Odd-`q` `L^∞` Criticality & `u = 3^L - 1` Blowup, and Universal All-`L` `P_B` `mod 9`
Stationary Jump-Rate Identity)**:
1. **Unconditional Zero-Table Continuous-Ray `5x + 1` Super-Eigenvalue (`∀ γ ≤ 8/17`, hence
   `∀ γ ≤ 47/100`)** with uniform `λ = 1001/1000`, contrasted with Stage 618's `3/5` impossibility
   and exact `5x + 1` `L^2` criticality `gammaCritQ 5 = 1 - log 2 / log 5` (`rho2Q 5 (17/20) > 7/5`,
   `rho2Q 5 1 = 5/3`);
2. **Universal Odd-`q` `L^∞` Criticality Law & Exact `3x + 1` `L^∞` Exponential Blowup at `u = 3^L - 1`**:
   `q * pWeightQ q γ > 1 ↔ γ > gammaLInfQ q` (`1 - log_3 2` for `3x + 1`, `1 - log_5 4` for `5x + 1`),
   `perronZ γ L (3^L - 1) ≥ (2 / (2 - p)) * (3 p)^(L - 1)` for all `L ≥ 1`, strictly increasing for
   every `γ ≥ gammaLInfQ 3`, and unbounded (`¬ ∃ C, ∀ L ≥ 2, ∀ u ∈ U_3(L), perronZ γ L u ≤ C`)
   for EVERY `γ > gammaLInfQ 3`;
3. **Universal All-`L` (`∀ L ≥ 2, ∀ γ`) Exact `P_B` `mod 9` Stationary Jump-Rate Identity**:
   `2 * ∑_{u % 3 = 1} πB u + ∑_{u % 9 = 8} πB u * pActB γ L u = 1`, forcing
   `∑_{u % 3 = 1} πB u < 1/2 < ∑_{u % 3 = 2} πB u` STRICTLY for ALL `L ≥ 2, ∀ γ : ℝ`! -/
theorem unconditional_five_x_plus_one_continuous_ray_linf_criticality_and_all_L_pb_mod9_identity :
    ((∀ γ : ℝ, γ ≤ 8 / 17 →
        ∃ y : ℕ → ℝ, (∀ u ∈ U5 2, 0 < y u) ∧
          ∀ u ∈ U5 2, (1001 / 1000 : ℝ) * y u ≤ bellmanOp5 2 γ geomMean5 y u) ∧
      (∀ γ : ℝ, γ ≤ 47 / 100 →
        ∃ y : ℕ → ℝ, (∀ u ∈ U5 2, 0 < y u) ∧
          ∀ u ∈ U5 2, (1001 / 1000 : ℝ) * y u ≤ bellmanOp5 2 γ geomMean5 y u) ∧
      (¬ ∃ y : ℕ → ℝ, (∀ u ∈ U5 2, 0 < y u) ∧
        ∀ u ∈ U5 2, y u ≤ bellmanOp5 2 ((3 : ℝ) / 5) geomMean5 y u) ∧
      ((∀ γ : ℝ, rho2Q 5 γ < 1 ↔ γ < gammaCritQ 5) ∧
        (7 / 5 : ℝ) < rho2Q 5 (17 / 20) ∧ rho2Q 5 1 = 5 / 3)) ∧
    ((∀ (q : ℕ), 3 ≤ q → ∀ γ : ℝ,
        ((q : ℝ) * pWeightQ q γ > 1 ↔ γ > gammaLInfQ q) ∧
        (q : ℝ) * pWeightQ q (gammaLInfQ q) = 1) ∧
      (∀ γ : ℝ,
        (∀ L : ℕ, 1 ≤ L →
          (2 / (2 - pWeightQ 3 γ)) * (3 * pWeightQ 3 γ) ^ (L - 1) ≤ perronZ γ L (3 ^ L - 1)) ∧
        (∀ L : ℕ, 1 ≤ L →
          (3 * pWeightQ 3 γ) * perronZ γ L (3 ^ L - 1) < perronZ γ (L + 1) (3 ^ (L + 1) - 1)) ∧
        (gammaLInfQ 3 ≤ γ → ∀ L : ℕ, 1 ≤ L →
          perronZ γ L (3 ^ L - 1) < perronZ γ (L + 1) (3 ^ (L + 1) - 1)) ∧
        (gammaLInfQ 3 < γ → ¬ ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ u ∈ U3 L, perronZ γ L u ≤ C))) ∧
    (∀ (L : ℕ), 2 ≤ L → ∀ (γ : ℝ),
      (∀ πB : ℕ → ℝ, ∑ u ∈ U3 L, πB u = 1 → (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) →
        2 * (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), πB u) +
          (∑ u ∈ (U3 L).filter (fun u => u % 9 = 8), πB u * pActB γ L u) = 1) ∧
      (∃ πB : ℕ → ℝ, (∀ u ∈ U3 L, 0 < πB u) ∧ ∑ u ∈ U3 L, πB u = 1 ∧
        (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) ∧
        2 * (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), πB u) +
          (∑ u ∈ (U3 L).filter (fun u => u % 9 = 8), πB u * pActB γ L u) = 1 ∧
        ∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), πB u < 1 / 2 ∧
        1 / 2 < ∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), πB u)) := by
  have h5_rho_85 : (7 / 5 : ℝ) < rho2Q 5 (17 / 20) := by
    have hph := (universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 5 (by decide) (17 / 20)).2.2.2.1
    rw [hph]
    norm_num only
    have hpow_pos : (0 : ℝ) < (5 : ℝ) ^ ((3 : ℝ) / 20) := Real.rpow_pos_of_pos (by norm_num) _
    have hden_pos : (0 : ℝ) < 1 + 2 * (5 : ℝ) ^ ((3 : ℝ) / 20) := by linarith only [hpow_pos]
    rw [lt_div_iff₀ hden_pos]
    have h5lt : (5 : ℝ) ^ ((3 : ℝ) / 20) < 9 / 7 := by
      have hpow20 : ((5 : ℝ) ^ ((3 : ℝ) / 20)) ^ 20 < (9 / 7 : ℝ) ^ 20 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
        have hexp : ((3 : ℝ) / 20) * ((20 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        norm_num
      by_contra hge
      have hle : (9 / 7 : ℝ) ≤ (5 : ℝ) ^ ((3 : ℝ) / 20) := le_of_not_gt hge
      have hpow_le : (9 / 7 : ℝ) ^ 20 ≤ ((5 : ℝ) ^ ((3 : ℝ) / 20)) ^ 20 :=
        pow_le_pow_left₀ (by norm_num) hle 20
      linarith only [hpow20, hpow_le]
    linarith only [h5lt]
  have h5_rho_1 : rho2Q 5 1 = 5 / 3 := by
    have hph := (universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 5 (by decide) 1).2.2.2.1
    rw [hph]; norm_num
  refine ⟨⟨fun γ hγ => five_x_plus_one_continuous_ray_cert_b34 γ hγ,
      fun γ hγ => five_x_plus_one_continuous_ray_cert_b34 γ (by linarith only [hγ]),
      brutal_5x_plus_1_geom_mean_bellman_pass_at_45_vs_impossibility_at_60.2.2.2.2,
      ⟨fun γ => (universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 5 (by decide) γ).2.2.2.2,
        h5_rho_85, h5_rho_1⟩⟩,
    ⟨fun q hq γ => universal_linf_criticality_b34 q hq γ, ?_⟩, ?_⟩
  · intro γ
    have hb := perronZ_minus_one_blowup_b34 γ
    refine ⟨hb.1, hb.2.1, ?_, hb.2.2⟩
    intro hge L hL
    have h3p_ge1 : 1 ≤ 3 * pWeightQ 3 γ := by
      have hcrit := universal_linf_criticality_b34 3 (by decide) γ
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact le_of_eq hcrit.2.symm
      · exact le_of_lt (hcrit.1.mpr hlt)
    have hpos : 0 < perronZ γ L (3 ^ L - 1) := by
      have hmem : 3 ^ L - 1 ∈ U3 L := by
        rw [mem_U3_iff_b34]
        have hpos3 : 0 < 3 ^ L := pow_pos (by decide) L
        rcases three_dvd_three_pow_b34 hL with ⟨k, hk⟩
        exact ⟨by omega, by omega⟩
      exact perronZ_pos_b34 γ hL hmem
    have h1 : perronZ γ L (3 ^ L - 1) ≤ (3 * pWeightQ 3 γ) * perronZ γ L (3 ^ L - 1) := by
      nlinarith only [h3p_ge1, hpos]
    exact lt_of_le_of_lt h1 (hb.2.1 L hL)
  · intro L hL γ
    refine ⟨fun πB hsum hstat => all_L_pb_mod9_stationary_identity_b34 hL γ hsum hstat, ?_⟩
    obtain ⟨πB, hpos, hsum, hstat, _, _, _⟩ :=
      (unconditional_pb_excursion_factorization_strictly_positive_stationary_and_exact_poisson L hL γ).2.2
    have hid := all_L_pb_mod9_stationary_identity_b34 hL γ hsum hstat
    have h8_mem : 8 ∈ (U3 L).filter (fun u => u % 9 = 8) := by
      simp only [Finset.mem_filter, mem_U3_iff_b34]
      have h9le : 9 ≤ 3 ^ L := by
        calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ L := pow_le_pow_right₀ (by decide) hL
      exact ⟨⟨by omega, by decide⟩, by decide⟩
    have hr8_pos : 0 < ∑ u ∈ (U3 L).filter (fun u => u % 9 = 8), πB u * pActB γ L u := by
      have hsingle := Finset.single_le_sum
        (f := fun u => πB u * pActB γ L u)
        (fun u hu => by
          simp only [Finset.mem_filter] at hu
          have huAct : u ∈ Act3 L :=
            mem_Act3_iff_b34.mpr ⟨(mem_U3_iff_b34.mp hu.1).1, Or.inr hu.2⟩
          exact le_of_lt (mul_pos (hpos u hu.1) (pActB_pos_of_act_b34 γ hL huAct)))
        h8_mem
      have h8Act : 8 ∈ Act3 L := by
        simp only [Finset.mem_filter] at h8_mem
        exact mem_Act3_iff_b34.mpr ⟨(mem_U3_iff_b34.mp h8_mem.1).1, Or.inr (by decide)⟩
      have h8pos : 0 < πB 8 * pActB γ L 8 :=
        mul_pos (hpos 8 (Finset.mem_of_mem_filter _ h8_mem)) (pActB_pos_of_act_b34 γ hL h8Act)
      linarith only [hsingle, h8pos]
    have hpart : ∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), πB u +
        ∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), πB u = 1 := by
      have hunion : (U3 L).filter (fun u => u % 3 = 1) ∪ (U3 L).filter (fun u => u % 3 = 2) = U3 L := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, mem_U3_iff_b34]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; omega
      have hdisj : Disjoint ((U3 L).filter (fun u => u % 3 = 1)) ((U3 L).filter (fun u => u % 3 = 2)) := by
        rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      rw [← Finset.sum_union hdisj, hunion, hsum]
    refine ⟨πB, hpos, hsum, hstat, hid, by linarith only [hid, hr8_pos], by linarith only [hid, hr8_pos, hpart]⟩

/-! ============================================================================================
    §3. `[MJ3B]` + `[MK3B]` Exact `3`-Line Dual-Walk First-Split Renewal Identity &
    Exact `10/21` Uncorrelated `h_1`-Benchmark
    ============================================================================================ -/

private lemma four_pow_three_pow_sub_one_dvd_b34 (N : ℕ) : 3 ^ (N + 1) ∣ 4 ^ (3 ^ N) - 1 := by
  induction N with
  | zero => decide
  | succ N ih =>
    rcases ih with ⟨c, hc⟩
    have hge1 : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
    have h4eq : 4 ^ (3 ^ N) = 1 + 3 ^ (N + 1) * c := by omega
    have hpow : 4 ^ (3 ^ (N + 1)) = (4 ^ (3 ^ N)) ^ 3 := by
      rw [pow_succ, pow_mul]
    have hexp : (1 + 3 ^ (N + 1) * c) ^ 3 - 1 =
        3 ^ (N + 2) * (c + 3 ^ (N + 1) * c ^ 2 + 3 ^ (2 * N + 1) * c ^ 3) := by
      have h1 : (1 + 3 ^ (N + 1) * c) ^ 3 =
          1 + 3 ^ (N + 2) * (c + 3 ^ (N + 1) * c ^ 2 + 3 ^ (2 * N + 1) * c ^ 3) := by
        have h3a : 3 ^ (N + 2) = 3 * 3 ^ (N + 1) := by rw [pow_succ']
        have h3b : 3 ^ (N + 2) * 3 ^ (2 * N + 1) = (3 ^ (N + 1)) ^ 3 := by
          rw [← pow_add, ← pow_mul]
          congr 1; omega
        calc (1 + 3 ^ (N + 1) * c) ^ 3
            = 1 + 3 * 3 ^ (N + 1) * c + 3 * (3 ^ (N + 1)) ^ 2 * c ^ 2 + (3 ^ (N + 1)) ^ 3 * c ^ 3 := by ring
          _ = 1 + 3 ^ (N + 2) * c + (3 ^ (N + 2) * 3 ^ (N + 1)) * c ^ 2 +
              (3 ^ (N + 2) * 3 ^ (2 * N + 1)) * c ^ 3 := by
                rw [← h3b, h3a]; ring
          _ = 1 + 3 ^ (N + 2) * (c + 3 ^ (N + 1) * c ^ 2 + 3 ^ (2 * N + 1) * c ^ 3) := by ring
      omega
    rw [hpow, h4eq, hexp]
    exact dvd_mul_right _ _

private lemma t4Map3_iterate_eq_b34 (N r : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[r] y = (4 : ZMod (3 ^ N)) ^ r * y + (((4 ^ r - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold t4Map3
    have hdiv : 3 ∣ 4 ^ r - 1 := by
      have hmod : ∀ m : ℕ, 4 ^ m % 3 = 1 := by
        intro m; induction m with
        | zero => decide
        | succ k hk => rw [pow_succ, Nat.mul_mod, hk]
      have hmr := hmod r
      have hge : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by decide)
      omega
    have hstep : 4 * ((4 ^ r - 1) / 3) + 1 = (4 ^ (r + 1) - 1) / 3 := by
      rcases hdiv with ⟨m, hm⟩
      have hge1 : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by decide)
      have h4r : 4 ^ r = 3 * m + 1 := by omega
      have h4s : 4 ^ (r + 1) - 1 = 3 * (4 * m + 1) := by rw [pow_succ, h4r]; omega
      rw [hm, h4s, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    rw [← hstep]
    push_cast
    rw [pow_succ']
    ring

private lemma t4Map3_iterate_period_b34 (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map3 N)^[3 ^ N] y = y := by
  rw [t4Map3_iterate_eq_b34]
  obtain ⟨c, hc⟩ := four_pow_three_pow_sub_one_dvd_b34 N
  have hge1 : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
  have hpow3 : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
  have hdiv3 : (4 ^ (3 ^ N) - 1) / 3 = 3 ^ N * c := by
    rw [hc, hpow3, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have h30 : (3 : ZMod (3 ^ N)) ^ N = 0 := by
    have h := ZMod.natCast_self (3 ^ N)
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have h4pow : ((4 ^ (3 ^ N) : ℕ) : ZMod (3 ^ N)) = 1 := by
    have hEq : 4 ^ (3 ^ N) = 1 + 3 ^ N * (3 * c) := by
      have hmul : 3 * 3 ^ N * c = 3 ^ N * (3 * c) := by ring
      rw [hpow3, hmul] at hc; omega
    rw [hEq]; push_cast; rw [h30]; ring
  have h4cast : (4 : ZMod (3 ^ N)) ^ (3 ^ N) = 1 := by
    simpa [Nat.cast_pow] using h4pow
  rw [h4cast, one_mul, hdiv3]
  push_cast; rw [h30]; ring

private lemma resolventP3_eq_tsum_b34 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ N)) :
    Summable (fun d : ℕ => (q ^ 2) ^ d * f ((t4Map3 N)^[d] y)) ∧
    resolventP3 q N f y = ∑' d : ℕ, (q ^ 2) ^ d * f ((t4Map3 N)^[d] y) := by
  set r : ℝ := q ^ 2
  have hr0 : 0 ≤ r := sq_nonneg q
  have hr1 : r < 1 := by nlinarith only [hq0, hq1]
  set M : ℝ := ∑ x : ZMod (3 ^ N), |f x|
  have hM_bound : ∀ z : ZMod (3 ^ N), |f z| ≤ M := fun z =>
    Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
  have hsum : Summable (fun d : ℕ => r ^ d * f ((t4Map3 N)^[d] y)) := by
    refine Summable.of_norm_bounded (g := fun d : ℕ => M * r ^ d)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left M) fun d => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 d)]
    have hle := mul_le_mul_of_nonneg_left (hM_bound ((t4Map3 N)^[d] y)) (pow_nonneg hr0 d)
    linarith only [hle]
  refine ⟨hsum, ?_⟩
  have hsplit := hsum.sum_add_tsum_nat_add (3 ^ N)
  have hshift : (∑' d : ℕ, r ^ (d + 3 ^ N) * f ((t4Map3 N)^[d + 3 ^ N] y)) =
      r ^ (3 ^ N) * ∑' d : ℕ, r ^ d * f ((t4Map3 N)^[d] y) := by
    rw [← tsum_mul_left]
    congr 1; funext d
    rw [Function.iterate_add_apply, t4Map3_iterate_period_b34, pow_add]
    ring
  rw [hshift] at hsplit
  have hden_pos : 0 < 1 - r ^ (3 ^ N) := by
    have hp : r ^ (3 ^ N) < 1 := pow_lt_one₀ hr0 hr1 (ne_of_gt (pow_pos (by decide : 0 < 3) N))
    linarith only [hp]
  have hden_ne : 1 - r ^ (3 ^ N) ≠ 0 := ne_of_gt hden_pos
  unfold resolventP3
  change (1 - r ^ (3 ^ N))⁻¹ * ∑ j ∈ Finset.range (3 ^ N), r ^ j * f ((t4Map3 N)^[j] y) = _
  field_simp [hden_ne]
  linarith only [hsplit]

private lemma branchEmbThree_bij_b34 (v L : ℕ) :
    let act : Finset (ZMod (3 ^ (L + 1))) := Finset.univ.filter (fun y => (2 ^ v * y.val) % 3 = 1)
    (∀ x : ZMod (3 ^ L), branchEmbThree v L x ∈ act) ∧
    (∀ x1 x2 : ZMod (3 ^ L), branchEmbThree v L x1 = branchEmbThree v L x2 → x1 = x2) ∧
    (∀ y ∈ act, ∃ x : ZMod (3 ^ L), branchEmbThree v L x = y) ∧
    (∀ x : ZMod (3 ^ L),
      ((((2 : ZMod (3 ^ (L + 1))) ^ v * branchEmbThree v L x - 1).val / 3 : ℕ) : ZMod (3 ^ L)) = x) := by
  have h2inv : (2 : ZMod (3 ^ (L + 1))) * inv2OddPow 3 (L + 1) (by decide) = 1 := by
    unfold inv2OddPow
    have hu := isUnit_two_zmod_odd_pow 3 (L + 1) (by decide)
    have h := hu.unit.val_inv
    rwa [hu.unit_spec] at h
  have hmul : ∀ x : ZMod (3 ^ L),
      (2 : ZMod (3 ^ (L + 1))) ^ v * branchEmbThree v L x =
        ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (L + 1))) := by
    intro x
    unfold branchEmbThree branchEmbQ
    rw [← mul_assoc, ← mul_pow, h2inv, one_pow, one_mul]
  have hsub : ∀ x : ZMod (3 ^ L),
      (2 : ZMod (3 ^ (L + 1))) ^ v * branchEmbThree v L x - 1 =
        ((3 * x.val : ℕ) : ZMod (3 ^ (L + 1))) := by
    intro x; rw [hmul x]; push_cast; ring
  have hlt3 : ∀ x : ZMod (3 ^ L), 3 * x.val < 3 ^ (L + 1) := by
    intro x
    have : NeZero (3 ^ L) := ⟨ne_of_gt (pow_pos (by decide) L)⟩
    have hx := ZMod.val_lt x
    rw [pow_succ']; omega
  have hleft : ∀ x : ZMod (3 ^ L),
      ((((2 : ZMod (3 ^ (L + 1))) ^ v * branchEmbThree v L x - 1).val / 3 : ℕ) : ZMod (3 ^ L)) = x := by
    intro x
    have : NeZero (3 ^ (L + 1)) := ⟨ne_of_gt (pow_pos (by decide) _)⟩
    rw [hsub x, ZMod.val_natCast_of_lt (hlt3 x), Nat.mul_div_cancel_left _ (by decide),
      ZMod.natCast_zmod_val]
  refine ⟨?_, ?_, ?_, hleft⟩
  · intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : NeZero (3 ^ (L + 1)) := ⟨ne_of_gt (pow_pos (by decide) _)⟩
    have hval := congrArg (fun z : ZMod (3 ^ (L + 1)) => z.val % 3) (hmul x)
    have hLval : ((2 : ZMod (3 ^ (L + 1))) ^ v * branchEmbThree v L x).val % 3 =
        (2 ^ v * (branchEmbThree v L x).val) % 3 := by
      have hcast : (2 : ZMod (3 ^ (L + 1))) ^ v * branchEmbThree v L x =
          ((2 ^ v * (branchEmbThree v L x).val : ℕ) : ZMod (3 ^ (L + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 (by omega))]
    rw [hLval, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 (by omega))] at hval
    omega
  · intro x1 x2 heq
    have := congrArg (fun y : ZMod (3 ^ (L + 1)) =>
      ((((2 : ZMod (3 ^ (L + 1))) ^ v * y - 1).val / 3 : ℕ) : ZMod (3 ^ L))) heq
    rwa [hleft x1, hleft x2] at this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    set w : ZMod (3 ^ (L + 1)) := (2 : ZMod (3 ^ (L + 1))) ^ v * y - 1
    have : NeZero (3 ^ (L + 1)) := ⟨ne_of_gt (pow_pos (by decide) _)⟩
    have hw3 : w.val % 3 = 0 := by
      have h1 : w + 1 = ((2 ^ v * y.val : ℕ) : ZMod (3 ^ (L + 1))) := by
        dsimp only [w]; push_cast; rw [ZMod.natCast_zmod_val]; ring
      have hv := congrArg (fun z : ZMod (3 ^ (L + 1)) => z.val % 3) h1
      have hw1 : (w + 1).val % 3 = (w.val + 1) % 3 := by
        have hc : w + 1 = ((w.val + 1 : ℕ) : ZMod (3 ^ (L + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 (by omega))]
      rw [hw1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 (by omega))] at hv
      omega
    set x : ZMod (3 ^ L) := ((w.val / 3 : ℕ) : ZMod (3 ^ L))
    have hxval : x.val = w.val / 3 := by
      have hlt : w.val / 3 < 3 ^ L := by
        have hwl := ZMod.val_lt w
        have hpow : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
        omega
      have : NeZero (3 ^ L) := ⟨ne_of_gt (pow_pos (by decide : 0 < 3) L)⟩
      exact ZMod.val_natCast_of_lt hlt
    refine ⟨x, ?_⟩
    have hmul_eq : (2 : ZMod (3 ^ (L + 1))) ^ v * branchEmbThree v L x =
        (2 : ZMod (3 ^ (L + 1))) ^ v * y := by
      rw [hmul x, hxval]
      have h3w : 3 * (w.val / 3) = w.val := by omega
      rw [h3w]; push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [w]; ring
    have hcancel := congrArg (fun z => (inv2OddPow 3 (L + 1) (by decide)) ^ v * z) hmul_eq
    have hinv2 : inv2OddPow 3 (L + 1) (by decide) * (2 : ZMod (3 ^ (L + 1))) = 1 := by
      rw [mul_comm, h2inv]
    simpa only [← mul_assoc, ← mul_pow, hinv2, one_pow, one_mul] using hcancel

private lemma sum_liftEP3_sq_b34 (v_min : ℕ) (p : ℝ) (L : ℕ) (U : ZMod (3 ^ L) → ℝ) :
    ∑ y : ZMod (3 ^ (L + 1)), (liftEP3 v_min p L U y) ^ 2 =
      (9 * p ^ 2 * (1 + (1 - p) ^ 2)) * ∑ x : ZMod (3 ^ L), (U x) ^ 2 := by
  set SA : Finset (ZMod (3 ^ (L + 1))) := Finset.univ.filter (fun y => (2 ^ v_min * y.val) % 3 = 1)
  set SB : Finset (ZMod (3 ^ (L + 1))) := Finset.univ.filter (fun y => (2 ^ (v_min + 1) * y.val) % 3 = 1)
  have h2pow_mod3 : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
    induction v_min with
    | zero => left; decide
    | succ k ih => rcases ih with h | h <;> rw [pow_succ, Nat.mul_mod, h] <;> decide
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro y hA hB
    simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    have hpow : (2 ^ (v_min + 1) * y.val) % 3 = (2 * (2 ^ v_min * y.val)) % 3 := by
      rw [pow_succ']; ring_nf
    rw [hpow, Nat.mul_mod, hA] at hB
    omega
  have hsplit : ∑ y : ZMod (3 ^ (L + 1)), (liftEP3 v_min p L U y) ^ 2 =
      (∑ y ∈ SA, (liftEP3 v_min p L U y) ^ 2) + (∑ y ∈ SB, (liftEP3 v_min p L U y) ^ 2) := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
    simp only [Finset.mem_union, SA, SB, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hnot
    have hy0 : y.val % 3 = 0 := by
      have hpow : (2 ^ (v_min + 1) * y.val) % 3 = (2 * ((2 ^ v_min * y.val) % 3)) % 3 := by
        have h1 : 2 ^ (v_min + 1) * y.val = 2 * (2 ^ v_min * y.val) := by rw [pow_succ']; ring
        rw [h1, Nat.mul_mod, Nat.mul_mod 2, Nat.mod_mod]
      rw [hpow] at hnot
      have hm1 : (2 ^ v_min * y.val) % 3 = ((2 ^ v_min % 3) * (y.val % 3)) % 3 := Nat.mul_mod _ _ _
      rcases h2pow_mod3 with h | h <;> rw [h] at hm1 <;> omega
    unfold liftEP3
    simp only [hy0, ↓reduceIte]; norm_num
  have hsumA : ∑ y ∈ SA, (liftEP3 v_min p L U y) ^ 2 = (3 * p) ^ 2 * ∑ x : ZMod (3 ^ L), (U x) ^ 2 := by
    rw [Finset.mul_sum]
    symm
    have hbij := branchEmbThree_bij_b34 v_min L
    refine Finset.sum_nbij (branchEmbThree v_min L)
      (fun x _ => hbij.1 x) (fun x1 _ x2 _ h => hbij.2.1 x1 x2 h)
      (fun y hy => by
        obtain ⟨x, hx⟩ := hbij.2.2.1 y (Finset.mem_coe.mp hy)
        exact ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x), hx⟩)
      (fun x _ => ?_)
    have hmem := hbij.1 x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hyne : (branchEmbThree v_min L x).val % 3 ≠ 0 := by
      intro h0
      rw [Nat.mul_mod, h0, mul_zero] at hmem; omega
    unfold liftEP3
    simp only [hyne, hmem, ↓reduceIte]
    rw [hbij.2.2.2 x]; ring
  have hsumB : ∑ y ∈ SB, (liftEP3 v_min p L U y) ^ 2 =
      (3 * p * (1 - p)) ^ 2 * ∑ x : ZMod (3 ^ L), (U x) ^ 2 := by
    rw [Finset.mul_sum]
    symm
    have hbij := branchEmbThree_bij_b34 (v_min + 1) L
    refine Finset.sum_nbij (branchEmbThree (v_min + 1) L)
      (fun x _ => hbij.1 x) (fun x1 _ x2 _ h => hbij.2.1 x1 x2 h)
      (fun y hy => by
        obtain ⟨x, hx⟩ := hbij.2.2.1 y (Finset.mem_coe.mp hy)
        exact ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x), hx⟩)
      (fun x _ => ?_)
    have hmem := hbij.1 x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hyne : (branchEmbThree (v_min + 1) L x).val % 3 ≠ 0 := by
      intro h0
      rw [Nat.mul_mod, h0, mul_zero] at hmem; omega
    have hnotA : (2 ^ v_min * (branchEmbThree (v_min + 1) L x).val) % 3 ≠ 1 := by
      intro h1
      have hpow : (2 ^ (v_min + 1) * (branchEmbThree (v_min + 1) L x).val) % 3 =
          (2 * (2 ^ v_min * (branchEmbThree (v_min + 1) L x).val)) % 3 := by
        rw [pow_succ']; ring_nf
      rw [hpow, Nat.mul_mod, h1] at hmem; omega
    unfold liftEP3
    simp only [hyne, hnotA, ↓reduceIte]
    rw [hbij.2.2.2 x]; ring
  rw [hsplit, hsumA, hsumB]; ring

private lemma exact_renewal_general_f_b34 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) (f : ZMod (3 ^ L) → ℝ) :
    (3 ^ (L + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (L + 1)), (syrStepLP3 v_min p L f y) ^ 2 =
      (3 * p / (2 - p)) * ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L), f x ^ 2) +
      2 * (3 * p / (2 - p)) *
        ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L), f x * (resolventP3 (1 - p) L f x - f x)) := by
  set q := 1 - p
  have hq0 : 0 < q := by linarith only [hp1]
  have hq1 : q < 1 := by linarith only [hp0]
  set F := resolventP3 q L f
  -- Line 1: `(1 - q^4) ∑ F^2 = ∑ f^2 + 2 ∑ f (F - f)` via Stage 637 `exact_p_deformed_t4_resolvent_l2_energy_and_stratum_law.1`!
  have hquad := exact_p_deformed_t4_resolvent_l2_energy_and_stratum_law.1 q hq0 hq1 L f
  have hres_eq : ∀ x : ZMod (3 ^ L), F x - q ^ 2 * F (t4Map3 L x) = f x := by
    intro x
    have hts := resolventP3_eq_tsum_b34 hq0 hq1 L f x
    have hts1 := resolventP3_eq_tsum_b34 hq0 hq1 L f (t4Map3 L x)
    dsimp only [F]
    rw [hts.2, hts1.2]
    have hsp := hts.1.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, one_mul, Function.iterate_zero, id_eq] at hsp
    have hsh : (∑' d : ℕ, (q ^ 2) ^ (d + 1) * f ((t4Map3 L)^[d + 1] x)) =
        q ^ 2 * ∑' d : ℕ, (q ^ 2) ^ d * f ((t4Map3 L)^[d] (t4Map3 L x)) := by
      rw [← tsum_mul_left]
      congr 1; funext d
      rw [Function.iterate_succ_apply, pow_succ']; ring
    rw [hsh] at hsp
    linarith only [hsp]
  have hcross : ∑ x : ZMod (3 ^ L), f x * (F x - f x) =
      q ^ 2 * ∑ x : ZMod (3 ^ L), F (t4Map3 L x) * f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : F x - f x = q ^ 2 * F (t4Map3 L x) := by linarith only [hres_eq x]
    rw [h1]; ring
  have hline1 : (1 - q ^ 4) * ∑ x : ZMod (3 ^ L), F x ^ 2 =
      (∑ x : ZMod (3 ^ L), f x ^ 2) + 2 * ∑ x : ZMod (3 ^ L), f x * (F x - f x) := by
    have hq2ne : 2 * q ^ 2 ≠ 0 := by positivity
    rw [hcross, hquad]
    field_simp [hq2ne]; ring
  -- Line 2: `3^{-(L+1)} ∑ (syrStepLP3 f)^2 = 3 p^2 (1 + q^2) · 3^{-L} ∑ F^2`!
  have hline2 : (3 ^ (L + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (L + 1)), (syrStepLP3 v_min p L f y) ^ 2 =
      (3 * p ^ 2 * (1 + q ^ 2)) * ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L), F x ^ 2) := by
    unfold syrStepLP3
    rw [sum_liftEP3_sq_b34, pow_succ']
    have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
    field_simp [h3ne]; ring
  -- Line 3: `1 - q^4 = p (2 - p) (1 + q^2)` cancels directly!
  have hfac : 1 - q ^ 4 = p * (2 - p) * (1 + q ^ 2) := by dsimp only [q]; ring
  have h1q4_ne : 1 - q ^ 4 ≠ 0 := by
    rw [hfac]; have h2p : 0 < 2 - p := by linarith only [hp1]
    have h1q2 : 0 < 1 + q ^ 2 := by positivity
    positivity
  have h2p_ne : 2 - p ≠ 0 := by linarith only [hp1]
  have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
  rw [hline2]
  have hFsq : ∑ x : ZMod (3 ^ L), F x ^ 2 =
      ((∑ x : ZMod (3 ^ L), f x ^ 2) + 2 * ∑ x : ZMod (3 ^ L), f x * (F x - f x)) / (1 - q ^ 4) := by
    rw [eq_div_iff h1q4_ne]; linarith only [hline1]
  rw [hFsq, hfac]
  field_simp [h2p_ne, h3ne, ne_of_gt hp0]

private lemma renewal_series_eq_b34 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (L : ℕ)
    (f : ZMod (3 ^ L) → ℝ) :
    (3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L), f x * (resolventP3 (1 - p) L f x - f x) =
      ∑' d : ℕ, ((1 - p) ^ 2) ^ (d + 1) *
        ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L), f x * f ((t4Map3 L)^[d + 1] x)) := by
  set q := 1 - p
  have hq0 : 0 < q := by linarith only [hp1]
  have hq1 : q < 1 := by linarith only [hp0]
  have hterm : ∀ x : ZMod (3 ^ L),
      Summable (fun d : ℕ => f x * ((q ^ 2) ^ (d + 1) * f ((t4Map3 L)^[d + 1] x))) ∧
      f x * (resolventP3 q L f x - f x) =
        ∑' d : ℕ, f x * ((q ^ 2) ^ (d + 1) * f ((t4Map3 L)^[d + 1] x)) := by
    intro x
    have hts := resolventP3_eq_tsum_b34 hq0 hq1 L f x
    have hsh_sum : Summable (fun d : ℕ => (q ^ 2) ^ (d + 1) * f ((t4Map3 L)^[d + 1] x)) :=
      (summable_nat_add_iff 1).mpr hts.1
    refine ⟨hsh_sum.mul_left (f x), ?_⟩
    rw [tsum_mul_left]
    congr 1
    have hsp := hts.1.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, one_mul, Function.iterate_zero, id_eq] at hsp
    linarith only [hts.2, hsp]
  have hsum_comm : ∑ x : ZMod (3 ^ L), f x * (resolventP3 q L f x - f x) =
      ∑' d : ℕ, ∑ x : ZMod (3 ^ L), f x * ((q ^ 2) ^ (d + 1) * f ((t4Map3 L)^[d + 1] x)) := by
    rw [Finset.sum_congr rfl fun x _ => (hterm x).2]
    exact (Summable.tsum_finsetSum fun x _ => (hterm x).1).symm
  rw [hsum_comm, ← tsum_mul_left]
  congr 1; funext d
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma zmod3_sum_b34 (g : ZMod (3 ^ 1) → ℝ) :
    ∑ x : ZMod (3 ^ 1), g x = g 0 + g 1 + g 2 := by
  have h : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  rw [h]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod (3 ^ 1)) ≠ 1 by decide, show (0 : ZMod (3 ^ 1)) ≠ 2 by decide,
    show (1 : ZMod (3 ^ 1)) ≠ 2 by decide, or_self, not_false_eq_true]
  ring

private lemma hP3_level1_half_vals_b34 :
    hP3 1 (1 / 2 : ℝ) 1 (0 : ZMod (3 ^ 1)) = 0 ∧
    hP3 1 (1 / 2 : ℝ) 1 (1 : ZMod (3 ^ 1)) = 1 ∧
    hP3 1 (1 / 2 : ℝ) 1 (2 : ZMod (3 ^ 1)) = 2 := by
  have h1 := exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.2.2.1
  unfold perronZP3 at h1
  refine ⟨?_, by linarith only [h1.1], by linarith only [h1.2]⟩
  change liftEP3 1 (1 / 2 : ℝ) 0 (resolventP3 (1 - 1 / 2 : ℝ) 0 (hP3 1 (1 / 2 : ℝ) 0)) (0 : ZMod (3 ^ 1)) = 0
  unfold liftEP3; simp

private lemma h1_t4_benchmark_b34 :
    (∀ d : ℕ, (3 ^ 1 : ℝ)⁻¹ *
        ∑ x : ZMod (3 ^ 1), hP3 1 (1 / 2 : ℝ) 1 x * hP3 1 (1 / 2 : ℝ) 1 ((t4Map3 1)^[d] x) =
          if 3 ∣ d then 5 / 3 else 2 / 3) ∧
    (2 * ∑' d : ℕ, ((1 : ℝ) / 4) ^ (d + 1) *
        ((3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1),
          hP3 1 (1 / 2 : ℝ) 1 x * hP3 1 (1 / 2 : ℝ) 1 ((t4Map3 1)^[d + 1] x)) = 10 / 21) ∧
    ((3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1), hP3 1 (1 / 2 : ℝ) 1 x ^ 2 = 5 / 3) ∧
    ((3 ^ 2 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 2), hP3 1 (1 / 2 : ℝ) 2 x ^ 2 = 15 / 7) ∧
    shellL2P3 1 (1 / 2 : ℝ) 1 = 10 / 21 := by
  obtain ⟨h0, h1, h2⟩ := hP3_level1_half_vals_b34
  have ht4_1 : ∀ (d : ℕ) (x : ZMod 3), (t4Map3 1)^[d] x = x + (d : ZMod 3) := by
    intro d
    induction d with
    | zero => intro x; simp
    | succ d ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      unfold t4Map3
      have h4eq : (4 : ZMod 3) = 1 := by decide
      rw [h4eq]; push_cast; ring
  have hcorr : ∀ d : ℕ, (3 ^ 1 : ℝ)⁻¹ *
      ∑ x : ZMod (3 ^ 1), hP3 1 (1 / 2 : ℝ) 1 x * hP3 1 (1 / 2 : ℝ) 1 ((t4Map3 1)^[d] x) =
        if 3 ∣ d then 5 / 3 else 2 / 3 := by
    intro d
    rw [pow_one (3 : ℝ), zmod3_sum_b34]
    simp only [ht4_1]
    have hd_mod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    have hcast_mod : (d : ZMod 3) = ((d % 3 : ℕ) : ZMod 3) := by
      have := Nat.div_add_mod d 3
      conv_lhs => rw [← this]
      have h30 : (3 : ZMod 3) = 0 := by decide
      push_cast; rw [h30]; ring
    rw [hcast_mod]
    rcases hd_mod with hm0 | hm1 | hm2
    · have hdvd3 : 3 ∣ d := Nat.dvd_of_mod_eq_zero hm0
      rw [hm0]; simp only [hdvd3, ↓reduceIte]
      have h00 : (0 : ZMod 3) + 0 = 0 := by decide
      have h10 : (1 : ZMod 3) + 0 = 1 := by decide
      have h20 : (2 : ZMod 3) + 0 = 2 := by decide
      simp only [Nat.cast_zero, h00, h10, h20, h0, h1, h2]; norm_num
    · have hndvd3 : ¬ (3 ∣ d) := by omega
      rw [hm1]; simp only [hndvd3, ↓reduceIte]
      have h01 : (0 : ZMod 3) + 1 = 1 := by decide
      have h11 : (1 : ZMod 3) + 1 = 2 := by decide
      have h21 : (2 : ZMod 3) + 1 = 0 := by decide
      simp only [Nat.cast_one, h01, h11, h21, h0, h1, h2]; norm_num
    · have hndvd3 : ¬ (3 ∣ d) := by omega
      rw [hm2]; simp only [hndvd3, ↓reduceIte]
      have h02 : (0 : ZMod 3) + 2 = 2 := by decide
      have h12 : (1 : ZMod 3) + 2 = 0 := by decide
      have h22 : (2 : ZMod 3) + 2 = 1 := by decide
      simp only [Nat.cast_ofNat, h02, h12, h22, h0, h1, h2]; norm_num
  have hE1 : (3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1), hP3 1 (1 / 2 : ℝ) 1 x ^ 2 = 5 / 3 := by
    rw [pow_one (3 : ℝ), zmod3_sum_b34, h0, h1, h2]; norm_num
  have hF1_eval : 2 * ((3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1),
      hP3 1 (1 / 2 : ℝ) 1 x * (resolventP3 (1 - 1 / 2 : ℝ) 1 (hP3 1 (1 / 2 : ℝ) 1) x -
        hP3 1 (1 / 2 : ℝ) 1 x)) = 10 / 21 := by
    have hres_z3 : ∀ x : ZMod (3 ^ 1), resolventP3 (1 - 1 / 2 : ℝ) 1 (hP3 1 (1 / 2 : ℝ) 1) x =
        (64 / 63 : ℝ) * (hP3 1 (1 / 2 : ℝ) 1 x + (1 / 4 : ℝ) * hP3 1 (1 / 2 : ℝ) 1 (x + 1) +
          (1 / 16 : ℝ) * hP3 1 (1 / 2 : ℝ) 1 (x + 2)) := by
      intro x
      unfold resolventP3
      simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht4_1]
      have h00 : x + (0 : ZMod (3 ^ 1)) = x := by ring
      rw [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h00]; norm_num
    rw [pow_one (3 : ℝ), zmod3_sum_b34, hres_z3 0, hres_z3 1, hres_z3 2]
    have e01 : (0 : ZMod 3) + 1 = 1 := by decide
    have e02 : (0 : ZMod 3) + 2 = 2 := by decide
    have e11 : (1 : ZMod 3) + 1 = 2 := by decide
    have e12 : (1 : ZMod 3) + 2 = 0 := by decide
    have e21 : (2 : ZMod 3) + 1 = 0 := by decide
    have e22 : (2 : ZMod 3) + 2 = 1 := by decide
    rw [e01, e02, e11, e12, e21, e22, h0, h1, h2]
    norm_num
  have htsum_10_21 : 2 * ∑' d : ℕ, ((1 : ℝ) / 4) ^ (d + 1) *
      ((3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1),
        hP3 1 (1 / 2 : ℝ) 1 x * hP3 1 (1 / 2 : ℝ) 1 ((t4Map3 1)^[d + 1] x)) = 10 / 21 := by
    have hr := renewal_series_eq_b34 (p := 1 / 2) (by norm_num) (by norm_num) 1 (hP3 1 (1 / 2 : ℝ) 1)
    have hq2 : ((1 - (1 / 2 : ℝ)) ^ 2 : ℝ) = (1 : ℝ) / 4 := by norm_num
    rw [hq2] at hr
    rw [← hr, hF1_eval]
  have hren1 := exact_renewal_general_f_b34 1 (p := 1 / 2) (by norm_num) (by norm_num) 1 (hP3 1 (1 / 2 : ℝ) 1)
  have hE2 : (3 ^ 2 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 2), hP3 1 (1 / 2 : ℝ) 2 x ^ 2 = 15 / 7 := by
    change (3 ^ (1 + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (1 + 1)), (syrStepLP3 1 (1 / 2 : ℝ) 1 (hP3 1 (1 / 2 : ℝ) 1) y) ^ 2 = 15 / 7
    rw [hren1, hE1]
    have hα : (3 * (1 / 2 : ℝ) / (2 - 1 / 2 : ℝ)) = 1 := by norm_num
    rw [hα, one_mul, mul_one, hF1_eval]; norm_num
  have hshell1 : shellL2P3 1 (1 / 2 : ℝ) 1 = 10 / 21 := by
    have hanova1 := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 1 (1 / 2 : ℝ)
      (by norm_num) (by norm_num) 1).2.2
    have hanova2 := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 1 (1 / 2 : ℝ)
      (by norm_num) (by norm_num) 2).2.2
    rw [Finset.sum_range_succ] at hanova2
    linarith only [hanova1, hanova2, hE1, hE2]
  exact ⟨hcorr, htsum_10_21, hE1, hE2, hshell1⟩

/-- **Theorem 3 (`[MJ3B]` + `[MK3B]` Exact `3`-Line Dual-Walk First-Split Renewal Identity &
Exact `10/21` Uncorrelated `h_1`-Benchmark)**:
1. **Exact `3`-Line Dual-Walk Renewal Identity (`∀ v_min, p ∈ (0, 1), L, f`)**:
   `E_{L+1}[(L_p f)^2] = α(p) E_L[f^2] + 2 α(p) E_L[f (F - f)]` (`α(p) = 3p/(2 - p)`) AND exact
   infinite `T_4`-gap series `E_L[f (F - f)] = ∑' d, (1 - p)^{2(d+1)} E_L[f · (f ∘ T_4^{d+1})]`;
2. **Exact Wall-1 `γ = 1` (`α = 1`) Shell Equivalence & Pillar 3 `l2NormSqZ γ L` Reconciliation**:
   `shellL2P3 v_min (1/2) L = 2 E_L[h_L (F_L - h_L)] = 2 ∑' d, (1/4)^{d+1} E_L[h_L · (h_L ∘ T_4^{d+1})]`
   (`∀ v_min, L`) AND `l2NormSqZ γ (L + 1) = rho2Q 3 γ * l2NormSqZ γ L + (4/3) rho2Q 3 γ E_L[h_L (F_L - h_L)]`
   (`∀ γ, L ≥ 1`);
3. **Exact `[MK3B]` `10/21` Uncorrelated `h_1`-Benchmark (`L = 1, p = 1/2, v_min = 1`)**:
   `E_1[h_1 · (h_1 ∘ T_4^d)] = if 3 ∣ d then 5/3 else 2/3`,
   `2 ∑' d, (1/4)^{d+1} E_1[h_1 · (h_1 ∘ T_4^{d+1})] = 10/21`, `E_1[h_1^2] = 5/3`, `E_2[h_2^2] = 15/7`,
   and `shellL2P3 1 (1/2) 1 = 10/21`! -/
theorem exact_dual_walk_first_split_renewal_identity_and_ten_twenty_firsts_benchmark :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (L : ℕ) (f : ZMod (3 ^ L) → ℝ),
      ((3 ^ (L + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (L + 1)), (syrStepLP3 v_min p L f y) ^ 2 =
        (3 * p / (2 - p)) * ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L), f x ^ 2) +
        2 * (3 * p / (2 - p)) *
          ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L), f x * (resolventP3 (1 - p) L f x - f x))) ∧
      ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L), f x * (resolventP3 (1 - p) L f x - f x) =
        ∑' d : ℕ, ((1 - p) ^ 2) ^ (d + 1) *
          ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L), f x * f ((t4Map3 L)^[d + 1] x)))) ∧
    ((∀ (v_min L : ℕ),
        shellL2P3 v_min (1 / 2 : ℝ) L =
          2 * ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L),
            hP3 v_min (1 / 2 : ℝ) L x *
              (resolventP3 (1 - 1 / 2 : ℝ) L (hP3 v_min (1 / 2 : ℝ) L) x - hP3 v_min (1 / 2 : ℝ) L x)) ∧
        shellL2P3 v_min (1 / 2 : ℝ) L =
          2 * ∑' d : ℕ, ((1 : ℝ) / 4) ^ (d + 1) *
            ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L),
              hP3 v_min (1 / 2 : ℝ) L x * hP3 v_min (1 / 2 : ℝ) L ((t4Map3 L)^[d + 1] x))) ∧
      (∀ (γ : ℝ) (L : ℕ), 1 ≤ L →
        l2NormSqZ γ (L + 1) =
          rho2Q 3 γ * l2NormSqZ γ L +
          (4 / 3 : ℝ) * rho2Q 3 γ *
            ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L),
              hP3 1 (pWeightQ 3 γ) L x *
                (resolventP3 (1 - pWeightQ 3 γ) L (hP3 1 (pWeightQ 3 γ) L) x -
                  hP3 1 (pWeightQ 3 γ) L x)))) ∧
    ((∀ d : ℕ, (3 ^ 1 : ℝ)⁻¹ *
        ∑ x : ZMod (3 ^ 1), hP3 1 (1 / 2 : ℝ) 1 x * hP3 1 (1 / 2 : ℝ) 1 ((t4Map3 1)^[d] x) =
          if 3 ∣ d then 5 / 3 else 2 / 3) ∧
      (2 * ∑' d : ℕ, ((1 : ℝ) / 4) ^ (d + 1) *
        ((3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1),
          hP3 1 (1 / 2 : ℝ) 1 x * hP3 1 (1 / 2 : ℝ) 1 ((t4Map3 1)^[d + 1] x)) = 10 / 21) ∧
      ((3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1), hP3 1 (1 / 2 : ℝ) 1 x ^ 2 = 5 / 3) ∧
      ((3 ^ 2 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 2), hP3 1 (1 / 2 : ℝ) 2 x ^ 2 = 15 / 7) ∧
      shellL2P3 1 (1 / 2 : ℝ) 1 = 10 / 21) := by
  refine ⟨fun v_min p hp0 hp1 L f =>
      ⟨exact_renewal_general_f_b34 v_min hp0 hp1 L f, renewal_series_eq_b34 hp0 hp1 L f⟩,
    ⟨?_, ?_⟩, h1_t4_benchmark_b34⟩
  · intro v_min L
    have hren := exact_renewal_general_f_b34 v_min (p := 1 / 2) (by norm_num) (by norm_num) L
      (hP3 v_min (1 / 2 : ℝ) L)
    have hanovaL := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 v_min (1 / 2 : ℝ)
      (by norm_num) (by norm_num) L).2.2
    have hanovaS := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 v_min (1 / 2 : ℝ)
      (by norm_num) (by norm_num) (L + 1)).2.2
    rw [Finset.sum_range_succ] at hanovaS
    have hα : (3 * (1 / 2 : ℝ) / (2 - 1 / 2 : ℝ)) = 1 := by norm_num
    rw [hα, one_mul, mul_one] at hren
    have hsh : shellL2P3 v_min (1 / 2 : ℝ) L =
        2 * ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L),
          hP3 v_min (1 / 2 : ℝ) L x *
            (resolventP3 (1 - 1 / 2 : ℝ) L (hP3 v_min (1 / 2 : ℝ) L) x - hP3 v_min (1 / 2 : ℝ) L x)) := by
      change (3 ^ (L + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (L + 1)), hP3 v_min (1 / 2 : ℝ) (L + 1) y ^ 2 = _ at hren
      linarith only [hanovaL, hanovaS, hren]
    refine ⟨hsh, ?_⟩
    have hser := renewal_series_eq_b34 (p := 1 / 2) (by norm_num) (by norm_num) L (hP3 v_min (1 / 2 : ℝ) L)
    have hq2 : ((1 - (1 / 2 : ℝ)) ^ 2 : ℝ) = (1 : ℝ) / 4 := by norm_num
    rw [hq2] at hser
    rw [hsh, hser]
  · intro γ L hL
    set p := pWeightQ 3 γ
    have hp := universal_all_odd_q_wavelet_l2_identity_and_phase_transition_law.2.1 3 (by decide) γ
    have hl2_eq : ∀ n : ℕ, 1 ≤ n →
        l2NormSqZ γ n = (2 / 3 : ℝ) * ((3 ^ n : ℝ)⁻¹ * ∑ x : ZMod (3 ^ n), hP3 1 p n x ^ 2) := by
      intro n hn
      have hrec := (one_hypothesis_pure_entropy_zero_table_knockout_and_l2_wavelet_bloch_bridges.2.2.1 γ n hn).2
      have hanova := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 1 p hp.1 hp.2.1 n).2.2
      rw [hrec, ← pWeightQ3_eq_one_sub_b34 γ, hanova]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold shellL2P3 WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold deltaYP3 WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.deltaYP3
      have hproj : projMod3 k x =
          WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.projMod3 k x := rfl
      rw [hP3_637_eq_638_b34, hP3_637_eq_638_b34, hproj]
    rw [hl2_eq (L + 1) (by omega), hl2_eq L hL]
    have hren := exact_renewal_general_f_b34 1 hp.1 hp.2.1 L (hP3 1 p L)
    have hrho : rho2Q 3 γ = 3 * p / (2 - p) := by unfold rho2Q; rfl
    rw [hrho]
    change (2 / 3 : ℝ) * ((3 ^ (L + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (L + 1)),
      (syrStepLP3 1 p L (hP3 1 p L) y) ^ 2) = _
    rw [hren]; ring

/-! ============================================================================================
    §4. `[MK3A]` FORMAL BARRIER `#56` (Exact `mod 3^k` Renewal Cauchy–Schwarz Obstruction) &
    `[MJ3A]` FORMAL BARRIER `#55` (Exact `S_L`-Orbit Averaging Blindness & Conditional-Variance
    Double Falsification)
    ============================================================================================ -/

private lemma shellL2P3_pos_b34 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    0 < shellL2P3 v_min p k := by
  induction k with
  | zero =>
    unfold shellL2P3
    apply mul_pos (inv_pos.mpr (by positivity))
    have hsingle := Finset.single_le_sum (f := fun x : ZMod (3 ^ 1) => deltaYP3 v_min p 0 x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : ZMod (3 ^ 1)))
    have h0 : deltaYP3 v_min p 0 (0 : ZMod (3 ^ 1)) = -1 := by
      unfold deltaYP3
      have hz : hP3 v_min p 1 (0 : ZMod (3 ^ 1)) = 0 := by
        change liftEP3 v_min p 0 (resolventP3 (1 - p) 0 (hP3 v_min p 0)) (0 : ZMod (3 ^ 1)) = 0
        unfold liftEP3; simp
      have h0v : hP3 v_min p 0 (projMod3 0 (0 : ZMod (3 ^ 1))) = 1 := rfl
      rw [hz, h0v]; norm_num
    rw [h0] at hsingle
    linarith only [hsingle]
  | succ k ih =>
    have hnn : 0 ≤ shellL2P3 v_min p (k + 1) := by
      unfold shellL2P3
      exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine lt_of_le_of_ne hnn ?_
    intro hzero
    have hsum0 : ∑ y : ZMod (3 ^ (k + 2)), deltaYP3 v_min p (k + 1) y ^ 2 = 0 := by
      unfold shellL2P3 at hzero
      have hinv : ((3 ^ (k + 2) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
      exact (mul_eq_zero.mp hzero.symm).resolve_left hinv
    have hpt0 : ∀ y : ZMod (3 ^ (k + 2)),
        hP3 v_min p (k + 2) y = hP3 v_min p (k + 1) (projMod3 (k + 1) y) := by
      intro y
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 y (Finset.mem_univ y)
      have hd0 : deltaYP3 v_min p (k + 1) y = 0 := sq_eq_zero_iff.mp hsq
      unfold deltaYP3 at hd0; linarith only [hd0]
    -- Shifting by `3^(k+1)` leaves `projMod3 (k+1)` invariant, so `syrSourceQ` is invariant!
    have hproj_shift : ∀ y : ZMod (3 ^ (k + 2)),
        projMod3 (k + 1) (y + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) = projMod3 (k + 1) y := by
      intro y
      rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
    have hsrc_inv : ∀ y : ZMod (3 ^ (k + 2)),
        syrSourceQ 3 v_min p (k + 1) (hP3 v_min p (k + 1)) (y + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) =
          syrSourceQ 3 v_min p (k + 1) (hP3 v_min p (k + 1)) y := by
      intro y
      have h1 := exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.1 v_min p hp0 hp1
        (k + 1) (hP3 v_min p (k + 1)) (y + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))
      have h2 := exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.1 v_min p hp0 hp1
        (k + 1) (hP3 v_min p (k + 1)) y
      rw [← h1, ← h2]
      change hP3 v_min p (k + 2) (y + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) -
          (1 - p) * hP3 v_min p (k + 2) (2 * (y + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))) =
        hP3 v_min p (k + 2) y - (1 - p) * hP3 v_min p (k + 2) (2 * y)
      rw [hpt0, hpt0, hpt0, hpt0, hproj_shift y]
      have h2sh : projMod3 (k + 1) (2 * (y + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))))) =
          projMod3 (k + 1) (2 * y) := by
        rw [mul_add, map_add, map_mul, map_mul, map_natCast, ZMod.natCast_self, mul_zero, add_zero]
      rw [h2sh]
    -- Apply `hsrc_inv` at `y = branchEmbThree v_min (k + 1) x` to prove `h_{k+1}` is fiber-constant!
    have hshift_hk : ∀ x : ZMod (3 ^ (k + 1)),
        hP3 v_min p (k + 1) (x + ((2 ^ v_min * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
          hP3 v_min p (k + 1) x := by
      intro x
      set y := branchEmbThree v_min (k + 1) x
      set y' := y + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))
      have hbij := branchEmbThree_bij_b34 v_min (k + 1)
      have hy_act : (2 ^ v_min * y.val) % 3 = 1 := by
        have := hbij.1 x; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
      have hy'_act : (2 ^ v_min * y'.val) % 3 = 1 := by
        have : NeZero (3 ^ (k + 2)) := ⟨ne_of_gt (pow_pos (by decide) _)⟩
        have hcast : y' = ((y.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
          dsimp only [y']; push_cast; rw [ZMod.natCast_zmod_val]
        have hm3 : y'.val % 3 = y.val % 3 := by
          rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 (by omega)),
            Nat.add_mod, Nat.mod_eq_zero_of_dvd (three_dvd_three_pow_b34 (by omega)), add_zero, Nat.mod_mod]
        rw [Nat.mul_mod, hm3, ← Nat.mul_mod]; exact hy_act
      have h2inv : (2 : ZMod (3 ^ (k + 2))) * inv2OddPow 3 (k + 2) (by decide) = 1 := by
        unfold inv2OddPow
        have hu := isUnit_two_zmod_odd_pow 3 (k + 2) (by decide)
        have h := hu.unit.val_inv; rwa [hu.unit_spec] at h
      have harg_y : ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) = x :=
        hbij.2.2.2 x
      have harg_y' : ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * y' - 1).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) =
          x + ((2 ^ v_min * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
        have hmul_y : (2 : ZMod (3 ^ (k + 2))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (k + 2))) := by
          dsimp only [y]; unfold branchEmbThree branchEmbQ
          rw [← mul_assoc, ← mul_pow, h2inv, one_pow, one_mul]
        have hsub' : (2 : ZMod (3 ^ (k + 2))) ^ v_min * y' - 1 =
            ((3 * ((x.val + 2 ^ v_min * 3 ^ k) % 3 ^ (k + 1)) : ℕ) : ZMod (3 ^ (k + 2))) := by
          have hpow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
          have h3k2_0 : (3 : ZMod (3 ^ (k + 2))) ^ (k + 2) = 0 := by
            have h := ZMod.natCast_self (3 ^ (k + 2))
            rw [Nat.cast_pow, Nat.cast_ofNat] at h; exact h
          have heq1 : (2 : ZMod (3 ^ (k + 2))) ^ v_min * y' - 1 =
              ((3 * (x.val + 2 ^ v_min * 3 ^ k) : ℕ) : ZMod (3 ^ (k + 2))) := by
            dsimp only [y']
            rw [mul_add, hmul_y]
            push_cast
            rw [pow_succ' (3 : ZMod (3 ^ (k + 2))) k]; ring
          rw [heq1]
          have hdiv := Nat.div_add_mod (x.val + 2 ^ v_min * 3 ^ k) (3 ^ (k + 1))
          have h3eq : 3 * (x.val + 2 ^ v_min * 3 ^ k) =
              3 * ((x.val + 2 ^ v_min * 3 ^ k) % 3 ^ (k + 1)) +
              3 ^ (k + 2) * ((x.val + 2 ^ v_min * 3 ^ k) / 3 ^ (k + 1)) := by
            rw [hpow]; linarith [hdiv]
          rw [h3eq]; push_cast; rw [h3k2_0]; ring
        have : NeZero (3 ^ (k + 2)) := ⟨ne_of_gt (pow_pos (by decide : 0 < 3) _)⟩
        have hlt : 3 * ((x.val + 2 ^ v_min * 3 ^ k) % 3 ^ (k + 1)) < 3 ^ (k + 2) := by
          have hm := Nat.mod_lt (x.val + 2 ^ v_min * 3 ^ k) (pow_pos (by decide : 0 < 3) (k + 1))
          have hpow2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
          omega
        rw [hsub', ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (by decide)]
        have hcast : (((x.val + 2 ^ v_min * 3 ^ k) % 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) =
            ((x.val + 2 ^ v_min * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
          rw [ZMod.natCast_mod]
        rw [hcast]; push_cast; rw [ZMod.natCast_zmod_val]
      have hsrc := hsrc_inv y
      unfold syrSourceQ at hsrc
      have hy'_act' : (2 ^ v_min * (y + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))).val) % 3 = 1 := hy'_act
      simp only [hy'_act', hy_act, ↓reduceIte] at hsrc
      rw [harg_y, harg_y'] at hsrc
      have h3p_ne : (3 : ℝ) * p ≠ 0 := by positivity
      exact mul_left_cancel₀ h3p_ne hsrc
    have hshift_all : ∀ (x : ZMod (3 ^ (k + 1))) (j : ℕ),
        hP3 v_min p (k + 1) (x + ((j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = hP3 v_min p (k + 1) x := by
      have h2m3 : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
        have hall : ∀ m : ℕ, 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
          intro m; induction m with
          | zero => left; decide
          | succ m ihm => rcases ihm with h | h <;> rw [pow_succ, Nat.mul_mod, h] <;> decide
        exact hall v_min
      have h1shift : ∀ x : ZMod (3 ^ (k + 1)),
          hP3 v_min p (k + 1) (x + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = hP3 v_min p (k + 1) x := by
        have h3k1_0 : (3 : ZMod (3 ^ (k + 1))) ^ (k + 1) = 0 := by
          have h := ZMod.natCast_self (3 ^ (k + 1))
          rw [Nat.cast_pow, Nat.cast_ofNat] at h; exact h
        have hmod3k : ∀ (a : ℕ), ((a * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
            (((a % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
          intro a
          have hdiv := Nat.div_add_mod a 3
          have heq : a * 3 ^ k = (a % 3) * 3 ^ k + 3 ^ (k + 1) * (a / 3) := by
            calc a * 3 ^ k = (3 * (a / 3) + a % 3) * 3 ^ k := by rw [hdiv]
              _ = (a % 3) * 3 ^ k + (3 * 3 ^ k) * (a / 3) := by ring
              _ = (a % 3) * 3 ^ k + 3 ^ (k + 1) * (a / 3) := by rw [← pow_succ']
          rw [heq]; push_cast; rw [h3k1_0]; ring
        rcases h2m3 with h1 | h2
        · intro x
          have hs := hshift_hk x
          rw [hmod3k (2 ^ v_min), h1, one_mul] at hs; exact hs
        · intro x
          have hs1 := hshift_hk x
          have hs2 := hshift_hk (x + ((2 ^ v_min * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))))
          have hcomb : hP3 v_min p (k + 1) (x + ((2 ^ v_min * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) +
              ((2 ^ v_min * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = hP3 v_min p (k + 1) x := by
            rw [hs2, hs1]
          rw [add_assoc, ← Nat.cast_add] at hcomb
          have hadd : 2 ^ v_min * 3 ^ k + 2 ^ v_min * 3 ^ k = (2 * 2 ^ v_min) * 3 ^ k := by ring
          rw [hadd, hmod3k (2 * 2 ^ v_min)] at hcomb
          have h4m : (2 * 2 ^ v_min) % 3 = 1 := by rw [Nat.mul_mod, h2]
          rw [h4m, one_mul] at hcomb
          exact hcomb
      intro x j
      induction j with
      | zero => simp
      | succ j ihj =>
        have hadd : ((j + 1) * 3 ^ k : ℕ) = j * 3 ^ k + 3 ^ k := by ring
        rw [hadd, Nat.cast_add, ← add_assoc, h1shift, ihj]
    have hdelta_k : ∀ x : ZMod (3 ^ (k + 1)), deltaYP3 v_min p k x = 0 := by
      intro x
      unfold deltaYP3
      have hmart := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 v_min p hp0 hp1 k).1
        (projMod3 k x)
      unfold avgFiber3 at hmart
      have hfib_eq : ∀ j ∈ Finset.range 3,
          hP3 v_min p (k + 1) ((((projMod3 k x).val + j * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
            hP3 v_min p (k + 1) x := by
        intro j _
        have hx_decomp : x = (((projMod3 k x).val + (x.val / 3 ^ k) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
          have : NeZero (3 ^ k) := ⟨ne_of_gt (pow_pos (by decide : 0 < 3) k)⟩
          have hpv : (projMod3 k x).val = x.val % 3 ^ k := by
            unfold projMod3
            have hcast : (ZMod.castHom ⟨3, pow_succ 3 k⟩ (ZMod (3 ^ k))) x =
                ((x.val : ℕ) : ZMod (3 ^ k)) := by
              rw [← map_natCast (ZMod.castHom ⟨3, pow_succ 3 k⟩ (ZMod (3 ^ k))), ZMod.natCast_zmod_val]
            rw [hcast, ZMod.val_natCast]
          rw [hpv]
          have hdiv := Nat.div_add_mod x.val (3 ^ k)
          have hre : x.val % 3 ^ k + x.val / 3 ^ k * 3 ^ k = x.val := by linarith [mul_comm (3 ^ k) (x.val / 3 ^ k)]
          rw [hre, ZMod.natCast_zmod_val]
        rw [Nat.cast_add, hshift_all]
        conv_rhs => rw [hx_decomp, Nat.cast_add, hshift_all]
      rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmart
      norm_num at hmart
      linarith only [hmart]
    have hshell0 : shellL2P3 v_min p k = 0 := by
      unfold shellL2P3
      simp only [hdelta_k, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero]
    linarith only [ih, hshell0]

private lemma barrier56_renewal_cs_obstruction_b34 :
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ k : ℕ, 0 < shellL2P3 v_min p k) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ) (f : ZMod (3 ^ k) → ℝ),
      renewalQuad3 p k f = (3 ^ (k + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (k + 1)), (syrStepLP3 v_min p k f y) ^ 2) ∧
    (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ k : ℕ, 1 ≤ k →
      (∀ x : ZMod (3 ^ k), x.val % 3 = 0 → hP3 v_min p k x = 0) ∧
      renewalQuad3 p k (hP3 v_min p k) =
        ((3 ^ k : ℝ)⁻¹ * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2) + shellL2P3 v_min p k ∧
      1 < renewalQuad3 p k (hP3 v_min p k) /
          ((3 ^ k : ℝ)⁻¹ * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      let q := 1 - p
      renewalQuad3 p 1 (hP3 1 p 1) / ((3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1), hP3 1 p 1 x ^ 2) =
        3 * (1 - q + q ^ 2) / (1 + q + q ^ 2) ∧
      3 * (1 - q + q ^ 2) / (1 + q + q ^ 2) = 1 + 2 * p ^ 2 / (1 + q + q ^ 2)) := by
  have hquad_eq : ∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ) (f : ZMod (3 ^ k) → ℝ),
      renewalQuad3 p k f = (3 ^ (k + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (k + 1)), (syrStepLP3 v_min p k f y) ^ 2 := by
    intro v_min p hp0 hp1 k f
    rw [exact_renewal_general_f_b34 v_min hp0 hp1 k f]
    unfold renewalQuad3
    have hsum_eq : ∑ x : ZMod (3 ^ k), (2 * resolventP3 (1 - p) k f x - f x) * f x =
        (∑ x : ZMod (3 ^ k), f x ^ 2) + 2 * ∑ x : ZMod (3 ^ k), f x * (resolventP3 (1 - p) k f x - f x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum_eq]; ring
  refine ⟨fun v_min p hp0 hp1 k => shellL2P3_pos_b34 v_min hp0 hp1 k, hquad_eq, ?_, ?_⟩
  · intro v_min p hp0 hp1 k hk
    have hzero_mul3 : ∀ x : ZMod (3 ^ k), x.val % 3 = 0 → hP3 v_min p k x = 0 := by
      rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
      intro x hx
      change liftEP3 v_min p m _ x = 0
      unfold liftEP3; simp only [hx, ↓reduceIte]
    have hren : renewalQuad3 p k (hP3 v_min p k) =
        ((3 ^ k : ℝ)⁻¹ * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2) + shellL2P3 v_min p k := by
      rw [hquad_eq v_min p hp0 hp1 k (hP3 v_min p k)]
      have ha1 := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 v_min p hp0 hp1 k).2.2
      have ha2 := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 v_min p hp0 hp1 (k + 1)).2.2
      rw [Finset.sum_range_succ] at ha2
      change (3 ^ (k + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (k + 1)), hP3 v_min p (k + 1) y ^ 2 = _
      linarith only [ha1, ha2]
    have hEk_pos : 0 < (3 ^ k : ℝ)⁻¹ * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2 := by
      have ha1 := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 v_min p hp0 hp1 k).2.2
      have hnn : 0 ≤ ∑ j ∈ Finset.range k, shellL2P3 v_min p j :=
        Finset.sum_nonneg fun j _ => le_of_lt (shellL2P3_pos_b34 v_min hp0 hp1 j)
      linarith only [ha1, hnn]
    have hgt1 : 1 < renewalQuad3 p k (hP3 v_min p k) /
        ((3 ^ k : ℝ)⁻¹ * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2) := by
      rw [one_lt_div hEk_pos, hren]
      linarith only [shellL2P3_pos_b34 v_min hp0 hp1 k]
    exact ⟨hzero_mul3, hren, hgt1⟩
  · intro p hp0 hp1
    set q := 1 - p
    have hq0 : 0 < q := by linarith only [hp1]
    have hq1 : q < 1 := by linarith only [hp0]
    have hp1_vals : hP3 1 p 1 (0 : ZMod (3 ^ 1)) = 0 ∧
        hP3 1 p 1 (1 : ZMod (3 ^ 1)) = 3 * q / (1 + q) ∧
        hP3 1 p 1 (2 : ZMod (3 ^ 1)) = 3 / (1 + q) := by
      have h1 := exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.2.1 p hp0 hp1
      unfold perronZP3 at h1
      have h2p : 2 - p = 1 + q := by dsimp only [q]; ring
      have h1p : 1 - p = q := rfl
      have h1q_ne' : 1 + q ≠ 0 := by linarith only [hq0]
      rw [h2p, h1p] at h1
      refine ⟨?_, ?_, ?_⟩
      · change liftEP3 1 p 0 (resolventP3 (1 - p) 0 (hP3 1 p 0)) (0 : ZMod (3 ^ 1)) = 0
        unfold liftEP3; simp
      · have ha := h1.1; field_simp [h1q_ne'] at ha ⊢; linarith only [ha]
      · have hb := h1.2.1; field_simp [h1q_ne'] at hb ⊢; linarith only [hb]
    have h1q_pos : 0 < 1 + q := by linarith only [hq0]
    have h1q_ne : 1 + q ≠ 0 := ne_of_gt h1q_pos
    have hE1 : (3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1), hP3 1 p 1 x ^ 2 =
        3 * (1 + q ^ 2) / (1 + q) ^ 2 := by
      rw [pow_one (3 : ℝ), zmod3_sum_b34, hp1_vals.1, hp1_vals.2.1, hp1_vals.2.2]
      field_simp [h1q_ne]; ring
    have ht4_1 : ∀ (d : ℕ) (x : ZMod 3), (t4Map3 1)^[d] x = x + (d : ZMod 3) := by
      intro d; induction d with
      | zero => intro x; simp
      | succ d ih =>
        intro x; rw [Function.iterate_succ_apply', ih]; unfold t4Map3
        have h4eq : (4 : ZMod 3) = 1 := by decide
        rw [h4eq]; push_cast; ring
    have hres_z3 : ∀ x : ZMod 3, resolventP3 q 1 (hP3 1 p 1) x =
        (1 - q ^ 6)⁻¹ * (hP3 1 p 1 x + q ^ 2 * hP3 1 p 1 (x + 1) + q ^ 4 * hP3 1 p 1 (x + 2)) := by
      intro x; unfold resolventP3
      simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht4_1]
      have h00 : x + (0 : ZMod 3) = x := by ring
      rw [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h00]; ring
    have h1q6_pos : 0 < 1 - q ^ 6 := by
      have : q ^ 6 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)
      linarith only [this]
    have h1q6_ne : 1 - q ^ 6 ≠ 0 := ne_of_gt h1q6_pos
    have h1qq_pos : 0 < 1 + q + q ^ 2 := by positivity
    have h1qq_ne : 1 + q + q ^ 2 ≠ 0 := ne_of_gt h1qq_pos
    have h1q2_pos : 0 < 1 + q ^ 2 := by positivity
    have h1q2_ne : 1 + q ^ 2 ≠ 0 := ne_of_gt h1q2_pos
    have hQ1 : renewalQuad3 p 1 (hP3 1 p 1) =
        9 * (1 + q ^ 2) * (1 - q + q ^ 2) / ((1 + q) ^ 2 * (1 + q + q ^ 2)) := by
      unfold renewalQuad3
      rw [pow_one (3 : ℝ), zmod3_sum_b34]
      change (3 * p / (2 - p)) * ((3 : ℝ)⁻¹ *
        ((2 * resolventP3 q 1 (hP3 1 p 1) 0 - hP3 1 p 1 0) * hP3 1 p 1 0 +
         (2 * resolventP3 q 1 (hP3 1 p 1) 1 - hP3 1 p 1 1) * hP3 1 p 1 1 +
         (2 * resolventP3 q 1 (hP3 1 p 1) 2 - hP3 1 p 1 2) * hP3 1 p 1 2)) = _
      rw [hres_z3 0, hres_z3 1, hres_z3 2]
      have e01 : (0 : ZMod 3) + 1 = 1 := by decide
      have e02 : (0 : ZMod 3) + 2 = 2 := by decide
      have e11 : (1 : ZMod 3) + 1 = 2 := by decide
      have e12 : (1 : ZMod 3) + 2 = 0 := by decide
      have e21 : (2 : ZMod 3) + 1 = 0 := by decide
      have e22 : (2 : ZMod 3) + 2 = 1 := by decide
      rw [e01, e02, e11, e12, e21, e22, hp1_vals.1, hp1_vals.2.1, hp1_vals.2.2]
      have hpq : p = 1 - q := by dsimp only [q]; ring
      have h2p : 2 - p = 1 + q := by dsimp only [q]; ring
      rw [h2p, hpq]
      have hfac6 : 1 - q ^ 6 = (1 - q) * (1 + q) * (1 - q + q ^ 2) * (1 + q + q ^ 2) := by ring
      field_simp [h1q_ne, h1q6_ne, h1qq_ne]
      ring
    refine ⟨?_, ?_⟩
    · rw [hQ1, hE1]
      field_simp [h1q_ne, h1qq_ne, h1q2_ne]; ring
    · have hpq : p = 1 - q := by dsimp only [q]; ring
      rw [hpq]; field_simp [h1qq_ne]; ring

private lemma two_pow_totient_zmod3_b34 (N : ℕ) (hN : 1 ≤ N) :
    (2 : ZMod (3 ^ N)) ^ (2 * 3 ^ (N - 1)) = 1 := by
  rcases Nat.exists_eq_add_of_le' hN with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel]
  have hdvd : 3 ^ (m + 1) ∣ 4 ^ (3 ^ m) - 1 := four_pow_three_pow_sub_one_dvd_b34 m
  rcases hdvd with ⟨c, hc⟩
  have hge1 : 1 ≤ 4 ^ (3 ^ m) := Nat.one_le_pow _ _ (by decide)
  have h4eq : 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * c := by omega
  have hpow : (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = ((4 ^ (3 ^ m) : ℕ) : ZMod (3 ^ (m + 1))) := by
    rw [pow_mul]; push_cast; norm_num
  have h30 : (3 : ZMod (3 ^ (m + 1))) ^ (m + 1) = 0 := by
    have h := ZMod.natCast_self (3 ^ (m + 1))
    rw [Nat.cast_pow, Nat.cast_ofNat] at h; exact h
  rw [hpow, h4eq]; push_cast; rw [h30]; ring

private lemma orbitAvgOp3_resolvent_and_l2_b34 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {N : ℕ} (hN : 1 ≤ N) (f : ZMod (3 ^ N) → ℝ) :
    (∀ u : ZMod (3 ^ N),
      orbitAvgOp3 p N f u - (1 - p) * orbitAvgOp3 p N f (2 * u) = p * f (2 * u)) ∧
    (∑ u ∈ activeUnitSet3 N, (orbitAvgOp3 p N f u) ^ 2 ≤
      ∑ u ∈ activeUnitSet3 N, (f u) ^ 2) := by
  set q := 1 - p
  have hq0 : 0 < q := by linarith only [hp1]
  have hq1 : q < 1 := by linarith only [hp0]
  set P := 2 * 3 ^ (N - 1)
  have hP_pos : 0 < P := mul_pos (by decide) (pow_pos (by decide) _)
  have hden_pos : 0 < 1 - q ^ P := by
    have : q ^ P < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (ne_of_gt hP_pos)
    linarith only [this]
  have hden_ne : 1 - q ^ P ≠ 0 := ne_of_gt hden_pos
  have hres : ∀ u : ZMod (3 ^ N),
      orbitAvgOp3 p N f u - q * orbitAvgOp3 p N f (2 * u) = p * f (2 * u) := by
    intro u
    unfold orbitAvgOp3
    change (1 - q ^ P)⁻¹ * (∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) -
      q * ((1 - q ^ P)⁻¹ * (∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * (2 * u)))) =
      p * f (2 * u)
    have hshift : q * (∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * (2 * u))) =
        ∑ r ∈ Finset.range P, p * q ^ (r + 1) * f ((2 : ZMod (3 ^ N)) ^ (r + 2) * u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h2pow : (2 : ZMod (3 ^ N)) ^ (r + 1) * (2 * u) = (2 : ZMod (3 ^ N)) ^ (r + 2) * u := by
        rw [pow_succ (2 : ZMod (3 ^ N)) (r + 1)]; ring
      rw [h2pow, pow_succ']; ring
    have htele : (∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) -
        (∑ r ∈ Finset.range P, p * q ^ (r + 1) * f ((2 : ZMod (3 ^ N)) ^ (r + 2) * u)) =
        (1 - q ^ P) * (p * f (2 * u)) := by
      have hS1 := Finset.sum_range_succ' (fun r => p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) P
      have hS2 := Finset.sum_range_succ (fun r => p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) P
      have hP_wrap : (2 : ZMod (3 ^ N)) ^ (P + 1) * u = 2 * u := by
        rw [pow_succ', two_pow_totient_zmod3_b34 N hN, mul_one]
      have hS2' : (∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) +
          p * q ^ P * f (2 * u) =
          (∑ r ∈ Finset.range P, p * q ^ (r + 1) * f ((2 : ZMod (3 ^ N)) ^ (r + 2) * u)) +
            p * f (2 * u) := by
        have h1 : (∑ r ∈ Finset.range (P + 1), p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) =
            (∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) +
              p * q ^ P * f (2 * u) := by rw [hS2, hP_wrap]
        have h2 : (∑ r ∈ Finset.range (P + 1), p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) =
            (∑ r ∈ Finset.range P, p * q ^ (r + 1) * f ((2 : ZMod (3 ^ N)) ^ (r + 2) * u)) +
              p * f (2 * u) := by
          rw [hS1]; simp only [pow_zero, mul_one, zero_add, pow_one]
        linarith only [h1, h2]
      linarith only [hS2']
    have hlhs : (1 - q ^ P)⁻¹ * (∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) -
        q * ((1 - q ^ P)⁻¹ * (∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * (2 * u)))) =
        (1 - q ^ P)⁻¹ * ((∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * u)) -
          q * (∑ r ∈ Finset.range P, p * q ^ r * f ((2 : ZMod (3 ^ N)) ^ (r + 1) * (2 * u)))) := by ring
    rw [hlhs, hshift, htele]
    field_simp [hden_ne]
  refine ⟨hres, ?_⟩
  -- `L^2(U_3(N))` contraction: `2 * g u * g (2u) ≤ g u ^ 2 + g (2u) ^ 2` + unitary shift `u ↦ 2 * u`!
  set g := orbitAvgOp3 p N f
  have hmul2_sum : ∀ h : ZMod (3 ^ N) → ℝ,
      ∑ u ∈ activeUnitSet3 N, h (2 * u) = ∑ u ∈ activeUnitSet3 N, h u := by
    intro h
    have h2inv : (2 : ZMod (3 ^ N)) * inv2OddPow 3 N (by decide) = 1 := by
      unfold inv2OddPow
      have hu := isUnit_two_zmod_odd_pow 3 N (by decide)
      have hh := hu.unit.val_inv; rwa [hu.unit_spec] at hh
    have h2mem : ∀ u ∈ activeUnitSet3 N, 2 * u ∈ activeUnitSet3 N := by
      intro u hu
      unfold activeUnitSet3 unitSetQ at hu ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hc : (2 * u : ZMod (3 ^ N)) = ((2 * u.val : ℕ) : ZMod (3 ^ N)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 hN)]
      omega
    refine Finset.sum_nbij (fun u => (2 : ZMod (3 ^ N)) * u) h2mem ?_ ?_ (fun _ _ => rfl)
    · intro u1 _ u2 _ heq
      have hc := congrArg (fun z => inv2OddPow 3 N (by decide) * z) heq
      have hinv2 : inv2OddPow 3 N (by decide) * (2 : ZMod (3 ^ N)) = 1 := by rw [mul_comm, h2inv]
      simpa only [← mul_assoc, hinv2, one_mul] using hc
    · intro v hv
      set u := inv2OddPow 3 N (by decide) * v
      have h2u : 2 * u = v := by dsimp only [u]; rw [← mul_assoc, h2inv, one_mul]
      refine ⟨u, ?_, h2u⟩
      simp only [Finset.mem_coe, activeUnitSet3, unitSetQ, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro hu0
      have hc : v = ((2 * u.val : ℕ) : ZMod (3 ^ N)) := by
        rw [← h2u]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (three_dvd_three_pow_b34 hN),
        Nat.mul_mod, hu0] at hv
      exact hv (by decide)
  have hpt : ∀ u : ZMod (3 ^ N),
      p ^ 2 * (f (2 * u)) ^ 2 = g u ^ 2 + q ^ 2 * g (2 * u) ^ 2 - 2 * q * (g u * g (2 * u)) := by
    intro u
    have hr := hres u
    have hsq : (p * f (2 * u)) ^ 2 = (g u - q * g (2 * u)) ^ 2 := by rw [hr]
    linarith only [hsq]
  have hsum_eq : p ^ 2 * ∑ u ∈ activeUnitSet3 N, f u ^ 2 =
      (1 + q ^ 2) * ∑ u ∈ activeUnitSet3 N, g u ^ 2 -
        2 * q * ∑ u ∈ activeUnitSet3 N, g u * g (2 * u) := by
    rw [← hmul2_sum (fun u => f u ^ 2), Finset.mul_sum]
    have h1 := Finset.sum_congr rfl fun u (_ : u ∈ activeUnitSet3 N) => hpt u
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hmul2_sum (fun u => g u ^ 2)]
    ring
  have hcs : 2 * ∑ u ∈ activeUnitSet3 N, g u * g (2 * u) ≤
      2 * ∑ u ∈ activeUnitSet3 N, g u ^ 2 := by
    have h1 : ∑ u ∈ activeUnitSet3 N, 2 * (g u * g (2 * u)) ≤
        ∑ u ∈ activeUnitSet3 N, (g u ^ 2 + g (2 * u) ^ 2) :=
      Finset.sum_le_sum fun u _ => by nlinarith [sq_nonneg (g u - g (2 * u))]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hmul2_sum (fun u => g u ^ 2)] at h1
    linarith only [h1]
  have hp2_le : p ^ 2 * ∑ u ∈ activeUnitSet3 N, g u ^ 2 ≤ p ^ 2 * ∑ u ∈ activeUnitSet3 N, f u ^ 2 := by
    have hq_mul : q * (2 * ∑ u ∈ activeUnitSet3 N, g u * g (2 * u)) ≤
        q * (2 * ∑ u ∈ activeUnitSet3 N, g u ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (le_of_lt hq0)
    have hpq : p ^ 2 = 1 + q ^ 2 - 2 * q := by dsimp only [q]; ring
    rw [hsum_eq, hpq]
    linarith only [hq_mul]
  exact le_of_mul_le_mul_left hp2_le (sq_pos_of_pos hp0)

private lemma orbitAvgOp3_level1_blindness_b34 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (u : ZMod (3 ^ 1)) (hu : u ∈ activeUnitSet3 1) :
    (orbitAvgOp3 p 1)^[m] (fun w => hP3 v_min p 1 w - 3 / 2) u =
      (-(p / (2 - p))) ^ m * (hP3 v_min p 1 u - 3 / 2) := by
  have h1step : ∀ (f : ZMod (3 ^ 1) → ℝ), f 1 + f 2 = 0 →
      ∀ w ∈ activeUnitSet3 1, orbitAvgOp3 p 1 f w = -(p / (2 - p)) * f w := by
    intro f hsum w hw
    unfold activeUnitSet3 unitSetQ at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hw12 : w = 1 ∨ w = 2 := by
      have hlt : w.val < 3 := ZMod.val_lt w
      have h12 : w.val = 1 ∨ w.val = 2 := by omega
      rcases h12 with h1 | h2
      · left; rw [← ZMod.natCast_zmod_val w, h1]; rfl
      · right; rw [← ZMod.natCast_zmod_val w, h2]; rfl
    have h2w : f (2 * w) = -f w := by
      rcases hw12 with rfl | rfl
      · have e : (2 : ZMod (3 ^ 1)) * 1 = 2 := by decide
        rw [e]; linarith only [hsum]
      · have e : (2 : ZMod (3 ^ 1)) * 2 = 1 := by decide
        rw [e]; linarith only [hsum]
    unfold orbitAvgOp3
    simp only [Nat.sub_self, pow_zero, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h2sq : (2 : ZMod (3 ^ 1)) ^ 2 * w = w := by
      have : (2 : ZMod (3 ^ 1)) ^ 2 = 1 := by decide
      rw [this, one_mul]
    rw [pow_one (2 : ZMod (3 ^ 1)), h2w, h2sq, pow_one (1 - p)]
    have h2p_ne : 2 - p ≠ 0 := by linarith only [hp1]
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have hden_ne : 1 - (1 - p) ^ 2 ≠ 0 := by nlinarith only [hp0, hp1]
    field_simp [h2p_ne, hden_ne]
    ring
  have hh1_sum : (hP3 v_min p 1 1 - 3 / 2) + (hP3 v_min p 1 2 - 3 / 2) = 0 := by
    have hmean := (exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1 v_min p hp0 hp1 1).2.1
    rw [pow_one (3 : ℝ), zmod3_sum_b34] at hmean
    have h0 : hP3 v_min p 1 (0 : ZMod (3 ^ 1)) = 0 := by
      change liftEP3 v_min p 0 (resolventP3 (1 - p) 0 (hP3 v_min p 0)) (0 : ZMod (3 ^ 1)) = 0
      unfold liftEP3; simp
    rw [h0] at hmean
    linarith only [hmean]
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hscale : ∀ w ∈ activeUnitSet3 1,
        (orbitAvgOp3 p 1)^[m] (fun z => hP3 v_min p 1 z - 3 / 2) w =
          (-(p / (2 - p))) ^ m * (hP3 v_min p 1 w - 3 / 2) := fun w hw => ih w hw
    have h1m : (1 : ZMod (3 ^ 1)) ∈ activeUnitSet3 1 := by decide
    have h2m : (2 : ZMod (3 ^ 1)) ∈ activeUnitSet3 1 := by decide
    have hsum_m : (orbitAvgOp3 p 1)^[m] (fun z => hP3 v_min p 1 z - 3 / 2) 1 +
        (orbitAvgOp3 p 1)^[m] (fun z => hP3 v_min p 1 z - 3 / 2) 2 = 0 := by
      rw [hscale 1 h1m, hscale 2 h2m]
      linarith only [mul_eq_zero_of_right ((-(p / (2 - p))) ^ m) hh1_sum]
    rw [h1step _ hsum_m u hu, hscale u hu, pow_succ']
    ring

private lemma resolventP3_zmod1_half_b34 (f : ZMod (3 ^ 0) → ℝ) (x : ZMod (3 ^ 0)) :
    resolventP3 (1 / 2 : ℝ) 0 f x = (4 / 3 : ℝ) * f 0 := by
  unfold resolventP3
  have hx : x = 0 := by
    have h : Subsingleton (ZMod 1) := inferInstance
    exact @Subsingleton.elim (ZMod 1) h x 0
  rw [hx]
  simp only [pow_zero, Finset.sum_range_one, Function.iterate_zero, id_eq]
  norm_num

private lemma resolventP3_zmod3_half_b34 (f : ZMod (3 ^ 1) → ℝ) (x : ZMod (3 ^ 1)) :
    resolventP3 (1 / 2 : ℝ) 1 f x =
      (64 / 63 : ℝ) * (f x + (1 / 4 : ℝ) * f (x + 1) + (1 / 16 : ℝ) * f (x + 2)) := by
  unfold resolventP3
  have ht4 : ∀ (d : ℕ) (z : ZMod 3), (t4Map3 1)^[d] z = z + (d : ZMod 3) := by
    intro d; induction d with
    | zero => intro z; simp
    | succ d ih =>
      intro z; rw [Function.iterate_succ_apply', ih]; unfold t4Map3
      have h4 : (4 : ZMod 3) = 1 := by decide
      rw [h4]; push_cast; ring
  change (1 - ((1 / 2 : ℝ) ^ 2) ^ 3)⁻¹ *
      ∑ r ∈ Finset.range 3, ((1 / 2 : ℝ) ^ 2) ^ r * f ((t4Map3 1)^[r] x) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht4]
  have h00 : x + (0 : ZMod 3) = x := by ring
  rw [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, h00]; norm_num

private lemma condVarS3_double_falsification_b34 :
    condVarS3 1 (1 / 2 : ℝ) 1 = 16 / 9 ∧
    condVarS3 0 (1 / 2 : ℝ) 1 = 16 / 9 ∧
    condVarS3 2 (1 / 2 : ℝ) 1 = 16 / 9 ∧
    condVarS3 1 (1 / 2 : ℝ) 2 = 13820 / 4851 ∧
    condVarS3 0 (1 / 2 : ℝ) 2 = 1432 / 441 ∧
    condVarS3 2 (1 / 2 : ℝ) 2 = 1432 / 441 ∧
    condVarS3 1 (1 / 2 : ℝ) 2 < condVarS3 0 (1 / 2 : ℝ) 2 := by
  have hL1_vals : ∀ v : ℕ,
      (v = 0 →
        (jointMoments3 0 (1 / 2 : ℝ) 1).1 = (fun x : ZMod (3 ^ 1) => if x = 0 then 0 else if x = 1 then 2 else 1) ∧
        (jointMoments3 0 (1 / 2 : ℝ) 1).2.1 = (fun x : ZMod (3 ^ 1) => if x = 0 then 0 else if x = 1 then 4 / 3 else 5 / 3) ∧
        (jointMoments3 0 (1 / 2 : ℝ) 1).2.2 = (fun x : ZMod (3 ^ 1) => if x = 0 then 0 else if x = 1 then 40 / 9 else 41 / 9)) ∧
      (v = 1 →
        (jointMoments3 1 (1 / 2 : ℝ) 1).1 = (fun x : ZMod (3 ^ 1) => if x = 0 then 0 else if x = 1 then 1 else 2) ∧
        (jointMoments3 1 (1 / 2 : ℝ) 1).2.1 = (fun x : ZMod (3 ^ 1) => if x = 0 then 0 else if x = 1 then 8 / 3 else 10 / 3) ∧
        (jointMoments3 1 (1 / 2 : ℝ) 1).2.2 = (fun x : ZMod (3 ^ 1) => if x = 0 then 0 else if x = 1 then 80 / 9 else 82 / 9)) ∧
      (v = 2 →
        (jointMoments3 2 (1 / 2 : ℝ) 1).1 = (fun x : ZMod (3 ^ 1) => if x = 0 then 0 else if x = 1 then 2 else 1) ∧
        (jointMoments3 2 (1 / 2 : ℝ) 1).2.1 = (fun x : ZMod (3 ^ 1) => if x = 0 then 0 else if x = 1 then 16 / 3 else 11 / 3) ∧
        (jointMoments3 2 (1 / 2 : ℝ) 1).2.2 = (fun x : ZMod (3 ^ 1) => if x = 0 then 0 else if x = 1 then 160 / 9 else 137 / 9)) := by
    intro v
    have hval3 : (0 : ZMod (3 ^ 1)).val = 0 ∧ (1 : ZMod (3 ^ 1)).val = 1 ∧ (2 : ZMod (3 ^ 1)).val = 2 := by decide
    have hcases3 : ∀ x : ZMod (3 ^ 1), x = 0 ∨ x = 1 ∨ x = 2 := by decide
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩ <;>
        · rcases hcases3 x with rfl | rfl | rfl <;>
            simp only [jointMoments3, liftEP3, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
              resolventP3_zmod1_half_b34, hval3.1, hval3.2.1, hval3.2.2,
              show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
              show (2 : ZMod (3 ^ 1)) ≠ 1 by decide] <;> norm_num
    · rintro rfl
      refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩ <;>
        · rcases hcases3 x with rfl | rfl | rfl <;>
            simp only [jointMoments3, liftEP3, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
              resolventP3_zmod1_half_b34, hval3.1, hval3.2.1, hval3.2.2,
              show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
              show (2 : ZMod (3 ^ 1)) ≠ 1 by decide] <;> norm_num
    · rintro rfl
      refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩ <;>
        · rcases hcases3 x with rfl | rfl | rfl <;>
            simp only [jointMoments3, liftEP3, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
              resolventP3_zmod1_half_b34, hval3.1, hval3.2.1, hval3.2.2,
              show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
              show (2 : ZMod (3 ^ 1)) ≠ 1 by decide] <;> norm_num
  have hne3 : (1 : ZMod (3 ^ 1)) ≠ 0 ∧ (2 : ZMod (3 ^ 1)) ≠ 0 ∧ (2 : ZMod (3 ^ 1)) ≠ 1 := by decide
  have hcv1_0 : condVarS3 0 (1 / 2 : ℝ) 1 = 16 / 9 := by
    obtain ⟨h0, h1, h2⟩ := (hL1_vals 0).1 rfl
    unfold condVarS3; dsimp only
    rw [pow_one (3 : ℝ), zmod3_sum_b34, h0, h1, h2]
    simp only [hne3.1, hne3.2.1, hne3.2.2, ↓reduceIte]; norm_num
  have hcv1_1 : condVarS3 1 (1 / 2 : ℝ) 1 = 16 / 9 := by
    obtain ⟨h0, h1, h2⟩ := (hL1_vals 1).2.1 rfl
    unfold condVarS3; dsimp only
    rw [pow_one (3 : ℝ), zmod3_sum_b34, h0, h1, h2]
    simp only [hne3.1, hne3.2.1, hne3.2.2, ↓reduceIte]; norm_num
  have hcv1_2 : condVarS3 2 (1 / 2 : ℝ) 1 = 16 / 9 := by
    obtain ⟨h0, h1, h2⟩ := (hL1_vals 2).2.2 rfl
    unfold condVarS3; dsimp only
    rw [pow_one (3 : ℝ), zmod3_sum_b34, h0, h1, h2]
    simp only [hne3.1, hne3.2.1, hne3.2.2, ↓reduceIte]; norm_num
  -- Clean exact L = 2 reduction: `condVarS3 v (1/2) 2 = (1/4) * ∑_{x ∈ ZMod 3} (G2 x - G1 x ^ 2 / G0 x)`!
  have hL2_formula : ∀ (v : ℕ) (g00 g01 g02 g10 g11 g12 g20 g21 g22 : ℝ),
      0 < g00 → 0 < g01 → 0 < g02 →
      let m := jointMoments3 v (1 / 2 : ℝ) 1
      let G0 := resolventP3 (1 - 1 / 2 : ℝ) 1 m.1
      let G1 := resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => m.2.1 x + 2 * (1 - 1 / 2 : ℝ) ^ 2 * G0 (t4Map3 1 x))
      let G2 := resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x =>
        m.2.2 x + 4 * (1 - 1 / 2 : ℝ) ^ 2 * G1 (t4Map3 1 x) + 4 * (1 - 1 / 2 : ℝ) ^ 2 * G0 (t4Map3 1 x))
      (G0 0 = g00 ∧ G0 1 = g01 ∧ G0 2 = g02) →
      (G1 0 = g10 ∧ G1 1 = g11 ∧ G1 2 = g12) →
      (G2 0 = g20 ∧ G2 1 = g21 ∧ G2 2 = g22) →
      condVarS3 v (1 / 2 : ℝ) 2 =
        (1 / 4 : ℝ) * ((g20 - g10 ^ 2 / g00) + (g21 - g11 ^ 2 / g01) + (g22 - g12 ^ 2 / g02)) := by
    intro v g00 g01 g02 g10 g11 g12 g20 g21 g22 hg00 hg01 hg02 m G0 G1 G2 hG0 hG1 hG2
    unfold condVarS3; dsimp only
    rw [show (3 : ℝ) ^ 2 = 9 by norm_num]
    have hG0_pos : ∀ x : ZMod (3 ^ 1), 0 < G0 x := by
      intro x
      have hc : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
      rcases hc with rfl | rfl | rfl
      · rwa [hG0.1]
      · rwa [hG0.2.1]
      · rwa [hG0.2.2]
    have hterm_pt : ∀ y : ZMod (3 ^ 2),
        (jointMoments3 v (1 / 2 : ℝ) 2).2.2 y -
          (if (jointMoments3 v (1 / 2 : ℝ) 2).1 y = 0 then 0
           else (jointMoments3 v (1 / 2 : ℝ) 2).2.1 y ^ 2 / (jointMoments3 v (1 / 2 : ℝ) 2).1 y) =
        liftEP3 v (1 / 2 : ℝ) 1 (fun x => G2 x - G1 x ^ 2 / G0 x) y := by
      intro y
      have hm1 : (jointMoments3 v (1 / 2 : ℝ) 2).1 y = liftEP3 v (1 / 2 : ℝ) 1 G0 y := rfl
      have hm21 : (jointMoments3 v (1 / 2 : ℝ) 2).2.1 y =
          if y.val % 3 = 0 then 0
          else if (2 ^ v * y.val) % 3 = 1 then
            let x : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ v * y - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
            (3 * (1 / 2 : ℝ)) * (G1 x + (v : ℝ) * G0 x)
          else
            let x : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ (v + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
            (3 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)) * (G1 x + ((v + 1 : ℕ) : ℝ) * G0 x) := rfl
      have hm22 : (jointMoments3 v (1 / 2 : ℝ) 2).2.2 y =
          if y.val % 3 = 0 then 0
          else if (2 ^ v * y.val) % 3 = 1 then
            let x : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ v * y - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
            (3 * (1 / 2 : ℝ)) * (G2 x + 2 * (v : ℝ) * G1 x + (v : ℝ) ^ 2 * G0 x)
          else
            let x : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ (v + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
            (3 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)) * (G2 x + 2 * ((v + 1 : ℕ) : ℝ) * G1 x + ((v + 1 : ℕ) : ℝ) ^ 2 * G0 x) := rfl
      rw [hm1, hm21, hm22]
      unfold liftEP3
      by_cases hy0 : y.val % 3 = 0
      · simp only [hy0, ↓reduceIte, sub_self]
      · simp only [hy0, ↓reduceIte]
        by_cases hact : (2 ^ v * y.val) % 3 = 1
        · simp only [hact, ↓reduceIte]
          set x : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ v * y - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
          have hne : (3 * (1 / 2 : ℝ)) * G0 x ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt (hG0_pos x))
          have hG0ne : G0 x ≠ 0 := ne_of_gt (hG0_pos x)
          simp only [hne, ↓reduceIte]
          field_simp [hG0ne]; ring
        · simp only [hact, ↓reduceIte]
          set x : ZMod (3 ^ 1) := ((((2 : ZMod (3 ^ 2)) ^ (v + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ 1))
          have hne : (3 * (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)) * G0 x ≠ 0 :=
            mul_ne_zero (by norm_num) (ne_of_gt (hG0_pos x))
          have hG0ne : G0 x ≠ 0 := ne_of_gt (hG0_pos x)
          simp only [hne, ↓reduceIte]
          field_simp [hG0ne]; ring
    rw [Finset.sum_congr rfl fun y _ => hterm_pt y]
    -- Sum `liftEP3 v (1/2) 1 F y` over `ZMod 9` = `((3/2) + (3/4)) * ∑_{x : ZMod 3} F x`!
    set F : ZMod (3 ^ 1) → ℝ := fun x => G2 x - G1 x ^ 2 / G0 x
    have hsum_lift : ∑ y : ZMod (3 ^ 2), liftEP3 v (1 / 2 : ℝ) 1 F y =
        (9 / 4 : ℝ) * ∑ x : ZMod (3 ^ 1), F x := by
      set SA : Finset (ZMod (3 ^ 2)) := Finset.univ.filter (fun y => (2 ^ v * y.val) % 3 = 1)
      set SB : Finset (ZMod (3 ^ 2)) := Finset.univ.filter (fun y => (2 ^ (v + 1) * y.val) % 3 = 1)
      have h2m3 : 2 ^ v % 3 = 1 ∨ 2 ^ v % 3 = 2 := by
        have hall : ∀ n : ℕ, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
          intro n; induction n with
          | zero => left; decide
          | succ n ihn => rcases ihn with h | h <;> rw [pow_succ, Nat.mul_mod, h] <;> decide
        exact hall v
      have hdisj : Disjoint SA SB := by
        rw [Finset.disjoint_left]; intro y hA hB
        simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
        have hpow : (2 ^ (v + 1) * y.val) % 3 = (2 * (2 ^ v * y.val)) % 3 := by rw [pow_succ']; ring_nf
        rw [hpow, Nat.mul_mod, hA] at hB; omega
      have hsplit : ∑ y : ZMod (3 ^ 2), liftEP3 v (1 / 2 : ℝ) 1 F y =
          (∑ y ∈ SA, liftEP3 v (1 / 2 : ℝ) 1 F y) + (∑ y ∈ SB, liftEP3 v (1 / 2 : ℝ) 1 F y) := by
        rw [← Finset.sum_union hdisj]; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
        simp only [Finset.mem_union, SA, SB, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        have hy0 : y.val % 3 = 0 := by
          have hpow : (2 ^ (v + 1) * y.val) % 3 = (2 * ((2 ^ v * y.val) % 3)) % 3 := by
            have h1 : 2 ^ (v + 1) * y.val = 2 * (2 ^ v * y.val) := by rw [pow_succ']; ring
            rw [h1, Nat.mul_mod, Nat.mul_mod 2, Nat.mod_mod]
          rw [hpow] at hnot
          have hm1 : (2 ^ v * y.val) % 3 = ((2 ^ v % 3) * (y.val % 3)) % 3 := Nat.mul_mod _ _ _
          rcases h2m3 with h | h <;> rw [h] at hm1 <;> omega
        unfold liftEP3; simp only [hy0, ↓reduceIte]
      have hA : ∑ y ∈ SA, liftEP3 v (1 / 2 : ℝ) 1 F y = (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ 1), F x := by
        rw [Finset.mul_sum]; symm
        have hbij := branchEmbThree_bij_b34 v 1
        refine Finset.sum_nbij (branchEmbThree v 1)
          (fun x _ => hbij.1 x) (fun x1 _ x2 _ h => hbij.2.1 x1 x2 h)
          (fun y hy => by obtain ⟨x, hx⟩ := hbij.2.2.1 y (Finset.mem_coe.mp hy); exact ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x), hx⟩)
          (fun x _ => ?_)
        have hmem := hbij.1 x; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hyne : (branchEmbThree v 1 x).val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0, mul_zero] at hmem; omega
        unfold liftEP3; simp only [hyne, hmem, ↓reduceIte]; rw [hbij.2.2.2 x]; ring
      have hB : ∑ y ∈ SB, liftEP3 v (1 / 2 : ℝ) 1 F y = (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ 1), F x := by
        rw [Finset.mul_sum]; symm
        have hbij := branchEmbThree_bij_b34 (v + 1) 1
        refine Finset.sum_nbij (branchEmbThree (v + 1) 1)
          (fun x _ => hbij.1 x) (fun x1 _ x2 _ h => hbij.2.1 x1 x2 h)
          (fun y hy => by obtain ⟨x, hx⟩ := hbij.2.2.1 y (Finset.mem_coe.mp hy); exact ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x), hx⟩)
          (fun x _ => ?_)
        have hmem := hbij.1 x; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hyne : (branchEmbThree (v + 1) 1 x).val % 3 ≠ 0 := by intro h0; rw [Nat.mul_mod, h0, mul_zero] at hmem; omega
        have hnotA : (2 ^ v * (branchEmbThree (v + 1) 1 x).val) % 3 ≠ 1 := by
          intro h1
          have hpow : (2 ^ (v + 1) * (branchEmbThree (v + 1) 1 x).val) % 3 =
              (2 * (2 ^ v * (branchEmbThree (v + 1) 1 x).val)) % 3 := by rw [pow_succ']; ring_nf
          rw [hpow, Nat.mul_mod, h1] at hmem; omega
        unfold liftEP3; simp only [hyne, hnotA, ↓reduceIte]; rw [hbij.2.2.2 x]; ring
      rw [hsplit, hA, hB]; ring
    rw [hsum_lift, zmod3_sum_b34]
    dsimp only [F]; rw [hG0.1, hG0.2.1, hG0.2.2, hG1.1, hG1.2.1, hG1.2.2, hG2.1, hG2.2.1, hG2.2.2]
    ring
  have ht4_1 : t4Map3 1 (0 : ZMod (3 ^ 1)) = 1 ∧ t4Map3 1 (1 : ZMod (3 ^ 1)) = 2 ∧
      t4Map3 1 (2 : ZMod (3 ^ 1)) = 0 := by decide
  have hadd_1 : (0 : ZMod (3 ^ 1)) + 1 = 1 ∧ (0 : ZMod (3 ^ 1)) + 2 = 2 ∧
      (1 : ZMod (3 ^ 1)) + 1 = 2 ∧ (1 : ZMod (3 ^ 1)) + 2 = 0 ∧
      (2 : ZMod (3 ^ 1)) + 1 = 0 ∧ (2 : ZMod (3 ^ 1)) + 2 = 1 := by decide
  have hcv2_1 : condVarS3 1 (1 / 2 : ℝ) 2 = 13820 / 4851 := by
    obtain ⟨h0, h1, h2⟩ := (hL1_vals 1).2.1 rfl
    have hG0 : resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 0 = 8 / 21 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 1 = 32 / 21 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 2 = 44 / 21 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, resolventP3_zmod3_half_b34, h0]
          simp only [hadd_1.1, hadd_1.2.1, hadd_1.2.2.1, hadd_1.2.2.2.1, hadd_1.2.2.2.2.1,
            hadd_1.2.2.2.2.2, hne3.1, hne3.2.1, hne3.2.2, ↓reduceIte]; norm_num
    have hG1 : resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 1 (1 / 2 : ℝ) 1).2.1 x +
          2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 0 = 856 / 441 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 1 (1 / 2 : ℝ) 1).2.1 x +
          2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 1 = 2080 / 441 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 1 (1 / 2 : ℝ) 1).2.1 x +
          2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 2 = 1768 / 441 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · conv_lhs => arg 1; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          rw [resolventP3_zmod3_half_b34]
          simp only [hadd_1.1, hadd_1.2.1, hadd_1.2.2.1, hadd_1.2.2.2.1, hadd_1.2.2.2.2.1,
            hadd_1.2.2.2.2.2, ht4_1.1, ht4_1.2.1, ht4_1.2.2, h1, hne3.1, hne3.2.1, hne3.2.2,
            ↓reduceIte, hG0.1, hG0.2.1, hG0.2.2]; norm_num
    have hG2 : resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 1 (1 / 2 : ℝ) 1).2.2 x +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (fun y => (jointMoments3 1 (1 / 2 : ℝ) 1).2.1 y +
            2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 (t4Map3 1 y)) (t4Map3 1 x) +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 0 = 100696 / 9261 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 1 (1 / 2 : ℝ) 1).2.2 x +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (fun y => (jointMoments3 1 (1 / 2 : ℝ) 1).2.1 y +
            2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 (t4Map3 1 y)) (t4Map3 1 x) +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 1 = 171616 / 9261 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 1 (1 / 2 : ℝ) 1).2.2 x +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (fun y => (jointMoments3 1 (1 / 2 : ℝ) 1).2.1 y +
            2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 (t4Map3 1 y)) (t4Map3 1 x) +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 1 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 2 = 131056 / 9261 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · conv_lhs => arg 1; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          rw [resolventP3_zmod3_half_b34]
          simp only [hadd_1.1, hadd_1.2.1, hadd_1.2.2.1, hadd_1.2.2.2.1, hadd_1.2.2.2.2.1,
            hadd_1.2.2.2.2.2, ht4_1.1, ht4_1.2.1, ht4_1.2.2, h2, hne3.1, hne3.2.1, hne3.2.2,
            ↓reduceIte, hG0.1, hG0.2.1, hG0.2.2, hG1.1, hG1.2.1, hG1.2.2]
          norm_num
    rw [hL2_formula 1 (8 / 21) (32 / 21) (44 / 21) (856 / 441) (2080 / 441) (1768 / 441)
      (100696 / 9261) (171616 / 9261) (131056 / 9261)
      (by norm_num) (by norm_num) (by norm_num) hG0 hG1 hG2]
    norm_num
  have hcv2_0 : condVarS3 0 (1 / 2 : ℝ) 2 = 1432 / 441 := by
    obtain ⟨h0, h1, h2⟩ := (hL1_vals 0).1 rfl
    have hG0 : resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 0 = 4 / 7 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 1 = 16 / 7 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 2 = 8 / 7 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, resolventP3_zmod3_half_b34, h0]
          simp only [hadd_1.1, hadd_1.2.1, hadd_1.2.2.1, hadd_1.2.2.2.1, hadd_1.2.2.2.2.1,
            hadd_1.2.2.2.2.2, hne3.1, hne3.2.1, hne3.2.2, ↓reduceIte]; norm_num
    have hG1 : resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 0 (1 / 2 : ℝ) 1).2.1 x +
          2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 0 = 260 / 147 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 0 (1 / 2 : ℝ) 1).2.1 x +
          2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 1 = 368 / 147 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 0 (1 / 2 : ℝ) 1).2.1 x +
          2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 2 = 352 / 147 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · conv_lhs => arg 1; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          rw [resolventP3_zmod3_half_b34]
          simp only [hadd_1.1, hadd_1.2.1, hadd_1.2.2.1, hadd_1.2.2.2.1, hadd_1.2.2.2.2.1,
            hadd_1.2.2.2.2.2, ht4_1.1, ht4_1.2.1, ht4_1.2.2, h1, hne3.1, hne3.2.1, hne3.2.2,
            ↓reduceIte, hG0.1, hG0.2.1, hG0.2.2]; norm_num
    have hG2 : resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 0 (1 / 2 : ℝ) 1).2.2 x +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (fun y => (jointMoments3 0 (1 / 2 : ℝ) 1).2.1 y +
            2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 (t4Map3 1 y)) (t4Map3 1 x) +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 0 = 22628 / 3087 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 0 (1 / 2 : ℝ) 1).2.2 x +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (fun y => (jointMoments3 0 (1 / 2 : ℝ) 1).2.1 y +
            2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 (t4Map3 1 y)) (t4Map3 1 x) +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 1 = 31376 / 3087 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 0 (1 / 2 : ℝ) 1).2.2 x +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (fun y => (jointMoments3 0 (1 / 2 : ℝ) 1).2.1 y +
            2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 (t4Map3 1 y)) (t4Map3 1 x) +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 0 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 2 = 26944 / 3087 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · conv_lhs => arg 1; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          rw [resolventP3_zmod3_half_b34]
          simp only [hadd_1.1, hadd_1.2.1, hadd_1.2.2.1, hadd_1.2.2.2.1, hadd_1.2.2.2.2.1,
            hadd_1.2.2.2.2.2, ht4_1.1, ht4_1.2.1, ht4_1.2.2, h2, hne3.1, hne3.2.1, hne3.2.2,
            ↓reduceIte, hG0.1, hG0.2.1, hG0.2.2, hG1.1, hG1.2.1, hG1.2.2]
          norm_num
    rw [hL2_formula 0 (4 / 7) (16 / 7) (8 / 7) (260 / 147) (368 / 147) (352 / 147)
      (22628 / 3087) (31376 / 3087) (26944 / 3087)
      (by norm_num) (by norm_num) (by norm_num) hG0 hG1 hG2]
    norm_num
  have hcv2_2 : condVarS3 2 (1 / 2 : ℝ) 2 = 1432 / 441 := by
    obtain ⟨h0, h1, h2⟩ := (hL1_vals 2).2.2 rfl
    have hG0 : resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 0 = 4 / 7 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 1 = 16 / 7 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 2 = 8 / 7 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, resolventP3_zmod3_half_b34, h0]
          simp only [hadd_1.1, hadd_1.2.1, hadd_1.2.2.1, hadd_1.2.2.2.1, hadd_1.2.2.2.2.1,
            hadd_1.2.2.2.2.2, hne3.1, hne3.2.1, hne3.2.2, ↓reduceIte]; norm_num
    have hG1 : resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 2 (1 / 2 : ℝ) 1).2.1 x +
          2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 0 = 428 / 147 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 2 (1 / 2 : ℝ) 1).2.1 x +
          2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 1 = 1040 / 147 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 2 (1 / 2 : ℝ) 1).2.1 x +
          2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 2 = 688 / 147 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · conv_lhs => arg 1; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          rw [resolventP3_zmod3_half_b34]
          simp only [hadd_1.1, hadd_1.2.1, hadd_1.2.2.1, hadd_1.2.2.2.1, hadd_1.2.2.2.2.1,
            hadd_1.2.2.2.2.2, ht4_1.1, ht4_1.2.1, ht4_1.2.2, h1, hne3.1, hne3.2.1, hne3.2.2,
            ↓reduceIte, hG0.1, hG0.2.1, hG0.2.2]; norm_num
    have hG2 : resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 2 (1 / 2 : ℝ) 1).2.2 x +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (fun y => (jointMoments3 2 (1 / 2 : ℝ) 1).2.1 y +
            2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 (t4Map3 1 y)) (t4Map3 1 x) +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 0 = 51524 / 3087 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 2 (1 / 2 : ℝ) 1).2.2 x +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (fun y => (jointMoments3 2 (1 / 2 : ℝ) 1).2.1 y +
            2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 (t4Map3 1 y)) (t4Map3 1 x) +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 1 = 90512 / 3087 ∧
        resolventP3 (1 - 1 / 2 : ℝ) 1 (fun x => (jointMoments3 2 (1 / 2 : ℝ) 1).2.2 x +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (fun y => (jointMoments3 2 (1 / 2 : ℝ) 1).2.1 y +
            2 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 (t4Map3 1 y)) (t4Map3 1 x) +
          4 * (1 - 1 / 2 : ℝ) ^ 2 * resolventP3 (1 - 1 / 2 : ℝ) 1 (jointMoments3 2 (1 / 2 : ℝ) 1).1 (t4Map3 1 x)) 2 = 70624 / 3087 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        · conv_lhs => arg 1; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          rw [resolventP3_zmod3_half_b34]
          simp only [hadd_1.1, hadd_1.2.1, hadd_1.2.2.1, hadd_1.2.2.2.1, hadd_1.2.2.2.2.1,
            hadd_1.2.2.2.2.2, ht4_1.1, ht4_1.2.1, ht4_1.2.2, h2, hne3.1, hne3.2.1, hne3.2.2,
            ↓reduceIte, hG0.1, hG0.2.1, hG0.2.2, hG1.1, hG1.2.1, hG1.2.2]
          norm_num
    rw [hL2_formula 2 (4 / 7) (16 / 7) (8 / 7) (428 / 147) (1040 / 147) (688 / 147)
      (51524 / 3087) (90512 / 3087) (70624 / 3087)
      (by norm_num) (by norm_num) (by norm_num) hG0 hG1 hG2]
    norm_num
  refine ⟨hcv1_1, hcv1_0, hcv1_2, hcv2_1, hcv2_0, hcv2_2, ?_⟩
  rw [hcv2_1, hcv2_0]; norm_num

/-- **Theorem 4 (`[MK3A]` FORMAL BARRIER `#56` & `[MJ3A]` FORMAL BARRIER `#55`)**:
1. **FORMAL BARRIER `#56` (`[MK3A]` Exact `mod 3^k` Renewal Cauchy–Schwarz Obstruction)**:
   - Strict shell positivity `0 < shellL2P3 v_min p k` for ALL `v_min, p ∈ (0, 1), k : ℕ`;
   - Exact renewal quadratic identity `renewalQuad3 p k f = E_{k+1}[(L_p f)^2]` for every `f`;
   - Strict `> 1` Rayleigh quotient `1 < renewalQuad3 p k (hP3 v_min p k) / E_k[h_k^2]` for ALL
     `v_min, k ≥ 1, p ∈ (0, 1)` (with `h_k` supported strictly on `r_3 ≠ 0`, even at `γ = 0`, `p = 1/4`!),
     reproducing Wave 29's exact `k = 1` formula `3(1 - q + q^2) / (1 + q + q^2) = 1 + 2 p^2 / (1 + q + q^2)`;
2. **FORMAL BARRIER `#55` (`[MJ3A]` Exact `S_L`-Orbit Averaging Blindness & Conditional-Variance
   Double Falsification)**:
   - Exact `2`-doubling resolvent identity `(I - (1 - p) D_2)(G_p f) = p · D_2 f` and `L^2(U_3(N))`
     contraction `‖G_p f‖_2 ≤ ‖f‖_2` for the `v_min`-blind orbit-averaging operator `orbitAvgOp3 p N`;
   - Exact identical `L = 1` contraction `(orbitAvgOp3 p 1)^[m] (h_1 - 3/2) = (-(p/(2-p)))^m (h_1 - 3/2)`
     across ALL `v_min` (`TRUE = 1`, `V ≥ 2 = 2`, `SHIFT = 0`);
   - Exact joint `(U_L, S_L)` conditional-variance double falsification at `p = 1/2`:
     `condVarS3 1 (1/2) 1 = 16/9 = condVarS3 0 (1/2) 1 = condVarS3 2 (1/2) 1` and
     `condVarS3 1 (1/2) 2 = 13820/4851 < 1432/441 = condVarS3 0 (1/2) 2 = condVarS3 2 (1/2) 2`! -/
theorem formal_barriers_55_and_56_orbit_averaging_blindness_and_renewal_cs_obstruction :
    ((∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ k : ℕ, 0 < shellL2P3 v_min p k) ∧
      (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (k : ℕ) (f : ZMod (3 ^ k) → ℝ),
        renewalQuad3 p k f = (3 ^ (k + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (k + 1)), (syrStepLP3 v_min p k f y) ^ 2) ∧
      (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ k : ℕ, 1 ≤ k →
        (∀ x : ZMod (3 ^ k), x.val % 3 = 0 → hP3 v_min p k x = 0) ∧
        renewalQuad3 p k (hP3 v_min p k) =
          ((3 ^ k : ℝ)⁻¹ * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2) + shellL2P3 v_min p k ∧
        1 < renewalQuad3 p k (hP3 v_min p k) /
            ((3 ^ k : ℝ)⁻¹ * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2)) ∧
      (∀ (p : ℝ), 0 < p → p < 1 →
        let q := 1 - p
        renewalQuad3 p 1 (hP3 1 p 1) / ((3 ^ 1 : ℝ)⁻¹ * ∑ x : ZMod (3 ^ 1), hP3 1 p 1 x ^ 2) =
          3 * (1 - q + q ^ 2) / (1 + q + q ^ 2) ∧
        3 * (1 - q + q ^ 2) / (1 + q + q ^ 2) = 1 + 2 * p ^ 2 / (1 + q + q ^ 2))) ∧
    ((∀ (p : ℝ), 0 < p → p < 1 → ∀ (N : ℕ), 1 ≤ N → ∀ (f : ZMod (3 ^ N) → ℝ),
        (∀ u : ZMod (3 ^ N),
          orbitAvgOp3 p N f u - (1 - p) * orbitAvgOp3 p N f (2 * u) = p * f (2 * u)) ∧
        (∑ u ∈ activeUnitSet3 N, (orbitAvgOp3 p N f u) ^ 2 ≤
          ∑ u ∈ activeUnitSet3 N, (f u) ^ 2)) ∧
      (∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (m : ℕ) (u : ZMod (3 ^ 1)),
        u ∈ activeUnitSet3 1 →
          (orbitAvgOp3 p 1)^[m] (fun w => hP3 v_min p 1 w - 3 / 2) u =
            (-(p / (2 - p))) ^ m * (hP3 v_min p 1 u - 3 / 2)) ∧
      (condVarS3 1 (1 / 2 : ℝ) 1 = 16 / 9 ∧
        condVarS3 0 (1 / 2 : ℝ) 1 = 16 / 9 ∧
        condVarS3 2 (1 / 2 : ℝ) 1 = 16 / 9 ∧
        condVarS3 1 (1 / 2 : ℝ) 2 = 13820 / 4851 ∧
        condVarS3 0 (1 / 2 : ℝ) 2 = 1432 / 441 ∧
        condVarS3 2 (1 / 2 : ℝ) 2 = 1432 / 441 ∧
        condVarS3 1 (1 / 2 : ℝ) 2 < condVarS3 0 (1 / 2 : ℝ) 2)) :=
  ⟨barrier56_renewal_cs_obstruction_b34,
    ⟨fun _ hp0 hp1 _ hN f => orbitAvgOp3_resolvent_and_l2_b34 hp0 hp1 hN f,
     fun v_min _ hp0 hp1 m u hu => orbitAvgOp3_level1_blindness_b34 v_min hp0 hp1 m u hu,
     condVarS3_double_falsification_b34⟩⟩

/-! ============================================================================================
    §5. Grand Capstone Master Theorem
    ============================================================================================ -/

/-- **Batch 34 Grand Capstone Master Theorem (`100%` Pure Theory, ZERO Finite Tables!)**:
Unifies all four pillars of Batch 34:
1. Unconditional continuous-ray `3x + 1` exponential `L^q` blowup SHATTERING KL `0.84` TO
   `∀ γ ≤ 43/50` (`0.86`, `+0.02` above KL 2003!) via universal `∀ L ≥ 3` active-orbit collapse
   and `K = 4` truncated telescoping (`§1`);
2. First unconditional continuous-ray `5x + 1` super-eigenvalue (`∀ γ ≤ 8/17`, hence `∀ γ ≤ 47/100`),
   universal odd-`q` `L^∞` criticality & `u = 3^L - 1` exponential blowup (`γ > 1 - log_3 2`),
   and exact all-`L` (`∀ L ≥ 2, ∀ γ`) `P_B` `mod 9` stationary jump-rate identity (`§2`);
3. Exact `3`-line Dual-Walk First-Split Renewal Identity (`[MJ3B]`), Wall-1 `γ = 1` shell equivalence,
   Pillar 3 `l2NormSqZ` reconciliation, and exact `[MK3B]` `10/21` uncorrelated `h_1`-benchmark (`§3`);
4. Formal Barriers `#56` (`[MK3A]` `mod 3^k` Renewal Cauchy–Schwarz `> 1` everywhere) & `#55`
   (`[MJ3A]` `S_L`-Orbit Averaging Blindness & `L = 2` conditional-variance double falsification
   `13820/4851 < 1432/441`) (`§4`). -/
theorem continuous_ray_eighty_six_five_x_plus_one_linf_dual_walk_and_barriers5556_master :
    (∀ γ : ℝ, γ ≤ 43 / 50 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 4 ∧
        ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          (∀ k : ℕ, L ≤ k →
            (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
          (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) ∧
    ((∀ γ : ℝ, γ ≤ 8 / 17 →
        ∃ y : ℕ → ℝ, (∀ u ∈ U5 2, 0 < y u) ∧
          ∀ u ∈ U5 2, (1001 / 1000 : ℝ) * y u ≤ bellmanOp5 2 γ geomMean5 y u) ∧
      (∀ (q : ℕ), 3 ≤ q → ∀ γ : ℝ, ((q : ℝ) * pWeightQ q γ > 1 ↔ γ > gammaLInfQ q)) ∧
      (∀ γ : ℝ, gammaLInfQ 3 < γ → ¬ ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ u ∈ U3 L, perronZ γ L u ≤ C) ∧
      (∀ (L : ℕ), 2 ≤ L → ∀ (γ : ℝ),
        ∃ πB : ℕ → ℝ, (∀ u ∈ U3 L, 0 < πB u) ∧ ∑ u ∈ U3 L, πB u = 1 ∧
          (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) ∧
          2 * (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), πB u) +
            (∑ u ∈ (U3 L).filter (fun u => u % 9 = 8), πB u * pActB γ L u) = 1)) ∧
    ((∀ (v_min L : ℕ),
        shellL2P3 v_min (1 / 2 : ℝ) L =
          2 * ∑' d : ℕ, ((1 : ℝ) / 4) ^ (d + 1) *
            ((3 ^ L : ℝ)⁻¹ * ∑ x : ZMod (3 ^ L),
              hP3 v_min (1 / 2 : ℝ) L x * hP3 v_min (1 / 2 : ℝ) L ((t4Map3 L)^[d + 1] x))) ∧
      shellL2P3 1 (1 / 2 : ℝ) 1 = 10 / 21) ∧
    ((∀ (v_min : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ k : ℕ, 1 ≤ k →
        1 < renewalQuad3 p k (hP3 v_min p k) /
          ((3 ^ k : ℝ)⁻¹ * ∑ x : ZMod (3 ^ k), hP3 v_min p k x ^ 2)) ∧
      (condVarS3 1 (1 / 2 : ℝ) 2 = 13820 / 4851 ∧
        condVarS3 0 (1 / 2 : ℝ) 2 = 1432 / 441 ∧
        condVarS3 1 (1 / 2 : ℝ) 2 < condVarS3 0 (1 / 2 : ℝ) 2)) := by
  have h1 := unconditional_zero_table_continuous_ray_eighty_six_shattering_kl84
  have h2 := unconditional_five_x_plus_one_continuous_ray_linf_criticality_and_all_L_pb_mod9_identity
  have h3 := exact_dual_walk_first_split_renewal_identity_and_ten_twenty_firsts_benchmark
  have h4 := formal_barriers_55_and_56_orbit_averaging_blindness_and_renewal_cs_obstruction
  refine ⟨h1.2.2.2, ⟨h2.1.1, fun q hq γ => (h2.2.1.1 q hq γ).1,
      fun γ hgt => (h2.2.1.2 γ).2.2.2 hgt,
      fun L hL γ => by
        obtain ⟨πB, hpos, hsum, hstat, hid, _, _⟩ := (h2.2.2 L hL γ).2
        exact ⟨πB, hpos, hsum, hstat, hid⟩⟩,
    ⟨fun v_min L => (h3.2.1.1 v_min L).2, h3.2.2.2.2.2.2⟩,
    ⟨fun v_min p hp0 hp1 k hk => (h4.1.2.2.1 v_min p hp0 hp1 k hk).2.2,
      ⟨h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2⟩⟩⟩

end ContinuousRayEightySixZeroTableBlowupFiveXPlusOneLInfEntropyAndDualWalkRenewal
end
