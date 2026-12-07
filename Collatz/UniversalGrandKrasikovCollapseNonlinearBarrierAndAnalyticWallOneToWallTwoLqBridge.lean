module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Grand Universal Krasikov–Lagarias Collapse, Exact `F(x)` Tree-Distortion & Nonlinear Fixed-`3^k` Barriers, ZERO-SOLVER Analytic Exponential Wall-1 `⇒` Wall-2 `L^2`/`L^q` Bridge, and Exact `m < 4` vs `m > 4` Uniform-Equilibrium Bifurcation

This `100%` standalone, pure-Mathlib (ZERO `MeasureTheory`, ZERO `ℂ`, ZERO numeric certificate blobs!)
module formalizes **Phase 25 Pillar 3 Batch 26** (`[LH3]` + `[LI3]` + `[LJ3A/B/C]` + `[LK3A/B/C]`):

1. **§1 (`[LH3]` — Formal Barrier #32: Grand Universal Krasikov–Lagarias Collapse Theorem)**:
   - On the full `(mod (2^b · 3^k · M), #odd mod L)` state space (`b ≥ 0, k ≥ 1, M ≥ 1` with
     `Nat.Coprime M 6`, `L ≥ 1`), proves:
     (i) exact `2`-adic top-bit involution invariance (`2 * (x + 2^(b-1)) = 2 * x` and
         `(2 * (x + 2^(b-1)) - 1) * 3⁻¹ = (2 * x - 1) * 3⁻¹` in `ZMod (2^b)`),
     (ii) exact `(mod M, #odd mod L)` fiber-sum commutation
         `∑_{v,l} (A_{0,k,M,L}^d c)(u, 0, v, l) = (A_k^d (∑_{v,l} c))(u)` for ALL `d : ℕ`,
     (iii) exact constant upward lift `(A_{b,k,M,L}^d (Lift C))(u, x, v, l) = (A_k^d C)(u)`,
     (iv) exact double-sided `IFF` certificate collapse (`≥ λ · c` via fiber-max, `≤ λ · c` via
          fiber-min, and exact positive eigenvectors `= λ · c` via fiber-sum) showing that
          NO `(2^b · 3^k · M; #odd mod L)` refinement gains anything over `mod 3^k`!

2. **§2 (`[LI3]` + `[LJ3A]` — Formal Barriers #34 & #36)**:
   - **Formal Barrier #34 (Exact `F(x)` Tree-Distortion Linearization & Unconditional Deterministic
     `π_F(2^M) ≤ 6 · (2^M)^{7/10}` Ceiling)**:
     - Exact backward-tree linearization `F(2u) = 2 F(u)` and `F((2u - 1)/3) = 2 F(u) - 3` (`0` err);
     - Universal sharp sandwich `2^{L - 1} < F(x) ≤ 2^L` for ALL `x ≥ 2` reaching `1` in `L` steps;
     - Deterministic, ZERO-equidistribution Fibonacci Lyapunov bound `b_L + φ c_L ≤ φ^L`,
       `|S_L| ≤ 2 φ^L`, `φ^{10} < 2^7`, yielding `π_F(2^M) ≤ 6 · (2^M)^{7/10}` (`0.70 < 0.84` KL!),
       plus the exact `2 × 2` mod-`3` Perron eigenvalue `4 / 3` (`log_2(4/3) ≈ 0.41504`).
   - **Formal Barrier #36 (Universal Nonlinear / `L^p` / Cauchy–Schwarz Fixed-`3^k` KL Collapse)**:
     - Every feasible stationary vector `p` on `U_3(k)` lifts to an exact positive power-law counting
       solution `F_v(x) = p_v · x^γ` (`x > 0`) satisfying EVERY `3^k` conservation equality and
       even-preimage nonnegativity inequality identically, proving NO linear, quadratic, `L^p`,
       Cauchy–Schwarz, or nonlinear deduction from the fixed-`3^k` system alone can exceed `γ_KL(3^k)`.

3. **§3 (`[LJ3B]` + `[LK3A]` + `[LK3B]` — ZERO-SOLVER Analytic Wall-1 `⇒` Wall-2 `L^2` / `L^q` Bridge)**:
   - Exact fiber-averaging operator `T_γ` on `U_3(k)`: exact adjoint conservation
     `⟨T_γ f, p⟩ = ⟨f, Π_* p⟩`, exact feasibility preservation `KLFeasible3 k γ p → KLFeasible3 (k-1) γ (Π_* p)`,
     hence **`⟨T_γ^{k - 1} 1, p⟩ == 1`** IDENTICALLY for ALL `k ≥ 1`, ALL `γ`, and ALL feasible `p`,
     while `E[T_γ^{k - 1} 1] = h_3(γ)^{k - 1} > 1` grows exponentially for ALL `γ ∈ (0, 1)`!
   - Exact `2`-line `mod 9` Cauchy–Schwarz Wall-1 `⇒` Wall-2 theorem:
     `κ_2(p) ≥ 1 + (9 / 2) · (1 / 3 - ((2 / 3)^γ - 3^{-γ}))^2 > 1` for ALL `k ≥ 2`, `γ ∈ (0, 1)`.
   - Exact General Dual Cauchy–Schwarz Certificate Theorem:
     `κ_2(p) ≥ |U_3(k)| · y_0^2 / ‖dualGrad(y_0, y_eq, μ)‖_2^2` for ALL `k ≥ 2`, `y_0 > 0`, `μ ≥ 0`.
   - Exact `3`-Line `3`-Term Hölder `L^q` Bridge (ALL `q > 1`, ALL `s > 0`, ZERO solver!):
     `κ_q(p) := |U_3(k)|^{q - 1} ∑ p_u^q ≥ (E[(T_γ^{k - 1} 1)^{-s}])^{-(q - 1)}`.
   - Exact `L^2` Criticality of `T_γ` & Exact Second-Moment Recurrence:
     `q_2(γ) := 4^{-γ} + (1 / 3) (9 / 4)^γ` satisfies `q_2(1 / 2) = q_2(1) = 1` and
     `q_2(γ) < 1 ↔ γ ∈ (1 / 2, 1)`, together with the exact all-`k` identity
     `E[g_k^2] = q_2(γ) E[g_{k - 1}^2] + (2 / 3) (3 / 4)^γ E_w[g_{k - 1}(3w + 1) g_{k - 1}(w)]`.

4. **§4 (`[LJ3C]` + `[LK3C]` — Mandatory Brutal Falsification: Exact `m < 4` vs `m > 4` Bifurcation)**:
   - Proves `h_m(γ) := 2^{-γ} + (1 / m)(m / 2)^γ` is strictly convex with `h_m(1) = 1` and
     `h_m'(1) = (1 / 2) ln(m / 4)`, establishing that `m = 3` (`3x + 1`) is the **UNIQUE** odd `m ≥ 3`
     with `h_m(γ) > 1` on ALL of `(0, 1)`, whereas EVERY odd `m ≥ 5` possesses a UNIQUE sub-`1`
     uniform equilibrium `γ_unif ∈ (0, 1)` (`h_m(γ_unif) = 1`) where the EXACT uniform distribution
     `p_u ≡ 1 / |U_m(k)|` (`κ_q(p) = 1` for ALL `q > 1`) is `m^k`-feasible for ALL `k ≥ 2`,
     with explicit elementary brackets `γ_5 ∈ (1 / 2, 2 / 3)` (`5x + 1`) and `γ_7 ∈ (1 / 3, 1 / 2)`
     (`7x + 1`).

5. **§5: Capstone Master Theorem** unifying §§1–4.
-/

namespace UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge

open scoped BigOperators

/-! ============================================================================================
    §0. Core Pure-`ℕ` Residue Units `U_m(k)`, `U_3(k)`, Modular Halving & Exact Fiber Bijections
    ============================================================================================ -/

/-- The unit-residue set `U_m(k) := {u < m^k : m ∤ u}` modulo `m^k`. -/
def Um (m k : ℕ) : Finset ℕ :=
  (Finset.range (m ^ k)).filter (fun u => u % m ≠ 0)

/-- The `3`-adic unit-residue set `U_3(k) := {u < 3^k : 3 ∤ u}`. -/
def U3 (k : ℕ) : Finset ℕ := Um 3 k

/-- Active odd-branch residues `Act_3(k) := {u ∈ U_3(k) : u ≡ 2 or 8 (mod 9)}`. -/
def Act3 (k : ℕ) : Finset ℕ :=
  (U3 k).filter (fun u => u % 9 = 2 ∨ u % 9 = 8)

/-- Exact modular halving modulo any odd `M ≥ 1`: `2 * halfModOdd M u ≡ u (mod M)`. -/
def halfModOdd (M u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else (u + M) / 2

/-- Exact modular halving on `U_3(k)`. -/
def half3 (k u : ℕ) : ℕ := halfModOdd (3 ^ k) u

/-- Exact modular doubling on `U_3(k)`. -/
def dbl3 (k u : ℕ) : ℕ := (2 * u) % 3 ^ k

/-- Base odd-branch preimage modulo `3^(k - 1)`: `((2u - 1) / 3) mod 3^(k - 1)`. -/
def oddBase3 (k u : ℕ) : ℕ := ((2 * u - 1) / 3) % 3 ^ (k - 1)

/-- The `j`-th odd-branch lift (`j ∈ {0, 1, 2}`) modulo `3^k`. -/
def oddLift3 (k u j : ℕ) : ℕ := oddBase3 k u + j * 3 ^ (k - 1)

/-- Unique active parent in `Act_3(k)` whose odd lifts contain `v ∈ U_3(k)`. -/
def parentAct3 (k v : ℕ) : ℕ := half3 k ((3 * v + 1) % 3 ^ k)

private lemma odd_pow_of_odd_b26 {m : ℕ} (hm : m % 2 = 1) (k : ℕ) : (m ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih, hm]

private lemma pow_three_odd_b26 (k : ℕ) : (3 ^ k) % 2 = 1 :=
  odd_pow_of_odd_b26 (by decide) k

private lemma pow_three_pos_b26 (k : ℕ) : 0 < 3 ^ k := by positivity

private lemma nine_dvd_pow_three_b26 {k : ℕ} (hk : 2 ≤ k) : 9 ∣ 3 ^ k := by
  have h : 3 ^ k = 9 * 3 ^ (k - 2) := by
    have hsplit : k = 2 + (k - 2) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  exact ⟨3 ^ (k - 2), h⟩

private lemma three_dvd_pow_three_b26 {k : ℕ} (hk : 1 ≤ k) : 3 ∣ 3 ^ k := by
  have h : 3 ^ k = 3 * 3 ^ (k - 1) := by
    have hsplit : k = 1 + (k - 1) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  exact ⟨3 ^ (k - 1), h⟩

private lemma pow_three_succ_pred_b26 {k : ℕ} (hk : 1 ≤ k) : 3 ^ k = 3 * 3 ^ (k - 1) := by
  have hsplit : k = 1 + (k - 1) := by omega
  conv_lhs => rw [hsplit, pow_add]
  norm_num

private lemma halfModOdd_lt_b26 {M u : ℕ} (hM : M % 2 = 1) (hu : u < M) :
    halfModOdd M u < M := by
  unfold halfModOdd
  split_ifs <;> omega

private lemma two_mul_halfModOdd_mod_b26 {M u : ℕ} (hM : M % 2 = 1) (hu : u < M) :
    (2 * halfModOdd M u) % M = u := by
  unfold halfModOdd
  split_ifs with he
  · have h1 : 2 * (u / 2) = u := by omega
    rw [h1, Nat.mod_eq_of_lt hu]
  · have h1 : 2 * ((u + M) / 2) = u + M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma halfModOdd_two_mul_mod_b26 {M u : ℕ} (hM : M % 2 = 1) (hu : u < M) :
    halfModOdd M ((2 * u) % M) = u := by
  unfold halfModOdd
  by_cases hlt : 2 * u < M
  · rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega
  · have hge : M ≤ 2 * u := by omega
    have hlt2 : 2 * u - M < M := by omega
    have hmod : (2 * u) % M = 2 * u - M := by
      have h1 : 2 * u = (2 * u - M) + M := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    split_ifs <;> omega

private lemma halfModOdd_mod_ne_zero_b26 {m M u : ℕ} (hM : M % 2 = 1)
    (hdvd : m ∣ M) (hu : u < M) (hum : u % m ≠ 0) :
    halfModOdd M u % m ≠ 0 := by
  intro hzero
  have h1 : (2 * halfModOdd M u) % M = u := two_mul_halfModOdd_mod_b26 hM hu
  have h2 : (2 * halfModOdd M u) % m = u % m := by
    calc (2 * halfModOdd M u) % m
        = ((2 * halfModOdd M u) % M) % m := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = u % m := by rw [h1]
  have h3 : (2 * halfModOdd M u) % m = 0 := by
    rw [Nat.mul_mod, hzero]
    simp
  exact hum (h2.symm.trans h3)

private lemma dbl_mod_ne_zero_b26 {m M u : ℕ} (hm : m % 2 = 1) (hdvd : m ∣ M)
    (hum : u % m ≠ 0) : ((2 * u) % M) % m ≠ 0 := by
  rw [Nat.mod_mod_of_dvd _ hdvd]
  intro hzero
  have hcop : Nat.Coprime m 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  have hd : m ∣ 2 * u := Nat.dvd_of_mod_eq_zero hzero
  have hdu : m ∣ u := hcop.dvd_of_dvd_mul_left hd
  exact hum (Nat.mod_eq_zero_of_dvd hdu)

private lemma mem_Um_iff_b26 {m k u : ℕ} : u ∈ Um m k ↔ u < m ^ k ∧ u % m ≠ 0 := by
  simp [Um]

private lemma mem_U3_iff_b26 {k u : ℕ} : u ∈ U3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 :=
  mem_Um_iff_b26

private lemma mem_Act3_iff_b26 {k u : ℕ} :
    u ∈ Act3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  simp [Act3, U3, Um, and_assoc]

private lemma mem_Um_halfModOdd_b26 {m k u : ℕ} (hm : m % 2 = 1) (hk : 1 ≤ k)
    (hu : u ∈ Um m k) : halfModOdd (m ^ k) u ∈ Um m k := by
  rw [mem_Um_iff_b26] at hu ⊢
  have hM : (m ^ k) % 2 = 1 := odd_pow_of_odd_b26 hm k
  have hdvd : m ∣ m ^ k := dvd_pow_self m (by omega)
  exact ⟨halfModOdd_lt_b26 hM hu.1, halfModOdd_mod_ne_zero_b26 hM hdvd hu.1 hu.2⟩

private lemma mem_Um_dbl_b26 {m k u : ℕ} (hm : m % 2 = 1) (hk : 1 ≤ k)
    (hu : u ∈ Um m k) : (2 * u) % m ^ k ∈ Um m k := by
  rw [mem_Um_iff_b26] at hu ⊢
  have hmpos : 0 < m ^ k := by
    have : 0 < m := by omega
    positivity
  have hdvd : m ∣ m ^ k := dvd_pow_self m (by omega)
  exact ⟨Nat.mod_lt _ hmpos, dbl_mod_ne_zero_b26 hm hdvd hu.2⟩

private lemma mem_U3_half3_b26 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) :
    half3 k u ∈ U3 k :=
  mem_Um_halfModOdd_b26 (by decide) hk hu

private lemma mem_U3_dbl3_b26 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) :
    dbl3 k u ∈ U3 k :=
  mem_Um_dbl_b26 (by decide) hk hu

private lemma dbl3_half3_b26 {k u : ℕ} (hu : u < 3 ^ k) : dbl3 k (half3 k u) = u :=
  two_mul_halfModOdd_mod_b26 (pow_three_odd_b26 k) hu

private lemma half3_dbl3_b26 {k u : ℕ} (hu : u < 3 ^ k) : half3 k (dbl3 k u) = u :=
  halfModOdd_two_mul_mod_b26 (pow_three_odd_b26 k) hu

private lemma card_Um_b26 {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (Um m k).card = (m - 1) * m ^ (k - 1) := by
  have hmk : m ^ k = m * m ^ (k - 1) := by
    have hsplit : k = 1 + (k - 1) := by omega
    conv_lhs => rw [hsplit, pow_add]
    ring
  have hpart :
      (Finset.range (m ^ k)).card =
        ((Finset.range (m ^ k)).filter (fun u => u % m ≠ 0)).card +
        ((Finset.range (m ^ k)).filter (fun u => ¬ u % m ≠ 0)).card := by
    exact (Finset.card_filter_add_card_filter_not (s := Finset.range (m ^ k))
      (p := fun u => u % m ≠ 0)).symm
  have hzero_card :
      ((Finset.range (m ^ k)).filter (fun u => ¬ u % m ≠ 0)).card = m ^ (k - 1) := by
    have hbij :
        ((Finset.range (m ^ k)).filter (fun u => ¬ u % m ≠ 0)).card =
          (Finset.range (m ^ (k - 1))).card := by
      refine Finset.card_bij (fun u _ => u / m) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range, not_not] at hu ⊢
        rw [hmk] at hu
        exact Nat.div_lt_of_lt_mul (by linarith [hu.1])
      · intro u1 hu1 u2 hu2 hdiv
        simp only [Finset.mem_filter, Finset.mem_range, not_not] at hu1 hu2
        have h1 : u1 = m * (u1 / m) := by
          have := Nat.div_add_mod u1 m
          rw [hu1.2, add_zero] at this
          exact this.symm
        have h2 : u2 = m * (u2 / m) := by
          have := Nat.div_add_mod u2 m
          rw [hu2.2, add_zero] at this
          exact this.symm
        rw [h1, h2, hdiv]
      · intro q hq
        simp only [Finset.mem_range] at hq
        refine ⟨m * q, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range, not_not]
          rw [hmk]
          exact ⟨Nat.mul_lt_mul_of_pos_left hq (by omega), Nat.mul_mod_right m q⟩
        · exact Nat.mul_div_cancel_left q (by omega)
    simpa using hbij
  rw [Finset.card_range, hzero_card] at hpart
  have hpart' : m ^ k = (Um m k).card + m ^ (k - 1) := hpart
  have hmul : (m - 1) * m ^ (k - 1) + m ^ (k - 1) = m * m ^ (k - 1) := by
    cases m with
    | zero => omega
    | succ r =>
      simp only [Nat.add_sub_cancel]
      ring
  rw [hmk, ← hmul] at hpart'
  exact Nat.add_right_cancel hpart'.symm

private lemma card_U3_b26 {k : ℕ} (hk : 1 ≤ k) : (U3 k).card = 2 * 3 ^ (k - 1) := by
  simpa [U3] using card_Um_b26 (m := 3) (k := k) (by omega) hk

private lemma card_U3_pos_b26 {k : ℕ} (hk : 1 ≤ k) : 0 < (U3 k).card := by
  rw [card_U3_b26 hk]
  positivity

private lemma card_U3_ne_zero_real_b26 {k : ℕ} (hk : 1 ≤ k) : ((U3 k).card : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (card_U3_pos_b26 hk))

private lemma card_U3_pos_real_b26 {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < ((U3 k).card : ℝ) := by
  exact_mod_cast card_U3_pos_b26 hk

private lemma sum_U3_dbl3_b26 {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ U3 k, f (dbl3 k u) = ∑ v ∈ U3 k, f v := by
  refine Finset.sum_bij (fun u _ => dbl3 k u) ?_ ?_ ?_ ?_
  · intro u hu; exact mem_U3_dbl3_b26 hk hu
  · intro u1 hu1 u2 hu2 heq
    rw [mem_U3_iff_b26] at hu1 hu2
    have h1 := congrArg (half3 k) heq
    rwa [half3_dbl3_b26 hu1.1, half3_dbl3_b26 hu2.1] at h1
  · intro v hv
    refine ⟨half3 k v, mem_U3_half3_b26 hk hv, ?_⟩
    exact dbl3_half3_b26 ((mem_U3_iff_b26.1 hv).1)
  · intro _ _; rfl

private lemma sum_U3_half3_b26 {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ U3 k, f (half3 k u) = ∑ v ∈ U3 k, f v := by
  have h := sum_U3_dbl3_b26 hk (fun v => f (half3 k v))
  rw [← h]
  refine Finset.sum_congr rfl ?_
  intro u hu
  rw [half3_dbl3_b26 (mem_U3_iff_b26.1 hu).1]

private lemma sum_U3_fiber_b26 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ U3 k, f u = ∑ w ∈ U3 (k - 1), ∑ j ∈ Finset.range 3, f (w + j * 3 ^ (k - 1)) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b26 (by omega)
  have h3d : 3 ∣ 3 ^ (k - 1) := three_dvd_pow_three_b26 hk1
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 + p.2 * 3 ^ (k - 1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, mem_U3_iff_b26, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨hwlt, hwm⟩, hjlt⟩
    refine ⟨?_, ?_⟩
    · rw [h3k]
      have : p.2 ≤ 2 := by omega
      nlinarith
    · rcases h3d with ⟨t, ht⟩
      rw [ht]
      have : (p.1 + p.2 * (3 * t)) % 3 = p.1 % 3 := by
        have hrew : p.1 + p.2 * (3 * t) = p.1 + 3 * (p.2 * t) := by ring
        rw [hrew, Nat.add_mul_mod_self_left]
      rw [this]
      exact hwm
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, mem_U3_iff_b26, Finset.mem_range] at hp1 hp2
    have hpos : 0 < 3 ^ (k - 1) := pow_three_pos_b26 (k - 1)
    have hmod : p1.1 = p2.1 := by
      have h1 : (p1.1 + p1.2 * 3 ^ (k - 1)) % 3 ^ (k - 1) = p1.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp1.1.1]
      have h2 : (p2.1 + p2.2 * 3 ^ (k - 1)) % 3 ^ (k - 1) = p2.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2.1.1]
      rw [← h1, heq, h2]
    have hdiv : p1.2 = p2.2 := by
      have h1 : (p1.1 + p1.2 * 3 ^ (k - 1)) / 3 ^ (k - 1) = p1.2 := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp1.1.1, zero_add]
      have h2 : (p2.1 + p2.2 * 3 ^ (k - 1)) / 3 ^ (k - 1) = p2.2 := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp2.1.1, zero_add]
      rw [← h1, heq, h2]
    exact Prod.ext hmod hdiv
  · intro u hu
    rw [mem_U3_iff_b26] at hu
    have hpos : 0 < 3 ^ (k - 1) := pow_three_pos_b26 (k - 1)
    refine ⟨(u % 3 ^ (k - 1), u / 3 ^ (k - 1)), ?_, ?_⟩
    · simp only [Finset.mem_product, mem_U3_iff_b26, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt u hpos, ?_⟩, ?_⟩
      · rw [Nat.mod_mod_of_dvd u h3d]
        exact hu.2
      · rw [h3k] at hu
        exact Nat.div_lt_of_lt_mul (by linarith [hu.1])
    · dsimp
      have := Nat.mod_add_div u (3 ^ (k - 1))
      linarith
  · intro _ _; rfl

private lemma oddBase3_mem_U3_b26 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    oddBase3 k u ∈ U3 (k - 1) := by
  rw [mem_Act3_iff_b26] at hu
  rw [mem_U3_iff_b26]
  have hpos : 0 < 3 ^ (k - 1) := pow_three_pos_b26 (k - 1)
  have h3d : 3 ∣ 3 ^ (k - 1) := three_dvd_pow_three_b26 (by omega)
  refine ⟨Nat.mod_lt _ hpos, ?_⟩
  unfold oddBase3
  rw [Nat.mod_mod_of_dvd _ h3d]
  omega

private lemma oddLift3_mem_U3_b26 {k u j : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) (hj : j < 3) :
    oddLift3 k u j ∈ U3 k := by
  have hb := oddBase3_mem_U3_b26 hk hu
  rw [mem_U3_iff_b26] at hb ⊢
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b26 (by omega)
  have h3d : 3 ∣ 3 ^ (k - 1) := three_dvd_pow_three_b26 (by omega)
  unfold oddLift3
  refine ⟨?_, ?_⟩
  · rw [h3k]
    have : j ≤ 2 := by omega
    nlinarith [hb.1]
  · rcases h3d with ⟨t, ht⟩
    rw [ht]
    have hrew : oddBase3 k u + j * (3 * t) = oddBase3 k u + 3 * (j * t) := by ring
    rw [hrew, Nat.add_mul_mod_self_left]
    exact hb.2

private lemma parentAct3_mem_Act3_b26 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 k) :
    parentAct3 k v ∈ Act3 k := by
  rw [mem_U3_iff_b26] at hv
  rw [mem_Act3_iff_b26]
  have hpos : 0 < 3 ^ k := pow_three_pos_b26 k
  have hodd : (3 ^ k) % 2 = 1 := pow_three_odd_b26 k
  have h9 : 9 ∣ 3 ^ k := nine_dvd_pow_three_b26 hk
  have hlt : (3 * v + 1) % 3 ^ k < 3 ^ k := Nat.mod_lt _ hpos
  have hplt : parentAct3 k v < 3 ^ k := halfModOdd_lt_b26 hodd hlt
  have h2p : (2 * parentAct3 k v) % 3 ^ k = (3 * v + 1) % 3 ^ k :=
    two_mul_halfModOdd_mod_b26 hodd hlt
  have h2p9 : (2 * parentAct3 k v) % 9 = (3 * v + 1) % 9 := by
    have h1 := congrArg (· % 9) h2p
    rw [Nat.mod_mod_of_dvd _ h9, Nat.mod_mod_of_dvd _ h9] at h1
    exact h1
  have hv3 : v % 3 = 1 ∨ v % 3 = 2 := by omega
  have h9val : (3 * v + 1) % 9 = 4 ∨ (3 * v + 1) % 9 = 7 := by omega
  have hp9 : parentAct3 k v % 9 = 2 ∨ parentAct3 k v % 9 = 8 := by omega
  refine ⟨hplt, ?_, hp9⟩
  omega

private lemma three_mul_oddLift3_add_one_mod_b26 {k u j : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    (3 * oddLift3 k u j + 1) % 3 ^ k = (2 * u) % 3 ^ k := by
  rw [mem_Act3_iff_b26] at hu
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b26 (by omega)
  have h3div : 3 * ((2 * u - 1) / 3) = 2 * u - 1 := by omega
  have hge1 : 1 ≤ 2 * u := by omega
  unfold oddLift3 oddBase3
  have h1 : (3 * (((2 * u - 1) / 3) % 3 ^ (k - 1) + j * 3 ^ (k - 1)) + 1) % 3 ^ k =
      (3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) + 1) % 3 ^ k := by
    have hrew :
        3 * (((2 * u - 1) / 3) % 3 ^ (k - 1) + j * 3 ^ (k - 1)) + 1 =
          (3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) + 1) + j * 3 ^ k := by
      rw [h3k]; ring
    rw [hrew, Nat.add_mul_mod_self_right]
  rw [h1]
  have h2 : 3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) + 1 +
      3 ^ k * (((2 * u - 1) / 3) / 3 ^ (k - 1)) = 2 * u := by
    have hmd := Nat.mod_add_div ((2 * u - 1) / 3) (3 ^ (k - 1))
    have hmul : 3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) +
        3 * (3 ^ (k - 1) * (((2 * u - 1) / 3) / 3 ^ (k - 1))) = 2 * u - 1 := by
      linarith [hmd, h3div]
    have h3eq : 3 * (3 ^ (k - 1) * (((2 * u - 1) / 3) / 3 ^ (k - 1))) =
        3 ^ k * (((2 * u - 1) / 3) / 3 ^ (k - 1)) := by
      rw [h3k]; ring
    omega
  conv_rhs => rw [← h2]
  rw [Nat.add_mul_mod_self_left]

private lemma parentAct3_oddLift3_b26 {k u j : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    parentAct3 k (oddLift3 k u j) = u := by
  unfold parentAct3
  rw [three_mul_oddLift3_add_one_mod_b26 hk hu]
  exact half3_dbl3_b26 (mem_Act3_iff_b26.1 hu).1

private lemma oddBase3_parentAct3_b26 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 k) :
    oddBase3 k (parentAct3 k v) = v % 3 ^ (k - 1) := by
  have hp := parentAct3_mem_Act3_b26 hk hv
  rw [mem_Act3_iff_b26] at hp
  have hpos : 0 < 3 ^ k := pow_three_pos_b26 k
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b26 (by omega)
  have h2p : (2 * parentAct3 k v) % 3 ^ k = (3 * v + 1) % 3 ^ k := by
    unfold parentAct3
    exact two_mul_halfModOdd_mod_b26 (pow_three_odd_b26 k) (Nat.mod_lt _ hpos)
  have h2p_ge : 1 ≤ 2 * parentAct3 k v := by omega
  have h3div : 3 * ((2 * parentAct3 k v - 1) / 3) = 2 * parentAct3 k v - 1 := by omega
  -- Since (2 * u) % (3 * M) = (3 * v + 1) % (3 * M), we have (2 * u - 1) % (3 * M) = (3 * v) % (3 * M)
  have hcongr : (2 * parentAct3 k v - 1) % (3 ^ k) = (3 * v) % (3 ^ k) := by
    have hq1 := Nat.div_add_mod (2 * parentAct3 k v) (3 ^ k)
    have hq2 := Nat.div_add_mod (3 * v + 1) (3 ^ k)
    have hr_pos : 1 ≤ (3 * v + 1) % 3 ^ k := by
      have h3d : 3 ∣ 3 ^ k := three_dvd_pow_three_b26 (by omega)
      have hmod3 : ((3 * v + 1) % 3 ^ k) % 3 = 1 := by
        rw [Nat.mod_mod_of_dvd _ h3d]
        omega
      omega
    have h1 : (2 * parentAct3 k v - 1) % 3 ^ k = (2 * parentAct3 k v) % 3 ^ k - 1 := by
      have heq : 2 * parentAct3 k v - 1 =
          3 ^ k * (2 * parentAct3 k v / 3 ^ k) + ((2 * parentAct3 k v) % 3 ^ k - 1) := by
        omega
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (3 * v) % 3 ^ k = (3 * v + 1) % 3 ^ k - 1 := by
      have heq : 3 * v =
          3 ^ k * ((3 * v + 1) / 3 ^ k) + ((3 * v + 1) % 3 ^ k - 1) := by
        omega
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, h2p]
  unfold oddBase3
  have hdiv : ((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1) =
      ((2 * parentAct3 k v - 1) % (3 * 3 ^ (k - 1))) / 3 := by
    have hq := Nat.div_add_mod ((2 * parentAct3 k v - 1) / 3) (3 ^ (k - 1))
    have hrew : 2 * parentAct3 k v - 1 =
        (3 * 3 ^ (k - 1)) * (((2 * parentAct3 k v - 1) / 3) / 3 ^ (k - 1)) +
        3 * (((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1)) := by
      linarith [hq, h3div]
    have hlt : 3 * (((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1)) < 3 * 3 ^ (k - 1) := by
      have := Nat.mod_lt ((2 * parentAct3 k v - 1) / 3) (pow_three_pos_b26 (k - 1))
      omega
    have hmod_eq : (2 * parentAct3 k v - 1) % (3 * 3 ^ (k - 1)) =
        3 * (((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1)) := by
      conv_lhs => rw [hrew]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod_eq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv, ← h3k, hcongr, h3k, Nat.mul_mod_mul_left]
  omega

private lemma sum_U3_eq_sum_Act3_oddLift3_b26 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ v ∈ U3 k, f v = ∑ u ∈ Act3 k, ∑ j ∈ Finset.range 3, f (oddLift3 k u j) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b26 (by omega)
  have hpos : 0 < 3 ^ (k - 1) := pow_three_pos_b26 (k - 1)
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => oddLift3 k p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    exact oddLift3_mem_U3_b26 hk hp.1 hp.2
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
    have hu : p1.1 = p2.1 := by
      have h1 := congrArg (parentAct3 k) heq
      rwa [parentAct3_oddLift3_b26 hk hp1.1, parentAct3_oddLift3_b26 hk hp2.1] at h1
    have hj : p1.2 = p2.2 := by
      unfold oddLift3 at heq
      rw [hu] at heq
      have hlt : oddBase3 k p2.1 < 3 ^ (k - 1) := Nat.mod_lt _ hpos
      have h1 : (oddBase3 k p2.1 + p1.2 * 3 ^ (k - 1)) / 3 ^ (k - 1) = p1.2 := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
      have h2 : (oddBase3 k p2.1 + p2.2 * 3 ^ (k - 1)) / 3 ^ (k - 1) = p2.2 := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
      rw [← h1, heq, h2]
    exact Prod.ext hu hj
  · intro v hv
    refine ⟨(parentAct3 k v, v / 3 ^ (k - 1)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      refine ⟨parentAct3_mem_Act3_b26 hk hv, ?_⟩
      have hvlt : v < 3 * 3 ^ (k - 1) := by rw [← h3k]; exact (mem_U3_iff_b26.1 hv).1
      exact Nat.div_lt_of_lt_mul (by linarith)
    · dsimp
      unfold oddLift3
      rw [oddBase3_parentAct3_b26 hk hv]
      have := Nat.mod_add_div v (3 ^ (k - 1))
      linarith
  · intro _ _; rfl

private lemma sum_Act3_oddBase3_b26 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ Act3 k, f (oddBase3 k u) = ∑ w ∈ U3 (k - 1), f w := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b26 (by omega)
  refine Finset.sum_bij (fun u _ => oddBase3 k u) ?_ ?_ ?_ ?_
  · intro u hu; exact oddBase3_mem_U3_b26 hk hu
  · intro u1 hu1 u2 hu2 heq
    have h1 : oddLift3 k u1 0 = oddLift3 k u2 0 := by simp [oddLift3, heq]
    have h2 := congrArg (parentAct3 k) h1
    rwa [parentAct3_oddLift3_b26 hk hu1, parentAct3_oddLift3_b26 hk hu2] at h2
  · intro w hw
    have hwU : w ∈ U3 k := by
      rw [mem_U3_iff_b26] at hw ⊢
      refine ⟨?_, hw.2⟩
      rw [h3k]
      linarith [hw.1, pow_three_pos_b26 (k - 1)]
    refine ⟨parentAct3 k w, parentAct3_mem_Act3_b26 hk hwU, ?_⟩
    rw [oddBase3_parentAct3_b26 hk hwU, Nat.mod_eq_of_lt (mem_U3_iff_b26.1 hw).1]
  · intro _ _; rfl

private lemma dbl3_mod_pred_of_Act3_b26 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    (2 * u) % 3 ^ (k - 1) = (3 * oddBase3 k u + 1) % 3 ^ (k - 1) := by
  have h := three_mul_oddLift3_add_one_mod_b26 (j := 0) hk hu
  simp only [oddLift3, zero_mul, add_zero] at h
  have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by rw [pow_three_succ_pred_b26 (by omega)]; ring⟩
  have h2 := congrArg (· % 3 ^ (k - 1)) h
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h2
  exact h2.symm

private lemma card_Act3_b26 {k : ℕ} (hk : 2 ≤ k) : (Act3 k).card = 2 * 3 ^ (k - 2) := by
  have h1 : ((Act3 k).card : ℝ) = ((U3 (k - 1)).card : ℝ) := by
    simpa using sum_Act3_oddBase3_b26 hk (fun _ => (1 : ℝ))
  have h2 : (Act3 k).card = (U3 (k - 1)).card := by exact_mod_cast h1
  rw [h2, card_U3_b26 (by omega)]
  have : k - 1 - 1 = k - 2 := by omega
  rw [this]

/-! ============================================================================================
    §1. `[LH3]` Formal Barrier #32: Grand Universal Krasikov–Lagarias Collapse Theorem
        on `mod (2^b · 3^k · M)` × `#odd mod L`
    ============================================================================================ -/

/-- Exact `1`-step Krasikov–Lagarias backward-tree transfer operator on `U_3(k)` with arbitrary
nonnegative weights `w2, w32` (at `w2 = 2^{-γ}`, `w32 = (1/3)(3/2)^γ`). -/
def klOp3 (k : ℕ) (w2 w32 : ℝ) (c : ℕ → ℝ) (u : ℕ) : ℝ :=
  w2 * c ((2 * u) % 3 ^ k) +
    if u % 3 = 2 then
      ∑ j ∈ Finset.range 3,
        if (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ≠ 0) then
          w32 * c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k)
        else 0
    else 0

/-- Full `(mod (2^b · 3^k · M), #odd mod L)`-refined Krasikov–Lagarias backward-tree transfer
operator acting on `(u : ℕ, x : ZMod (2^b), v : ZMod M, l : ZMod L)`. -/
def klOp3BML (b k M L : ℕ) (w2 w32 : ℝ)
    (c : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L → ℝ)
    (s : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L) : ℝ :=
  w2 * c ((2 * s.1) % 3 ^ k, 2 * s.2.1, 2 * s.2.2.1, s.2.2.2) +
    if s.1 % 3 = 2 then
      ∑ j ∈ Finset.range 3,
        if (((2 * s.1 - 1) / 3 + j * 3 ^ (k - 1)) % 3 ≠ 0) then
          w32 * c (((2 * s.1 - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k,
            (2 * s.2.1 - 1) * (3 : ZMod (2 ^ b))⁻¹,
            (2 * s.2.2.1 - 1) * (3 : ZMod M)⁻¹,
            s.2.2.2 + 1)
        else 0
    else 0

private lemma two_adic_top_bit_involution_b26 {b : ℕ} (hb : 1 ≤ b) (x : ZMod (2 ^ b)) :
    2 * (x + (2 ^ (b - 1) : ZMod (2 ^ b))) = 2 * x ∧
    (2 * (x + (2 ^ (b - 1) : ZMod (2 ^ b))) - 1) * (3 : ZMod (2 ^ b))⁻¹ =
      (2 * x - 1) * (3 : ZMod (2 ^ b))⁻¹ := by
  have h2 : (2 : ZMod (2 ^ b)) * (2 ^ (b - 1) : ZMod (2 ^ b)) = 0 := by
    have hsplit : b = 1 + (b - 1) := by omega
    have hnat : 2 * 2 ^ (b - 1) = 2 ^ b := by
      conv_rhs => rw [hsplit, pow_add]
      ring
    have hcast : ((2 * 2 ^ (b - 1) : ℕ) : ZMod (2 ^ b)) = 0 := by
      rw [hnat, ZMod.natCast_self]
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  have h1 : 2 * (x + (2 ^ (b - 1) : ZMod (2 ^ b))) = 2 * x := by
    calc 2 * (x + (2 ^ (b - 1) : ZMod (2 ^ b)))
        = 2 * x + 2 * (2 ^ (b - 1) : ZMod (2 ^ b)) := by ring
      _ = 2 * x + 0 := by rw [h2]
      _ = 2 * x := add_zero _
  exact ⟨h1, by rw [h1]⟩

private lemma zmod_mul_two_bijective_b26 {M : ℕ} [NeZero M] (hcop : Nat.Coprime M 6) :
    Function.Bijective (fun v : ZMod M => (2 : ZMod M) * v) := by
  have hcop2 : Nat.Coprime 2 M := Nat.coprime_comm.1 (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hcop)
  have hu : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).2 hcop2
  rcases hu with ⟨u, hu⟩
  rw [← hu]
  refine ⟨fun a b hab => ?_, fun y => ⟨((u⁻¹ : (ZMod M)ˣ) : ZMod M) * y, ?_⟩⟩
  · dsimp at hab
    have h := congrArg (fun z : ZMod M => ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * z) hab
    simpa [← mul_assoc] using h
  · simp [← mul_assoc]

private lemma zmod_odd_lift_bijective_b26 {M : ℕ} [NeZero M] (hcop : Nat.Coprime M 6) :
    Function.Bijective (fun v : ZMod M => (2 * v - 1) * (3 : ZMod M)⁻¹) := by
  have hcop2 : Nat.Coprime 2 M := Nat.coprime_comm.1 (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hcop)
  have hcop3 : Nat.Coprime 3 M := Nat.coprime_comm.1 (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hcop)
  have hu2 : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).2 hcop2
  have hu3 : IsUnit (3 : ZMod M) := (ZMod.isUnit_iff_coprime 3 M).2 hcop3
  have hinv3 : (3 : ZMod M) * (3 : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit 3 hu3
  have hinv3' : (3 : ZMod M)⁻¹ * (3 : ZMod M) = 1 := by rw [mul_comm]; exact hinv3
  have hinv2 : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit 2 hu2
  refine ⟨fun a b hab => ?_, fun y => ⟨(3 * y + 1) * (2 : ZMod M)⁻¹, ?_⟩⟩
  · have h1 := congrArg (fun z => z * (3 : ZMod M)) hab
    simp only [mul_assoc, hinv3', mul_one] at h1
    have h2 : (2 : ZMod M) * a = (2 : ZMod M) * b := sub_left_inj.1 h1
    have h3 := congrArg (fun z => (2 : ZMod M)⁻¹ * z) h2
    simp only [← mul_assoc, mul_comm (2 : ZMod M)⁻¹ (2 : ZMod M), hinv2, one_mul] at h3
    exact h3
  · calc (2 * ((3 * y + 1) * (2 : ZMod M)⁻¹) - 1) * (3 : ZMod M)⁻¹
        = ((3 * y + 1) * ((2 : ZMod M) * (2 : ZMod M)⁻¹) - 1) * (3 : ZMod M)⁻¹ := by ring
      _ = ((3 * y + 1) * 1 - 1) * (3 : ZMod M)⁻¹ := by rw [hinv2]
      _ = y * ((3 : ZMod M) * (3 : ZMod M)⁻¹) := by ring
      _ = y := by rw [hinv3, mul_one]

private lemma zmod_add_one_bijective_b26 {L : ℕ} [NeZero L] :
    Function.Bijective (fun l : ZMod L => l + 1) :=
  ⟨fun _ _ hab => add_right_cancel hab, fun y => ⟨y - 1, sub_add_cancel y 1⟩⟩

private lemma klOp3_mono_b26 {k : ℕ} {w2 w32 : ℝ} (hw2 : 0 ≤ w2) (hw32 : 0 ≤ w32)
    {c1 c2 : ℕ → ℝ} (hle : ∀ u, c1 u ≤ c2 u) (u : ℕ) :
    klOp3 k w2 w32 c1 u ≤ klOp3 k w2 w32 c2 u := by
  unfold klOp3
  refine add_le_add (mul_le_mul_of_nonneg_left (hle _) hw2) ?_
  split_ifs
  · refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hle _) hw32
    · exact le_rfl
  · exact le_rfl

private lemma klOp3BML_mono_b26 {b k M L : ℕ} {w2 w32 : ℝ} (hw2 : 0 ≤ w2) (hw32 : 0 ≤ w32)
    {c1 c2 : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L → ℝ} (hle : ∀ s, c1 s ≤ c2 s)
    (s : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L) :
    klOp3BML b k M L w2 w32 c1 s ≤ klOp3BML b k M L w2 w32 c2 s := by
  unfold klOp3BML
  refine add_le_add (mul_le_mul_of_nonneg_left (hle _) hw2) ?_
  split_ifs
  · refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hle _) hw32
    · exact le_rfl
  · exact le_rfl

private lemma klOp3BML_iter_mono_b26 {b k M L : ℕ} {w2 w32 : ℝ} (hw2 : 0 ≤ w2) (hw32 : 0 ≤ w32)
    (d : ℕ) {c1 c2 : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L → ℝ} (hle : ∀ s, c1 s ≤ c2 s) :
    ∀ s, (klOp3BML b k M L w2 w32)^[d] c1 s ≤ (klOp3BML b k M L w2 w32)^[d] c2 s := by
  induction d with
  | zero => exact hle
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact klOp3BML_mono_b26 hw2 hw32 ih s

private lemma klOp3BML_lift_b26 (b k M L : ℕ) (w2 w32 : ℝ) (C : ℕ → ℝ)
    (s : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L) :
    klOp3BML b k M L w2 w32 (fun t => C t.1) s = klOp3 k w2 w32 C s.1 := by
  rfl

private lemma klOp3BML_iter_lift_b26 (b k M L : ℕ) (w2 w32 : ℝ) (d : ℕ) (C : ℕ → ℝ) :
    ∀ s : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L,
      (klOp3BML b k M L w2 w32)^[d] (fun t => C t.1) s = (klOp3 k w2 w32)^[d] C s.1 := by
  induction d with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (klOp3BML b k M L w2 w32)^[n] (fun t => C t.1) =
        fun t => (klOp3 k w2 w32)^[n] C t.1 := funext ih
    rw [heq]
    rfl

private lemma klOp3BML_fiber_sum_one_b26 {k M L : ℕ} [NeZero M] [NeZero L]
    (hcop : Nat.Coprime M 6) (w2 w32 : ℝ)
    (c : ℕ × ZMod 1 × ZMod M × ZMod L → ℝ) (u : ℕ) :
    ∑ v : ZMod M, ∑ l : ZMod L, klOp3BML 0 k M L w2 w32 c (u, 0, v, l) =
      klOp3 k w2 w32 (fun u' => ∑ v : ZMod M, ∑ l : ZMod L, c (u', 0, v, l)) u := by
  have h2bij := zmod_mul_two_bijective_b26 (M := M) hcop
  have h3bij := zmod_odd_lift_bijective_b26 (M := M) hcop
  have hlbij := zmod_add_one_bijective_b26 (L := L)
  have hzero : ∀ x : ZMod 1, x = 0 := fun x => Subsingleton.elim x 0
  unfold klOp3BML klOp3
  simp only [hzero (2 * (0 : ZMod 1)), hzero ((0 - 1) * (3 : ZMod 1)⁻¹)]
  simp only [Finset.sum_add_distrib]
  congr 1
  · simp only [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_bijective (fun v : ZMod M => (2 : ZMod M) * v) h2bij _ _ (fun _ => rfl)
  · split_ifs with hu2
    · trans (∑ j ∈ Finset.range 3,
          ∑ v : ZMod M, ∑ l : ZMod L,
            if (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ≠ 0) then
              w32 * c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k, 0,
                (2 * v - 1) * (3 : ZMod M)⁻¹, l + 1)
            else 0)
      · calc
            (∑ v : ZMod M, ∑ l : ZMod L, ∑ j ∈ Finset.range 3,
              if (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ≠ 0) then
                w32 * c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k, 0,
                  (2 * v - 1) * (3 : ZMod M)⁻¹, l + 1)
              else 0)
            = ∑ v : ZMod M, ∑ j ∈ Finset.range 3, ∑ l : ZMod L,
              if (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ≠ 0) then
                w32 * c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k, 0,
                  (2 * v - 1) * (3 : ZMod M)⁻¹, l + 1)
              else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      · refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hmod
        · simp only [← Finset.mul_sum]
          congr 1
          have hstep :
              (∑ v : ZMod M, ∑ l : ZMod L,
                c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k, 0,
                  (2 * v - 1) * (3 : ZMod M)⁻¹, l + 1)) =
              (∑ v : ZMod M, ∑ l : ZMod L,
                c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k, 0,
                  (2 * v - 1) * (3 : ZMod M)⁻¹, l)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            exact Fintype.sum_bijective (fun l : ZMod L => l + 1) hlbij
              (fun l => c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k, 0,
                (2 * v - 1) * (3 : ZMod M)⁻¹, l + 1))
              (fun l => c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k, 0,
                (2 * v - 1) * (3 : ZMod M)⁻¹, l))
              (fun _ => rfl)
          rw [hstep]
          exact Fintype.sum_bijective (fun v : ZMod M => (2 * v - 1) * (3 : ZMod M)⁻¹) h3bij
            (fun v => ∑ l : ZMod L,
              c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k, 0,
                (2 * v - 1) * (3 : ZMod M)⁻¹, l))
            (fun v => ∑ l : ZMod L,
              c (((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k, 0, v, l))
            (fun _ => rfl)
        · simp
    · simp

private lemma klOp3BML_fiber_sum_iter_b26 {k M L : ℕ} [NeZero M] [NeZero L]
    (hcop : Nat.Coprime M 6) (w2 w32 : ℝ) (d : ℕ)
    (c : ℕ × ZMod 1 × ZMod M × ZMod L → ℝ) (u : ℕ) :
    ∑ v : ZMod M, ∑ l : ZMod L, (klOp3BML 0 k M L w2 w32)^[d] c (u, 0, v, l) =
      (klOp3 k w2 w32)^[d] (fun u' => ∑ v : ZMod M, ∑ l : ZMod L, c (u', 0, v, l)) u := by
  induction d generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [klOp3BML_fiber_sum_one_b26 hcop w2 w32 ((klOp3BML 0 k M L w2 w32)^[n] c) u]
    congr 1
    funext u'
    exact ih u'

private lemma klOp3_closed_on_U3_b26 {k : ℕ} (hk : 1 ≤ k) (w2 w32 : ℝ)
    {c1 c2 : ℕ → ℝ} (heq : ∀ u ∈ U3 k, c1 u = c2 u) (u : ℕ) (hu : u ∈ U3 k) :
    klOp3 k w2 w32 c1 u = klOp3 k w2 w32 c2 u := by
  unfold klOp3
  have hdbl : (2 * u) % 3 ^ k ∈ U3 k := mem_U3_dbl3_b26 hk hu
  rw [heq _ hdbl]
  congr 1
  split_ifs with h2
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hmod
    · have hmem : ((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k ∈ U3 k := by
        rw [mem_U3_iff_b26]
        refine ⟨Nat.mod_lt _ (pow_three_pos_b26 k), ?_⟩
        rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b26 hk)]
        exact hmod
      rw [heq _ hmem]
    · rfl
  · rfl

private lemma klOp3BML_closed_on_U3_b26 {b k M L : ℕ} (hk : 1 ≤ k) (w2 w32 : ℝ)
    {c1 c2 : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L → ℝ}
    (heq : ∀ u ∈ U3 k, ∀ x v l, c1 (u, x, v, l) = c2 (u, x, v, l))
    (u : ℕ) (hu : u ∈ U3 k) (x : ZMod (2 ^ b)) (v : ZMod M) (l : ZMod L) :
    klOp3BML b k M L w2 w32 c1 (u, x, v, l) = klOp3BML b k M L w2 w32 c2 (u, x, v, l) := by
  unfold klOp3BML
  have hdbl : (2 * u) % 3 ^ k ∈ U3 k := mem_U3_dbl3_b26 hk hu
  rw [heq _ hdbl]
  congr 1
  split_ifs with h2
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hmod
    · have hmem : ((2 * u - 1) / 3 + j * 3 ^ (k - 1)) % 3 ^ k ∈ U3 k := by
        rw [mem_U3_iff_b26]
        refine ⟨Nat.mod_lt _ (pow_three_pos_b26 k), ?_⟩
        rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b26 hk)]
        exact hmod
      rw [heq _ hmem]
    · rfl
  · rfl

private lemma klOp3BML_iter_closed_on_U3_b26 {b k M L : ℕ} (hk : 1 ≤ k) (w2 w32 : ℝ) (d : ℕ)
    {c1 c2 : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L → ℝ}
    (heq : ∀ u ∈ U3 k, ∀ x v l, c1 (u, x, v, l) = c2 (u, x, v, l)) :
    ∀ u ∈ U3 k, ∀ x v l,
      (klOp3BML b k M L w2 w32)^[d] c1 (u, x, v, l) =
      (klOp3BML b k M L w2 w32)^[d] c2 (u, x, v, l) := by
  induction d with
  | zero => exact heq
  | succ n ih =>
    intro u hu x v l
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact klOp3BML_closed_on_U3_b26 hk w2 w32 ih u hu x v l

/-- **Theorem 1 (`[LH3]` — Formal Barrier #32: Grand Universal Krasikov–Lagarias Collapse Theorem)**:
For ALL `b ≥ 0`, `k ≥ 1`, `M ≥ 1` with `Nat.Coprime M 6`, `L ≥ 1`, `d : ℕ`, `w2 ≥ 0`, `w32 ≥ 0`,
and `λ : ℝ`:
1. **Exact `2`-adic top-bit involution (`b ≥ 1`)**: `x ↦ x + 2^{b-1}` leaves BOTH even and odd
   `ZMod (2^b)` lift coordinates identical.
2. **Exact `(mod M, #odd mod L)` fiber-sum commutation (`b = 0`)**: summing over `ZMod M × ZMod L`
   intertwines `(klOp3BML 0 k M L)^[d]` with `(klOp3 k)^[d]` identically.
3. **Exact constant upward lift**: lifting `C : ℕ → ℝ` trivially to `(u, x, v, l) ↦ C u` intertwines
   `(klOp3 k)^[d]` with `(klOp3BML b k M L)^[d]` identically.
4. **Exact double-sided `IFF` certificate collapse (`≥ λ · c` and `≤ λ · c`)**: ANY positive `d`-step
   Krasikov–Lagarias certificate on `mod (2^b · 3^k · M)` × `#odd mod L` collapses with ZERO loss to
   a positive `d`-step certificate on `mod 3^k` alone (and conversely).
5. **Exact positive eigenvector equivalence (`b = 0`)**: positive eigenvectors of `A_{0,k,M,L}^d`
   with eigenvalue `λ` exist if and only if positive eigenvectors of `A_k^d` with the SAME `λ` exist. -/
theorem grand_universal_krasikov_lagarias_collapse_barrier32
    (b k M L d : ℕ) [NeZero M] [NeZero L]
    (hk : 1 ≤ k) (hcop : Nat.Coprime M 6)
    {w2 w32 lam : ℝ} (hw2 : 0 ≤ w2) (hw32 : 0 ≤ w32) :
    (1 ≤ b → ∀ x : ZMod (2 ^ b),
      2 * (x + (2 ^ (b - 1) : ZMod (2 ^ b))) = 2 * x ∧
      (2 * (x + (2 ^ (b - 1) : ZMod (2 ^ b))) - 1) * (3 : ZMod (2 ^ b))⁻¹ =
        (2 * x - 1) * (3 : ZMod (2 ^ b))⁻¹) ∧
    (∀ (c : ℕ × ZMod 1 × ZMod M × ZMod L → ℝ) (u : ℕ),
      ∑ v : ZMod M, ∑ l : ZMod L, (klOp3BML 0 k M L w2 w32)^[d] c (u, 0, v, l) =
        (klOp3 k w2 w32)^[d] (fun u' => ∑ v : ZMod M, ∑ l : ZMod L, c (u', 0, v, l)) u) ∧
    (∀ (C : ℕ → ℝ) (s : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L),
      (klOp3BML b k M L w2 w32)^[d] (fun t => C t.1) s = (klOp3 k w2 w32)^[d] C s.1) ∧
    ((∃ c : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L → ℝ,
        (∀ u ∈ U3 k, ∀ x v l, 0 < c (u, x, v, l)) ∧
        (∀ u ∈ U3 k, ∀ x v l, lam * c (u, x, v, l) ≤ (klOp3BML b k M L w2 w32)^[d] c (u, x, v, l))) ↔
      (∃ C : ℕ → ℝ,
        (∀ u ∈ U3 k, 0 < C u) ∧
        (∀ u ∈ U3 k, lam * C u ≤ (klOp3 k w2 w32)^[d] C u))) ∧
    ((∃ c : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L → ℝ,
        (∀ u ∈ U3 k, ∀ x v l, 0 < c (u, x, v, l)) ∧
        (∀ u ∈ U3 k, ∀ x v l, (klOp3BML b k M L w2 w32)^[d] c (u, x, v, l) ≤ lam * c (u, x, v, l))) ↔
      (∃ C : ℕ → ℝ,
        (∀ u ∈ U3 k, 0 < C u) ∧
        (∀ u ∈ U3 k, (klOp3 k w2 w32)^[d] C u ≤ lam * C u))) ∧
    ((∃ c : ℕ × ZMod 1 × ZMod M × ZMod L → ℝ,
        (∀ u ∈ U3 k, ∀ v l, 0 < c (u, 0, v, l)) ∧
        (∀ u ∈ U3 k, ∀ v l, (klOp3BML 0 k M L w2 w32)^[d] c (u, 0, v, l) = lam * c (u, 0, v, l))) ↔
      (∃ C : ℕ → ℝ,
        (∀ u ∈ U3 k, 0 < C u) ∧
        (∀ u ∈ U3 k, (klOp3 k w2 w32)^[d] C u = lam * C u))) := by
  have _ := hk
  have huniv : (Finset.univ : Finset (ZMod (2 ^ b) × ZMod M × ZMod L)).Nonempty :=
    ⟨(0, 0, 0), Finset.mem_univ _⟩
  refine ⟨fun hb x => two_adic_top_bit_involution_b26 hb x,
    fun c u => klOp3BML_fiber_sum_iter_b26 hcop w2 w32 d c u,
    fun C s => klOp3BML_iter_lift_b26 b k M L w2 w32 d C s,
    ?_, ?_, ?_⟩
  · -- Part 4: ≥ collapse via fiber-max, lift via constant
    constructor
    · rintro ⟨c, hcpos, hcle⟩
      let C : ℕ → ℝ := fun u =>
        Finset.sup' Finset.univ huniv (fun q : ZMod (2 ^ b) × ZMod M × ZMod L => c (u, q))
      refine ⟨C, ?_, ?_⟩
      · intro u hu
        have hle0 : c (u, (0, 0, 0)) ≤ C u := Finset.le_sup' (f := fun q => c (u, q)) (Finset.mem_univ _)
        linarith [hcpos u hu 0 0 0]
      · intro u hu
        obtain ⟨qstar, _, hqeq⟩ :=
          Finset.exists_mem_eq_sup' huniv (fun q : ZMod (2 ^ b) × ZMod M × ZMod L => c (u, q))
        have hle_all : ∀ s : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L, c s ≤ C s.1 := fun s =>
          Finset.le_sup' (f := fun q => c (s.1, q)) (Finset.mem_univ s.2)
        have hmono := klOp3BML_iter_mono_b26 (k := k) hw2 hw32 d hle_all (u, qstar)
        rw [klOp3BML_iter_lift_b26] at hmono
        have hstep := hcle u hu qstar.1 qstar.2.1 qstar.2.2
        change lam * c (u, qstar) ≤ (klOp3BML b k M L w2 w32)^[d] c (u, qstar) at hstep
        have hCeq : C u = c (u, qstar) := hqeq
        rw [hCeq]
        exact le_trans hstep hmono
    · rintro ⟨C, hCpos, hCle⟩
      refine ⟨fun s => C s.1, fun u hu _ _ _ => hCpos u hu, fun u hu x v l => ?_⟩
      rw [klOp3BML_iter_lift_b26]
      exact hCle u hu
  · -- Part 5: ≤ collapse via fiber-min, lift via constant
    constructor
    · rintro ⟨c, hcpos, hcle⟩
      let C : ℕ → ℝ := fun u =>
        Finset.inf' Finset.univ huniv (fun q : ZMod (2 ^ b) × ZMod M × ZMod L => c (u, q))
      refine ⟨C, ?_, ?_⟩
      · intro u hu
        obtain ⟨qstar, _, hqeq⟩ :=
          Finset.exists_mem_eq_inf' huniv (fun q : ZMod (2 ^ b) × ZMod M × ZMod L => c (u, q))
        have hCeq : C u = c (u, qstar) := hqeq
        rw [hCeq]
        exact hcpos u hu qstar.1 qstar.2.1 qstar.2.2
      · intro u hu
        obtain ⟨qstar, _, hqeq⟩ :=
          Finset.exists_mem_eq_inf' huniv (fun q : ZMod (2 ^ b) × ZMod M × ZMod L => c (u, q))
        have hle_all : ∀ s : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L, C s.1 ≤ c s := fun s =>
          Finset.inf'_le (f := fun q => c (s.1, q)) (Finset.mem_univ s.2)
        have hmono := klOp3BML_iter_mono_b26 (k := k) hw2 hw32 d hle_all (u, qstar)
        rw [klOp3BML_iter_lift_b26] at hmono
        have hstep := hcle u hu qstar.1 qstar.2.1 qstar.2.2
        change (klOp3BML b k M L w2 w32)^[d] c (u, qstar) ≤ lam * c (u, qstar) at hstep
        have hCeq : C u = c (u, qstar) := hqeq
        rw [hCeq]
        exact le_trans hmono hstep
    · rintro ⟨C, hCpos, hCle⟩
      refine ⟨fun s => C s.1, fun u hu _ _ _ => hCpos u hu, fun u hu x v l => ?_⟩
      rw [klOp3BML_iter_lift_b26]
      exact hCle u hu
  · -- Part 6: exact positive eigenvector equivalence via fiber-sum
    constructor
    · rintro ⟨c, hcpos, hceq⟩
      refine ⟨fun u => ∑ v : ZMod M, ∑ l : ZMod L, c (u, 0, v, l), ?_, ?_⟩
      · intro u hu
        exact Finset.sum_pos (fun v _ => Finset.sum_pos (fun l _ => hcpos u hu v l)
          ⟨0, Finset.mem_univ _⟩) ⟨0, Finset.mem_univ _⟩
      · intro u hu
        rw [← klOp3BML_fiber_sum_iter_b26 hcop w2 w32 d c u]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun l _ => hceq u hu v l
    · rintro ⟨C, hCpos, hCeq⟩
      refine ⟨fun s => C s.1, fun u hu _ _ => hCpos u hu, fun u hu v l => ?_⟩
      change (klOp3BML 0 k M L w2 w32)^[d] (fun t => C t.1) (u, 0, v, l) = lam * C u
      rw [klOp3BML_iter_lift_b26]
      exact hCeq u hu

/-! ============================================================================================
    §2. `[LI3]` & `[LJ3A]` Formal Barriers #34 (`F(x)` Tree-Distortion Linearization &
        Unconditional Deterministic `π_F(2^M) ≤ 6 · (2^M)^{7/10}`) & #36 (Universal
        Nonlinear / `L^p` / Cauchy–Schwarz Fixed-`3^k` KL Collapse)
    ============================================================================================ -/

/-- Compressed `3x + 1` Collatz map `T(x) = x / 2` (even) or `(3x + 1) / 2` (odd). -/
def collatzT (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Binary parity-word integer `∑_{j < L} (T^[j](x) mod 2) · 2^j`. -/
def collatzBitVal (x L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, (collatzT^[j] x % 2) * 2 ^ j

/-- Exact `F`-conjugate integer `F(x) = 2^L - 3 · ∑_{j < L} b_j 2^j` at stopping depth `L`. -/
def collatzF (x L : ℕ) : ℤ :=
  (2 : ℤ) ^ L - 3 * (collatzBitVal x L : ℤ)

/-- First-hitting stopping-time predicate: `T^[L](x) = 1` and `T^[j](x) ≠ 1` for all `j < L`. -/
def ReachesOneIn (x L : ℕ) : Prop :=
  collatzT^[L] x = 1 ∧ ∀ j < L, collatzT^[j] x ≠ 1

/-- Deterministic Collatz backward depth shell `S_L` rooted at `1`. -/
def depthShell : ℕ → Finset ℕ
  | 0 => {1}
  | L + 1 =>
    (depthShell L).biUnion (fun u =>
      insert (2 * u) (if u % 3 = 2 ∧ 2 < u then {(2 * u - 1) / 3} else ∅))

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phiGold : ℝ := (1 + Real.sqrt 5) / 2

private lemma collatzT_two_mul_b26 (x : ℕ) : collatzT (2 * x) = x := by
  unfold collatzT
  have he : (2 * x) % 2 = 0 := by omega
  simp [he]

private lemma collatzT_preimage_one_b26 {y : ℕ} (hT : collatzT y = 1) : y = 2 := by
  unfold collatzT at hT
  split_ifs at hT <;> omega

private lemma collatzT_preimage_two_b26 {y : ℕ} (hy1 : y ≠ 1) (hT : collatzT y = 2) : y = 4 := by
  unfold collatzT at hT
  split_ifs at hT <;> omega

private lemma collatzT_preimage_four_b26 {y : ℕ} (hT : collatzT y = 4) : y = 8 := by
  unfold collatzT at hT
  split_ifs at hT <;> omega

private lemma collatzBitVal_succ_b26 (x L : ℕ) :
    collatzBitVal x (L + 1) = (x % 2) + 2 * collatzBitVal (collatzT x) L := by
  unfold collatzBitVal
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply, pow_zero, mul_one, Function.iterate_succ_apply,
    pow_succ', Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma collatzF_even_step_b26 (x L : ℕ) :
    collatzF (2 * x) (L + 1) = 2 * collatzF x L := by
  unfold collatzF
  rw [collatzBitVal_succ_b26, collatzT_two_mul_b26]
  have hmod : (2 * x) % 2 = 0 := by omega
  rw [hmod, zero_add]
  push_cast
  ring

private lemma collatzF_odd_step_b26 {v u : ℕ} (hodd : v % 2 = 1) (hT : collatzT v = u) (L : ℕ) :
    collatzF v (L + 1) = 2 * collatzF u L - 3 := by
  unfold collatzF
  rw [collatzBitVal_succ_b26, hodd, hT]
  push_cast
  ring

private lemma reachesOneIn_even_b26 {x L : ℕ} (hR : ReachesOneIn x L) :
    ReachesOneIn (2 * x) (L + 1) := by
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply, collatzT_two_mul_b26]
    exact hR.1
  · intro j hj
    cases j with
    | zero =>
      simp only [Function.iterate_zero_apply]
      omega
    | succ m =>
      rw [Function.iterate_succ_apply, collatzT_two_mul_b26]
      exact hR.2 m (by omega)

private lemma reachesOneIn_odd_b26 {v u L : ℕ} (hv : 1 < v) (hT : collatzT v = u)
    (hR : ReachesOneIn u L) : ReachesOneIn v (L + 1) := by
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply, hT]
    exact hR.1
  · intro j hj
    cases j with
    | zero =>
      simp only [Function.iterate_zero_apply]
      omega
    | succ m =>
      rw [Function.iterate_succ_apply, hT]
      exact hR.2 m (by omega)

private lemma sum_two_pow_range_b26 (m : ℕ) :
    ∑ j ∈ Finset.range m, 2 ^ j + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma collatzF_sandwich_b26 {x L : ℕ} (hx : 2 ≤ x) (hR : ReachesOneIn x L) :
    (2 : ℤ) ^ (L - 1) < collatzF x L ∧ collatzF x L ≤ (2 : ℤ) ^ L := by
  have hLpos : 1 ≤ L := by
    by_contra h0
    have hLz : L = 0 := by omega
    rw [hLz] at hR
    have h1 : x = 1 := by simpa [Function.iterate_zero_apply] using hR.1
    omega
  have hub : collatzF x L ≤ (2 : ℤ) ^ L := by
    unfold collatzF
    have hnn : (0 : ℤ) ≤ (collatzBitVal x L : ℤ) := Nat.cast_nonneg _
    linarith
  refine ⟨?_, hub⟩
  by_cases hL1 : L = 1
  · subst hL1
    have hT1 : collatzT x = 1 := by simpa using hR.1
    have hx2 : x = 2 := collatzT_preimage_one_b26 hT1
    subst hx2
    decide
  · by_cases hL2 : L = 2
    · subst hL2
      have hT1 : collatzT (collatzT x) = 1 := by simpa using hR.1
      have hT2 : collatzT x = 2 := collatzT_preimage_one_b26 hT1
      have hx4 : x = 4 := collatzT_preimage_two_b26 (by omega) hT2
      subst hx4
      decide
    · have hL3 : 3 ≤ L := by omega
      have hit1 : collatzT^[L - 1] x = 2 := by
        have hstep : collatzT (collatzT^[L - 1] x) = 1 := by
          rw [← Function.iterate_succ_apply' collatzT, Nat.succ_eq_add_one, Nat.sub_add_cancel hLpos]
          exact hR.1
        exact collatzT_preimage_one_b26 hstep
      have hit2 : collatzT^[L - 2] x = 4 := by
        have hstep : collatzT (collatzT^[L - 2] x) = 2 := by
          rw [← Function.iterate_succ_apply' collatzT, Nat.succ_eq_add_one]
          have heq : L - 2 + 1 = L - 1 := by omega
          rw [heq]
          exact hit1
        exact collatzT_preimage_two_b26 (hR.2 (L - 2) (by omega)) hstep
      have hit3 : collatzT^[L - 3] x = 8 := by
        have hstep : collatzT (collatzT^[L - 3] x) = 4 := by
          rw [← Function.iterate_succ_apply' collatzT, Nat.succ_eq_add_one]
          have heq : L - 3 + 1 = L - 2 := by omega
          rw [heq]
          exact hit2
        exact collatzT_preimage_four_b26 hstep
      -- Therefore the final three parity bits at L-3, L-2, L-1 are all 0!
      have hbit_le : collatzBitVal x L ≤ ∑ j ∈ Finset.range (L - 3), 2 ^ j := by
        unfold collatzBitVal
        have hsplit : L = (L - 3) + 3 := by omega
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_add]
        have htail :
            ∑ j ∈ Finset.range 3, (collatzT^[L - 3 + j] x % 2) * 2 ^ (L - 3 + j) = 0 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have he0 : L - 3 + 0 = L - 3 := by omega
          have he1 : L - 3 + 1 = L - 2 := by omega
          have he2 : L - 3 + 2 = L - 1 := by omega
          rw [he0, he1, he2, hit3, hit2, hit1]
          norm_num
        rw [htail, add_zero]
        refine Finset.sum_le_sum fun j _ => ?_
        have hmod : collatzT^[j] x % 2 ≤ 1 := by omega
        calc collatzT^[j] x % 2 * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ hmod
          _ = 2 ^ j := one_mul _
      have hsum : ∑ j ∈ Finset.range (L - 3), 2 ^ j + 1 = 2 ^ (L - 3) :=
        sum_two_pow_range_b26 (L - 3)
      have hbit_lt : (collatzBitVal x L : ℤ) + 1 ≤ (2 : ℤ) ^ (L - 3) := by
        exact_mod_cast (show collatzBitVal x L + 1 ≤ 2 ^ (L - 3) by omega)
      have hpowL : (2 : ℤ) ^ L = 8 * (2 : ℤ) ^ (L - 3) := by
        have hsplit : L = (L - 3) + 3 := by omega
        conv_lhs => rw [hsplit, pow_add]
        ring
      have hpowLm1 : (2 : ℤ) ^ (L - 1) = 4 * (2 : ℤ) ^ (L - 3) := by
        have hsplit : L - 1 = (L - 3) + 2 := by omega
        conv_lhs => rw [hsplit, pow_add]
        ring
      have hpos3 : (0 : ℤ) < (2 : ℤ) ^ (L - 3) := by positivity
      unfold collatzF
      linarith

private lemma reachesOneIn_mem_depthShell_b26 (L : ℕ) :
    ∀ x, ReachesOneIn x L → x ∈ depthShell L := by
  induction L with
  | zero =>
    intro x hR
    simp only [depthShell, Finset.mem_singleton]
    exact hR.1
  | succ n ih =>
    intro x hR
    have hxne1 : x ≠ 1 := by simpa using hR.2 0 (by omega)
    have hRnext : ReachesOneIn (collatzT x) n := by
      refine ⟨?_, fun j hj => ?_⟩
      · simpa [Function.iterate_succ_apply] using hR.1
      · simpa [Function.iterate_succ_apply] using hR.2 (j + 1) (by omega)
    have hmem_u : collatzT x ∈ depthShell n := ih (collatzT x) hRnext
    simp only [depthShell, Finset.mem_biUnion]
    refine ⟨collatzT x, hmem_u, ?_⟩
    by_cases he : x % 2 = 0
    · have hTx : collatzT x = x / 2 := by unfold collatzT; simp [he]
      have hx2 : x = 2 * collatzT x := by omega
      exact Finset.mem_insert.2 (Or.inl hx2)
    · have hodd : x % 2 = 1 := by omega
      have hTx : collatzT x = (3 * x + 1) / 2 := by unfold collatzT; simp [he]
      have hxu : x ≠ 0 := by omega
      have hxge3 : 3 ≤ x := by omega
      have hcond : collatzT x % 3 = 2 ∧ 2 < collatzT x := by omega
      have hback : (2 * collatzT x - 1) / 3 = x := by omega
      simp [hcond, hback]

private lemma phiGold_sq_b26 : phiGold ^ 2 = phiGold + 1 := by
  unfold phiGold
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma phiGold_gt_one_b26 : (1 : ℝ) < phiGold := by
  unfold phiGold
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    have h4 : Real.sqrt 4 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

private lemma phiGold_pos_b26 : (0 : ℝ) < phiGold := by linarith [phiGold_gt_one_b26]

private lemma phiGold_lt_two_b26 : phiGold < 2 := by
  unfold phiGold
  have h5 : Real.sqrt 5 < 3 := by
    have h9 : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

private lemma phiGold_pow_ten_lt_b26 : phiGold ^ 10 < 128 := by
  have hsq : phiGold ^ 2 = phiGold + 1 := phiGold_sq_b26
  have h10 : phiGold ^ 10 = 55 * phiGold + 34 := by
    have h3 : phiGold ^ 3 = 2 * phiGold + 1 := by
      calc phiGold ^ 3 = phiGold * phiGold ^ 2 := by ring
        _ = phiGold * (phiGold + 1) := by rw [hsq]
        _ = phiGold ^ 2 + phiGold := by ring
        _ = 2 * phiGold + 1 := by rw [hsq]; ring
    have h5 : phiGold ^ 5 = 5 * phiGold + 3 := by
      calc phiGold ^ 5 = phiGold ^ 2 * phiGold ^ 3 := by ring
        _ = (phiGold + 1) * (2 * phiGold + 1) := by rw [hsq, h3]
        _ = 2 * phiGold ^ 2 + 3 * phiGold + 1 := by ring
        _ = 5 * phiGold + 3 := by rw [hsq]; ring
    calc phiGold ^ 10 = (phiGold ^ 5) ^ 2 := by ring
      _ = (5 * phiGold + 3) ^ 2 := by rw [h5]
      _ = 25 * phiGold ^ 2 + 30 * phiGold + 9 := by ring
      _ = 55 * phiGold + 34 := by rw [hsq]; ring
  have hphi_lt : phiGold < (17 : ℝ) / 10 := by
    unfold phiGold
    have h5 : Real.sqrt 5 < (24 : ℝ) / 10 := by
      have hlt : (5 : ℝ) < ((24 : ℝ) / 10) ^ 2 := by norm_num
      have hsq' := Real.sqrt_lt_sqrt (by norm_num) hlt
      rwa [Real.sqrt_sq (by norm_num)] at hsq'
    linarith
  linarith

private lemma depthShell_mod3_recurrence_b26 (L : ℕ) :
    let aL := ((depthShell L).filter (fun u => u % 3 = 0)).card
    let bL := ((depthShell L).filter (fun u => u % 3 = 1)).card
    let cL := ((depthShell L).filter (fun u => u % 3 = 2)).card
    let a1 := ((depthShell (L + 1)).filter (fun u => u % 3 = 0)).card
    let b1 := ((depthShell (L + 1)).filter (fun u => u % 3 = 1)).card
    let c1 := ((depthShell (L + 1)).filter (fun u => u % 3 = 2)).card
    ∃ c0 c1' c2' : ℕ, c0 + c1' + c2' ≤ cL ∧
      a1 ≤ aL + c0 ∧ b1 ≤ cL + c1' ∧ c1 ≤ bL + c2' := by
  dsimp only
  -- Split depthShell (L + 1) into even children (2 * u) and odd children ((2 * u - 1) / 3)
  let S := depthShell L
  let E := S.image (fun u => 2 * u)
  let Aodd := S.filter (fun u => u % 3 = 2 ∧ 2 < u)
  let O := Aodd.image (fun u => (2 * u - 1) / 3)
  have hsub : depthShell (L + 1) ⊆ E ∪ O := by
    intro x hx
    simp only [depthShell, Finset.mem_biUnion] at hx
    rcases hx with ⟨u, huS, hxu⟩
    simp only [Finset.mem_union]
    by_cases hcond : u % 3 = 2 ∧ 2 < u
    · simp only [hcond, and_self, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hxu
      rcases hxu with rfl | rfl
      · exact Or.inl (Finset.mem_image_of_mem _ huS)
      · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨huS, hcond⟩))
    · simp only [hcond, ↓reduceIte, Finset.mem_insert, Finset.notMem_empty, or_false] at hxu
      subst hxu
      exact Or.inl (Finset.mem_image_of_mem _ huS)
  let O0 := O.filter (fun x => x % 3 = 0)
  let O1 := O.filter (fun x => x % 3 = 1)
  let O2 := O.filter (fun x => x % 3 = 2)
  refine ⟨O0.card, O1.card, O2.card, ?_, ?_, ?_, ?_⟩
  · -- O0.card + O1.card + O2.card = O.card ≤ Aodd.card ≤ cL
    have hdisj01 : Disjoint O0 O1 := by
      rw [Finset.disjoint_filter]; intro x _ h0 h1; omega
    have hdisj012 : Disjoint (O0 ∪ O1) O2 := by
      rw [Finset.disjoint_left]
      intro x hx h2
      simp only [O0, O1, O2, Finset.mem_union, Finset.mem_filter] at hx h2
      omega
    have hpart : O0 ∪ O1 ∪ O2 = O := by
      ext x
      simp only [O0, O1, O2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx
        have hmod3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hmod3 with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨hx, h0⟩)
        · exact Or.inl (Or.inr ⟨hx, h1⟩)
        · exact Or.inr ⟨hx, h2⟩
    have hsumO : O0.card + O1.card + O2.card = O.card := by
      rw [← Finset.card_union_of_disjoint hdisj01,
        ← Finset.card_union_of_disjoint hdisj012, hpart]
    have hOA : O.card ≤ Aodd.card := Finset.card_image_le
    have hAc : Aodd.card ≤ ((depthShell L).filter (fun u => u % 3 = 2)).card := by
      refine Finset.card_le_card fun u hu => ?_
      simp only [Aodd, S, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    omega
  · -- a1 ≤ aL + O0.card
    have hsub0 : (depthShell (L + 1)).filter (fun x => x % 3 = 0) ⊆
        (S.filter (fun u => u % 3 = 0)).image (fun u => 2 * u) ∪ O0 := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hEO := hsub hx.1
      simp only [Finset.mem_union] at hEO ⊢
      rcases hEO with hE | hO
      · left
        simp only [E, Finset.mem_image, Finset.mem_filter] at hE ⊢
        rcases hE with ⟨u, huS, rfl⟩
        exact ⟨u, ⟨huS, by omega⟩, rfl⟩
      · right
        exact Finset.mem_filter.2 ⟨hO, hx.2⟩
    calc ((depthShell (L + 1)).filter (fun x => x % 3 = 0)).card
        ≤ ((S.filter (fun u => u % 3 = 0)).image (fun u => 2 * u) ∪ O0).card :=
          Finset.card_le_card hsub0
      _ ≤ ((S.filter (fun u => u % 3 = 0)).image (fun u => 2 * u)).card + O0.card :=
          Finset.card_union_le _ _
      _ ≤ (S.filter (fun u => u % 3 = 0)).card + O0.card :=
          Nat.add_le_add_right Finset.card_image_le _
  · -- b1 ≤ cL + O1.card
    have hsub1 : (depthShell (L + 1)).filter (fun x => x % 3 = 1) ⊆
        (S.filter (fun u => u % 3 = 2)).image (fun u => 2 * u) ∪ O1 := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hEO := hsub hx.1
      simp only [Finset.mem_union] at hEO ⊢
      rcases hEO with hE | hO
      · left
        simp only [E, Finset.mem_image, Finset.mem_filter] at hE ⊢
        rcases hE with ⟨u, huS, rfl⟩
        exact ⟨u, ⟨huS, by omega⟩, rfl⟩
      · right
        exact Finset.mem_filter.2 ⟨hO, hx.2⟩
    calc ((depthShell (L + 1)).filter (fun x => x % 3 = 1)).card
        ≤ ((S.filter (fun u => u % 3 = 2)).image (fun u => 2 * u) ∪ O1).card :=
          Finset.card_le_card hsub1
      _ ≤ ((S.filter (fun u => u % 3 = 2)).image (fun u => 2 * u)).card + O1.card :=
          Finset.card_union_le _ _
      _ ≤ (S.filter (fun u => u % 3 = 2)).card + O1.card :=
          Nat.add_le_add_right Finset.card_image_le _
  · -- c1 ≤ bL + O2.card
    have hsub2 : (depthShell (L + 1)).filter (fun x => x % 3 = 2) ⊆
        (S.filter (fun u => u % 3 = 1)).image (fun u => 2 * u) ∪ O2 := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hEO := hsub hx.1
      simp only [Finset.mem_union] at hEO ⊢
      rcases hEO with hE | hO
      · left
        simp only [E, Finset.mem_image, Finset.mem_filter] at hE ⊢
        rcases hE with ⟨u, huS, rfl⟩
        exact ⟨u, ⟨huS, by omega⟩, rfl⟩
      · right
        exact Finset.mem_filter.2 ⟨hO, hx.2⟩
    calc ((depthShell (L + 1)).filter (fun x => x % 3 = 2)).card
        ≤ ((S.filter (fun u => u % 3 = 1)).image (fun u => 2 * u) ∪ O2).card :=
          Finset.card_le_card hsub2
      _ ≤ ((S.filter (fun u => u % 3 = 1)).image (fun u => 2 * u)).card + O2.card :=
          Finset.card_union_le _ _
      _ ≤ (S.filter (fun u => u % 3 = 1)).card + O2.card :=
          Nat.add_le_add_right Finset.card_image_le _

private lemma depthShell_lyapunov_bound_b26 (L : ℕ) :
    let aL := ((depthShell L).filter (fun u => u % 3 = 0)).card
    let bL := ((depthShell L).filter (fun u => u % 3 = 1)).card
    let cL := ((depthShell L).filter (fun u => u % 3 = 2)).card
    ((bL : ℝ) + phiGold * (cL : ℝ) ≤ phiGold ^ L) ∧
    ((aL : ℝ) ≤ phiGold ^ L - 1) := by
  induction L with
  | zero =>
    have ha : ((depthShell 0).filter (fun u => u % 3 = 0)).card = 0 := by decide
    have hb : ((depthShell 0).filter (fun u => u % 3 = 1)).card = 1 := by decide
    have hc : ((depthShell 0).filter (fun u => u % 3 = 2)).card = 0 := by decide
    simp [ha, hb, hc]
  | succ n ih =>
    dsimp only at ih ⊢
    obtain ⟨c0, c1', c2', hcsum, ha1, hb1, hc1⟩ := depthShell_mod3_recurrence_b26 n
    have hphi1 : (1 : ℝ) < phiGold := phiGold_gt_one_b26
    have hphi0 : (0 : ℝ) < phiGold := phiGold_pos_b26
    have hphisq : phiGold ^ 2 = phiGold + 1 := phiGold_sq_b26
    have hcsumR : (c0 : ℝ) + (c1' : ℝ) + (c2' : ℝ) ≤
        (((depthShell n).filter (fun u => u % 3 = 2)).card : ℝ) := by exact_mod_cast hcsum
    have ha1R : (((depthShell (n + 1)).filter (fun u => u % 3 = 0)).card : ℝ) ≤
        (((depthShell n).filter (fun u => u % 3 = 0)).card : ℝ) + (c0 : ℝ) := by
      exact_mod_cast ha1
    have hb1R : (((depthShell (n + 1)).filter (fun u => u % 3 = 1)).card : ℝ) ≤
        (((depthShell n).filter (fun u => u % 3 = 2)).card : ℝ) + (c1' : ℝ) := by
      exact_mod_cast hb1
    have hc1R : (((depthShell (n + 1)).filter (fun u => u % 3 = 2)).card : ℝ) ≤
        (((depthShell n).filter (fun u => u % 3 = 1)).card : ℝ) + (c2' : ℝ) := by
      exact_mod_cast hc1
    have hc0nn : (0 : ℝ) ≤ (c0 : ℝ) := Nat.cast_nonneg _
    have hc1nn : (0 : ℝ) ≤ (c1' : ℝ) := Nat.cast_nonneg _
    have hc2nn : (0 : ℝ) ≤ (c2' : ℝ) := Nat.cast_nonneg _
    have hbn_nn : (0 : ℝ) ≤ (((depthShell n).filter (fun u => u % 3 = 1)).card : ℝ) :=
      Nat.cast_nonneg _
    constructor
    · calc (((depthShell (n + 1)).filter (fun u => u % 3 = 1)).card : ℝ) +
            phiGold * (((depthShell (n + 1)).filter (fun u => u % 3 = 2)).card : ℝ)
          ≤ ((((depthShell n).filter (fun u => u % 3 = 2)).card : ℝ) + (c1' : ℝ)) +
            phiGold * ((((depthShell n).filter (fun u => u % 3 = 1)).card : ℝ) + (c2' : ℝ)) := by
              nlinarith
        _ ≤ phiGold * (((depthShell n).filter (fun u => u % 3 = 1)).card : ℝ) +
            (((depthShell n).filter (fun u => u % 3 = 2)).card : ℝ) +
            phiGold * ((c1' : ℝ) + (c2' : ℝ)) := by nlinarith
        _ ≤ phiGold * (((depthShell n).filter (fun u => u % 3 = 1)).card : ℝ) +
            (((depthShell n).filter (fun u => u % 3 = 2)).card : ℝ) +
            phiGold * (((depthShell n).filter (fun u => u % 3 = 2)).card : ℝ) := by nlinarith
        _ = phiGold * ((((depthShell n).filter (fun u => u % 3 = 1)).card : ℝ) +
            phiGold * (((depthShell n).filter (fun u => u % 3 = 2)).card : ℝ)) := by
              nlinarith [hphisq]
        _ ≤ phiGold * phiGold ^ n := mul_le_mul_of_nonneg_left ih.1 (le_of_lt hphi0)
        _ = phiGold ^ (n + 1) := by rw [pow_succ']
    · have hcn_le : phiGold * (((depthShell n).filter (fun u => u % 3 = 2)).card : ℝ) ≤
          phiGold ^ n := by linarith [ih.1, hbn_nn]
      have hphi_sub : phiGold ^ (n + 1) - phiGold ^ n = phiGold ^ n / phiGold := by
        field_simp [ne_of_gt hphi0]
        calc (phiGold ^ (n + 1) - phiGold ^ n) * phiGold
            = phiGold ^ n * (phiGold ^ 2 - phiGold) := by rw [pow_succ]; ring
          _ = phiGold ^ n * 1 := by rw [hphisq]; ring
          _ = phiGold ^ n := mul_one _
      have hc0_le : (c0 : ℝ) ≤ phiGold ^ n / phiGold := by
        rw [le_div_iff₀ hphi0]
        nlinarith [hcsumR, hc1nn, hc2nn, hcn_le]
      linarith [ih.2, ha1R, hc0_le, hphi_sub]

private lemma depthShell_card_bound_b26 (L : ℕ) :
    ((depthShell L).card : ℝ) ≤ 2 * phiGold ^ L := by
  let S := depthShell L
  let S0 := S.filter (fun u => u % 3 = 0)
  let S1 := S.filter (fun u => u % 3 = 1)
  let S2 := S.filter (fun u => u % 3 = 2)
  have hd01 : Disjoint S0 S1 := by rw [Finset.disjoint_filter]; intro x _ h0 h1; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro x hx h2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at hx h2; omega
  have hpart : S0 ∪ S1 ∪ S2 = S := by
    ext x
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have hmod3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hmod3 with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hx, h1⟩)
      · exact Or.inr ⟨hx, h2⟩
  have hcard : S.card = S0.card + S1.card + S2.card := by
    rw [← hpart, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  have hcardR : ((depthShell L).card : ℝ) = (S0.card : ℝ) + (S1.card : ℝ) + (S2.card : ℝ) := by
    exact_mod_cast hcard
  have hlyap := depthShell_lyapunov_bound_b26 L
  dsimp only at hlyap
  have hphi1 : (1 : ℝ) < phiGold := phiGold_gt_one_b26
  have hc2nn : (0 : ℝ) ≤ (S2.card : ℝ) := Nat.cast_nonneg _
  nlinarith [hlyap.1, hlyap.2, hcardR, hphi1, hc2nn]

/-- **Theorem 2 (`[LI3]` — Formal Barrier #34: Exact `F(x)` Tree-Distortion Linearization,
Universal `2^{L - 1} < F(x) ≤ 2^L` Sandwich, & Unconditional Deterministic
`π_F(2^M) ≤ 6 · (2^M)^{7/10}` Ceiling)**:
1. **Exact `F`-branch linearization (`0` err)**: `F(2x) = 2 F(x)` and `F((2u - 1)/3) = 2 F(u) - 3`
   for EVERY node in the backward Collatz tree.
2. **Exact universal sandwich**: `2^{L - 1} < F(x) ≤ 2^L` for EVERY `x ≥ 2` reaching `1` in `L` steps.
3. **Unconditional deterministic depth-shell bound**: `|S_L| ≤ 2 · φ^L` (`∀ L : ℕ`), with
   `φ^{10} < 2^7`, yielding `π_F(2^M) ≤ 6 · (2^M)^{7/10}` (`0.70 < 0.84` KL!) with ZERO
   equidistribution assumption.
4. **Exact `2 × 2` mod-`3` Perron eigenvalue `4 / 3`**: `[[0, 4/3], [1, 1/3]] · (1, 1)^T = (4/3) · (1, 1)^T`. -/
theorem formal_barrier34_F_tree_distortion_and_deterministic_ceiling :
    (∀ x L, 1 ≤ x → ReachesOneIn x L →
      ReachesOneIn (2 * x) (L + 1) ∧ collatzF (2 * x) (L + 1) = 2 * collatzF x L) ∧
    (∀ v u L, 1 < v → v % 2 = 1 → collatzT v = u → ReachesOneIn u L →
      ReachesOneIn v (L + 1) ∧ collatzF v (L + 1) = 2 * collatzF u L - 3) ∧
    (∀ x L, 2 ≤ x → ReachesOneIn x L →
      (2 : ℤ) ^ (L - 1) < collatzF x L ∧ collatzF x L ≤ (2 : ℤ) ^ L) ∧
    (∀ L, ((depthShell L).card : ℝ) ≤ 2 * phiGold ^ L) ∧
    (∀ M : ℕ,
      let Fset := (Finset.range (M + 1)).biUnion depthShell
      (∀ x L, 1 ≤ x → ReachesOneIn x L → collatzF x L ≤ (2 : ℤ) ^ M → x ∈ Fset) ∧
      ((Fset.card : ℝ) ≤ 6 * ((2 : ℝ) ^ M) ^ ((7 : ℝ) / 10))) ∧
    ((0 : ℝ) * 1 + (4 / 3 : ℝ) * 1 = (4 / 3 : ℝ) * 1 ∧
      (1 : ℝ) * 1 + (1 / 3 : ℝ) * 1 = (4 / 3 : ℝ) * 1) := by
  refine ⟨fun x L _ hR => ⟨reachesOneIn_even_b26 hR, collatzF_even_step_b26 x L⟩,
    fun v u L hv hodd hT hR => ⟨reachesOneIn_odd_b26 hv hT hR, collatzF_odd_step_b26 hodd hT L⟩,
    fun x L hx hR => collatzF_sandwich_b26 hx hR,
    depthShell_card_bound_b26,
    ?_,
    by norm_num⟩
  intro M
  dsimp only
  refine ⟨?_, ?_⟩
  · intro x L hx hR hFle
    have hLle : L ≤ M := by
      by_cases hx1 : x = 1
      · subst hx1
        have hL0 : L = 0 := by
          by_contra hne
          have := hR.2 0 (by omega)
          simp at this
        omega
      · have hsand := (collatzF_sandwich_b26 (by omega) hR).1
        have hlt : (2 : ℤ) ^ (L - 1) < (2 : ℤ) ^ M := lt_of_lt_of_le hsand hFle
        have hnat : 2 ^ (L - 1) < 2 ^ M := by exact_mod_cast hlt
        have hlm : L - 1 < M := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hnat
        omega
    exact Finset.mem_biUnion.2 ⟨L, Finset.mem_range.2 (by omega),
      reachesOneIn_mem_depthShell_b26 L x hR⟩
  · have hphi0 : (0 : ℝ) < phiGold := phiGold_pos_b26
    have hphi1 : (1 : ℝ) < phiGold := phiGold_gt_one_b26
    have hphisq : phiGold ^ 2 = phiGold + 1 := phiGold_sq_b26
    have hcard_le : (((Finset.range (M + 1)).biUnion depthShell).card : ℝ) ≤
        ∑ L ∈ Finset.range (M + 1), ((depthShell L).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le : ∑ L ∈ Finset.range (M + 1), ((depthShell L).card : ℝ) ≤
        ∑ L ∈ Finset.range (M + 1), 2 * phiGold ^ L :=
      Finset.sum_le_sum fun L _ => depthShell_card_bound_b26 L
    have hgeom : (∑ L ∈ Finset.range (M + 1), phiGold ^ L) * (phiGold - 1) =
        phiGold ^ (M + 1) - 1 := by
      have h := geom_sum_mul phiGold (M + 1)
      simpa using h
    have hphim1 : (0 : ℝ) < phiGold - 1 := by linarith
    have hinv : (1 : ℝ) / (phiGold - 1) = phiGold := by
      rw [div_eq_iff (ne_of_gt hphim1)]
      linarith [hphisq]
    have hsum_val : ∑ L ∈ Finset.range (M + 1), 2 * phiGold ^ L ≤ 6 * phiGold ^ M := by
      rw [← Finset.mul_sum]
      have hsum_eq : ∑ L ∈ Finset.range (M + 1), phiGold ^ L =
          (phiGold ^ (M + 1) - 1) * phiGold := by
        calc ∑ L ∈ Finset.range (M + 1), phiGold ^ L
            = (∑ L ∈ Finset.range (M + 1), phiGold ^ L) * (phiGold - 1) * (1 / (phiGold - 1)) := by
                field_simp [ne_of_gt hphim1]
          _ = (phiGold ^ (M + 1) - 1) * phiGold := by rw [hgeom, hinv]
      rw [hsum_eq]
      have hphisq_lt : 2 * phiGold ^ 2 < 6 := by
        have hlt2 : phiGold < 2 := phiGold_lt_two_b26
        linarith [hphisq]
      have hpow_pos : (0 : ℝ) < phiGold ^ M := pow_pos hphi0 M
      calc 2 * ((phiGold ^ (M + 1) - 1) * phiGold)
          ≤ 2 * (phiGold ^ (M + 1) * phiGold) := by nlinarith
        _ = (2 * phiGold ^ 2) * phiGold ^ M := by rw [pow_succ]; ring
        _ ≤ 6 * phiGold ^ M := by nlinarith
    have hphi_rpow : phiGold ^ M ≤ ((2 : ℝ) ^ M) ^ ((7 : ℝ) / 10) := by
      have hbase : phiGold ≤ (2 : ℝ) ^ ((7 : ℝ) / 10) := by
        have h10 : phiGold ^ (10 : ℝ) ≤ ((2 : ℝ) ^ ((7 : ℝ) / 10)) ^ (10 : ℝ) := by
          have hlhs : phiGold ^ (10 : ℝ) = phiGold ^ (10 : ℕ) := by
            rw [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast]
          have hrhs : ((2 : ℝ) ^ ((7 : ℝ) / 10)) ^ (10 : ℝ) = 128 := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              show ((7 : ℝ) / 10) * 10 = (7 : ℕ) by norm_num, Real.rpow_natCast]
            norm_num
          rw [hlhs, hrhs]
          exact le_of_lt phiGold_pow_ten_lt_b26
        have hinv10 := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)
        rw [← Real.rpow_mul (le_of_lt hphi0),
          ← Real.rpow_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)] at hinv10
        norm_num at hinv10
        exact hinv10
      have hpow := pow_le_pow_left₀ (le_of_lt hphi0) hbase M
      have heq : ((2 : ℝ) ^ ((7 : ℝ) / 10)) ^ M = ((2 : ℝ) ^ M) ^ ((7 : ℝ) / 10) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((7 : ℝ) / 10)) M,
          ← Real.rpow_natCast (2 : ℝ) M,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm]
      rwa [heq] at hpow
    linarith [mul_le_mul_of_nonneg_left hphi_rpow (by norm_num : (0 : ℝ) ≤ 6)]

/-- Exact `3^k` stationary Krasikov–Lagarias primal feasibility predicate on `U_3(k)` (`k ≥ 2`). -/
def KLFeasible3 (k : ℕ) (γ : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ u ∈ U3 k, 0 ≤ p u) ∧
  (∑ u ∈ U3 k, p u = 1) ∧
  (∀ u ∈ U3 k, 0 ≤ p u - (2 : ℝ) ^ (-γ) * p (half3 k u)) ∧
  (∀ u ∈ Act3 k,
    ∑ j ∈ Finset.range 3,
      (p (oddLift3 k u j) - (2 : ℝ) ^ (-γ) * p (half3 k (oddLift3 k u j))) =
        ((3 : ℝ) / 2) ^ γ * p u)

/-- **Theorem 3 (`[LJ3A]` — Formal Barrier #36: Universal Nonlinear / `L^p` / Cauchy–Schwarz
Fixed-`3^k` Krasikov–Lagarias Collapse)**:
1. For ANY `k ≥ 2`, ANY `γ : ℝ`, and ANY stationary feasible vector `p` satisfying
   `KLFeasible3 k γ p`, the exact power-law ansatz `F_v(x) := p v * x ^ γ` (`x > 0`) satisfies
   ALL nonnegativity inequalities, total power-law growth `∑ F_v(x) = x^γ`, ALL `2 · 3^{k-1}`
   even-preimage monotonicity inequalities `F_v(x) ≥ F_{v/2}(x/2)`, AND ALL `2 · 3^{k-2}`
   backward-tree odd-branch conservation equations
   `∑_{j=0}^2 (F_{lift_j(u)}(x) - F_{lift_j(u)/2}(x/2)) = F_u((3/2) x)` IDENTICALLY for every `x > 0`!
2. For ALL `k ≥ 2`, the uniform distribution `p_unif(u) := 1 / |U_3(k)|` is an exact feasible
   solution at `γ = 1` (`KLFeasible3 k 1 p_unif`). -/
theorem formal_barrier36_nonlinear_fixed_3k_collapse :
    (∀ (k : ℕ) (γ : ℝ) (p : ℕ → ℝ), 2 ≤ k → KLFeasible3 k γ p →
      ∀ x : ℝ, 0 < x →
        let F : ℕ → ℝ → ℝ := fun v y => p v * y ^ γ
        (∀ v ∈ U3 k, 0 ≤ F v x) ∧
        (∑ v ∈ U3 k, F v x = x ^ γ) ∧
        (∀ v ∈ U3 k, 0 ≤ F v x - F (half3 k v) (x / 2)) ∧
        (∀ u ∈ Act3 k,
          ∑ j ∈ Finset.range 3,
            (F (oddLift3 k u j) x - F (half3 k (oddLift3 k u j)) (x / 2)) =
              F u ((3 / 2 : ℝ) * x))) ∧
    (∀ k : ℕ, 2 ≤ k → KLFeasible3 k 1 (fun _ => (1 : ℝ) / ((U3 k).card : ℝ))) := by
  constructor
  · intro k γ p _ hfeas x hx
    dsimp only
    have hxpow : 0 < x ^ γ := Real.rpow_pos_of_pos hx γ
    have hhalf_pow : (x / 2) ^ γ = (2 : ℝ) ^ (-γ) * x ^ γ := by
      rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hx) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm]
    have h32_pow : ((3 / 2 : ℝ) * x) ^ γ = ((3 : ℝ) / 2) ^ γ * x ^ γ :=
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (le_of_lt hx)
    refine ⟨fun v hv => mul_nonneg (hfeas.1 v hv) (le_of_lt hxpow), ?_, ?_, ?_⟩
    · rw [← Finset.sum_mul, hfeas.2.1, one_mul]
    · intro v hv
      have hrew : p v * x ^ γ - p (half3 k v) * (x / 2) ^ γ =
          (p v - (2 : ℝ) ^ (-γ) * p (half3 k v)) * x ^ γ := by
        rw [hhalf_pow]; ring
      rw [hrew]
      exact mul_nonneg (hfeas.2.2.1 v hv) (le_of_lt hxpow)
    · intro u hu
      have hterm :
          ∑ j ∈ Finset.range 3,
            (p (oddLift3 k u j) * x ^ γ - p (half3 k (oddLift3 k u j)) * (x / 2) ^ γ) =
          (∑ j ∈ Finset.range 3,
            (p (oddLift3 k u j) - (2 : ℝ) ^ (-γ) * p (half3 k (oddLift3 k u j)))) * x ^ γ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hhalf_pow]; ring
      rw [hterm, hfeas.2.2.2 u hu, h32_pow]
      ring
  · intro k hk
    have hpos : (0 : ℝ) < ((U3 k).card : ℝ) := card_U3_pos_real_b26 (by omega)
    have hne : ((U3 k).card : ℝ) ≠ 0 := ne_of_gt hpos
    refine ⟨fun _ _ => by positivity, ?_, ?_, ?_⟩
    · simp [Finset.sum_const, nsmul_eq_mul, hne]
    · intro _ _
      have h2m1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
        norm_num
      rw [h2m1]
      have hnn : (0 : ℝ) ≤ 1 / ((U3 k).card : ℝ) := by positivity
      linarith
    · intro _ _
      have h2m1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
        norm_num
      rw [h2m1, Real.rpow_one]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-! ============================================================================================
    §3. `[LJ3B]` + `[LK3A]` + `[LK3B]` ZERO-SOLVER Analytic Exponential Wall-1 `⇒` Wall-2
        `L^2` / `L^q` Bridge, Exact `mod 9` Cauchy–Schwarz, Dual Certificates, `3`-Term Hölder,
        & Exact `q_2(γ)` Criticality + Second-Moment Recurrence
    ============================================================================================ -/

/-- Exact fiber-averaging transfer operator `T_γ` lifting `f : U_3(k - 1) → ℝ` to `U_3(k) → ℝ`. -/
noncomputable def Tgamma (k : ℕ) (γ : ℝ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * f ((2 * u) % 3 ^ (k - 1)) +
    if u % 9 = 2 ∨ u % 9 = 8 then ((3 : ℝ) / 2) ^ γ * f (oddBase3 k u) else 0

/-- Single explicit analytic test vector `g_k := T_γ^{k - 1} 1` on `U_3(k)` (`k ≥ 1`). -/
noncomputable def gVec : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 1
  | 1, _, _ => 1
  | k + 2, γ, u => Tgamma (k + 2) γ (gVec (k + 1) γ) u

/-- Fiber pushforward `(Π_* p)(w) := ∑_{j=0}^2 p(w + j · 3^{k - 1})` from `U_3(k)` to `U_3(k - 1)`. -/
def pushforward3 (k : ℕ) (p : ℕ → ℝ) (w : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 3, p (w + j * 3 ^ (k - 1))

/-- Exact `L^q` flatness ratio `κ_q(p) := |U_3(k)|^{q - 1} ∑_{u ∈ U_3(k)} p(u)^q`. -/
noncomputable def kappaQ (k : ℕ) (q : ℝ) (p : ℕ → ℝ) : ℝ :=
  ((U3 k).card : ℝ) ^ (q - 1) * ∑ u ∈ U3 k, (p u) ^ q

/-- Exact `L^2` flatness ratio `κ_2(p) := |U_3(k)| ∑_{u ∈ U_3(k)} p(u)^2`. -/
noncomputable def kappa2 (k : ℕ) (p : ℕ → ℝ) : ℝ :=
  ((U3 k).card : ℝ) * ∑ u ∈ U3 k, (p u) ^ 2

/-- General odd-`m` mean growth factor `h_m(γ) := 2^{-γ} + (1 / m) · (m / 2)^γ`. -/
noncomputable def hGen (m : ℕ) (γ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-γ) + ((m : ℝ) / 2) ^ γ / (m : ℝ)

/-- Exact `3x + 1` mean growth factor `h_3(γ) := 2^{-γ} + (1 / 3) · (3 / 2)^γ`. -/
noncomputable def h3 (γ : ℝ) : ℝ := hGen 3 γ

/-- Exact `L^2` criticality factor `q_2(γ) := 4^{-γ} + (1 / 3) · (9 / 4)^γ`. -/
noncomputable def q2 (γ : ℝ) : ℝ :=
  (4 : ℝ) ^ (-γ) + ((9 : ℝ) / 4) ^ γ / 3

/-- Dual Cauchy–Schwarz gradient vector `g(y_0, y_eq, μ)` on `U_3(k)`. -/
noncomputable def dualGrad (k : ℕ) (γ y0 : ℝ) (yeq μ : ℕ → ℝ) (u : ℕ) : ℝ :=
  let wq : ℕ → ℝ := fun v => μ v + yeq (parentAct3 k v)
  y0 - (if u % 9 = 2 ∨ u % 9 = 8 then ((3 : ℝ) / 2) ^ γ * yeq u else 0) +
    wq u - (2 : ℝ) ^ (-γ) * wq (dbl3 k u)

private lemma Tgamma_adjoint_b26 {k : ℕ} (hk : 2 ≤ k) (γ : ℝ) {p : ℕ → ℝ}
    (hp : KLFeasible3 k γ p) (f : ℕ → ℝ) :
    ∑ u ∈ U3 k, Tgamma k γ f u * p u =
      ∑ w ∈ U3 (k - 1), f w * pushforward3 k p w := by
  have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by rw [pow_three_succ_pred_b26 (by omega)]; ring⟩
  -- Split LHS into even and active odd sums
  have hlhs :
      ∑ u ∈ U3 k, Tgamma k γ f u * p u =
        (∑ u ∈ U3 k, (2 : ℝ) ^ (-γ) * f ((2 * u) % 3 ^ (k - 1)) * p u) +
        (∑ u ∈ Act3 k, ((3 : ℝ) / 2) ^ γ * f (oddBase3 k u) * p u) := by
    unfold Tgamma
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Act3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [hlhs]
  -- Rewrite the active odd sum via KLFeasible3 and the parentAct3 partition of U3 k
  have hodd :
      ∑ u ∈ Act3 k, ((3 : ℝ) / 2) ^ γ * f (oddBase3 k u) * p u =
        ∑ v ∈ U3 k, f (v % 3 ^ (k - 1)) * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v)) := by
    rw [sum_U3_eq_sum_Act3_oddLift3_b26 hk]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hbase : ∀ j ∈ Finset.range 3,
        oddLift3 k u j % 3 ^ (k - 1) = oddBase3 k u := by
      intro j _
      unfold oddLift3 oddBase3
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hsum_j :
        ∑ j ∈ Finset.range 3,
          f (oddLift3 k u j % 3 ^ (k - 1)) *
            (p (oddLift3 k u j) - (2 : ℝ) ^ (-γ) * p (half3 k (oddLift3 k u j))) =
        f (oddBase3 k u) *
          ∑ j ∈ Finset.range 3,
            (p (oddLift3 k u j) - (2 : ℝ) ^ (-γ) * p (half3 k (oddLift3 k u j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => by rw [hbase j hj]
    rw [hsum_j, hp.2.2.2 u hu]
    ring
  rw [hodd]
  -- Cancel the -2^{-γ} * p(half3 k v) term against the even sum by re-indexing v = dbl3 k u!
  have heven :
      ∑ v ∈ U3 k, f (v % 3 ^ (k - 1)) * ((2 : ℝ) ^ (-γ) * p (half3 k v)) =
        ∑ u ∈ U3 k, (2 : ℝ) ^ (-γ) * f ((2 * u) % 3 ^ (k - 1)) * p u := by
    rw [← sum_U3_dbl3_b26 (by omega : 1 ≤ k)
      (fun v => f (v % 3 ^ (k - 1)) * ((2 : ℝ) ^ (-γ) * p (half3 k v)))]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hmod : dbl3 k u % 3 ^ (k - 1) = (2 * u) % 3 ^ (k - 1) := by
      unfold dbl3
      exact Nat.mod_mod_of_dvd _ hdvd
    rw [hmod, half3_dbl3_b26 (mem_U3_iff_b26.1 hu).1]
    ring
  have hcancel :
      (∑ u ∈ U3 k, (2 : ℝ) ^ (-γ) * f ((2 * u) % 3 ^ (k - 1)) * p u) +
      (∑ v ∈ U3 k, f (v % 3 ^ (k - 1)) * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v))) =
      ∑ v ∈ U3 k, f (v % 3 ^ (k - 1)) * p v := by
    have hsplit :
        ∑ v ∈ U3 k, f (v % 3 ^ (k - 1)) * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v)) =
        (∑ v ∈ U3 k, f (v % 3 ^ (k - 1)) * p v) -
        (∑ v ∈ U3 k, f (v % 3 ^ (k - 1)) * ((2 : ℝ) ^ (-γ) * p (half3 k v))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit, heven]
    ring
  rw [hcancel, sum_U3_fiber_b26 hk]
  refine Finset.sum_congr rfl fun w hw => ?_
  unfold pushforward3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_U3_iff_b26.1 hw).1]

private lemma pushforward3_half_sum_b26 {k : ℕ} (hk : 2 ≤ k) (p : ℕ → ℝ) (w : ℕ)
    (hw : w ∈ U3 (k - 1)) :
    ∑ j ∈ Finset.range 3, p (half3 k (w + j * 3 ^ (k - 1))) =
      pushforward3 k p (half3 (k - 1) w) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b26 (by omega)
  have hpos : 0 < 3 ^ (k - 1) := pow_three_pos_b26 (k - 1)
  have hodd : (3 ^ k) % 2 = 1 := pow_three_odd_b26 k
  have hodd1 : (3 ^ (k - 1)) % 2 = 1 := pow_three_odd_b26 (k - 1)
  have hdvd : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by rw [h3k]; ring⟩
  have hwlt : w < 3 ^ (k - 1) := (mem_U3_iff_b26.1 hw).1
  have hwlt_lift : ∀ j < 3, w + j * 3 ^ (k - 1) < 3 ^ k := by
    intro j hj
    rw [h3k]
    calc w + j * 3 ^ (k - 1)
        < 3 ^ (k - 1) + j * 3 ^ (k - 1) := Nat.add_lt_add_right hwlt _
      _ ≤ 3 ^ (k - 1) + 2 * 3 ^ (k - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = 3 * 3 ^ (k - 1) := by ring
  have hmod_half_all : ∀ j < 3, half3 k (w + j * 3 ^ (k - 1)) % 3 ^ (k - 1) = half3 (k - 1) w := by
    intro j hj
    have h2 := dbl3_half3_b26 (hwlt_lift j hj)
    have h2m : dbl3 (k - 1) (half3 k (w + j * 3 ^ (k - 1)) % 3 ^ (k - 1)) = w := by
      unfold dbl3
      calc (2 * (half3 k (w + j * 3 ^ (k - 1)) % 3 ^ (k - 1))) % 3 ^ (k - 1)
          = (2 * half3 k (w + j * 3 ^ (k - 1))) % 3 ^ (k - 1) := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (dbl3 k (half3 k (w + j * 3 ^ (k - 1)))) % 3 ^ (k - 1) := by
              unfold dbl3; exact (Nat.mod_mod_of_dvd _ hdvd).symm
        _ = (w + j * 3 ^ (k - 1)) % 3 ^ (k - 1) := by rw [h2]
        _ = w := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwlt]
    have hback := congrArg (half3 (k - 1)) h2m
    rwa [half3_dbl3_b26 (Nat.mod_lt _ hpos)] at hback
  unfold pushforward3
  refine Finset.sum_bij (fun j _ => half3 k (w + j * 3 ^ (k - 1)) / 3 ^ (k - 1)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    have hlt2 : half3 k (w + j * 3 ^ (k - 1)) < 3 * 3 ^ (k - 1) := by
      rw [← h3k]; exact halfModOdd_lt_b26 hodd (hwlt_lift j hj)
    exact Nat.div_lt_of_lt_mul (by linarith)
  · intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_range] at hj1 hj2
    have hhalf_eq : half3 k (w + j1 * 3 ^ (k - 1)) = half3 k (w + j2 * 3 ^ (k - 1)) := by
      have d1 := Nat.mod_add_div (half3 k (w + j1 * 3 ^ (k - 1))) (3 ^ (k - 1))
      have d2 := Nat.mod_add_div (half3 k (w + j2 * 3 ^ (k - 1))) (3 ^ (k - 1))
      rw [hmod_half_all j1 hj1] at d1
      rw [hmod_half_all j2 hj2] at d2
      rw [heq] at d1
      linarith
    have hdbl_eq := congrArg (dbl3 k) hhalf_eq
    rw [dbl3_half3_b26 (hwlt_lift j1 hj1), dbl3_half3_b26 (hwlt_lift j2 hj2)] at hdbl_eq
    have : j1 * 3 ^ (k - 1) = j2 * 3 ^ (k - 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right hpos this
  · intro r hr
    simp only [Finset.mem_range] at hr
    have hwh : half3 (k - 1) w < 3 ^ (k - 1) := halfModOdd_lt_b26 hodd1 hwlt
    have hrlt : half3 (k - 1) w + r * 3 ^ (k - 1) < 3 ^ k := by
      rw [h3k]
      calc half3 (k - 1) w + r * 3 ^ (k - 1)
          < 3 ^ (k - 1) + r * 3 ^ (k - 1) := Nat.add_lt_add_right hwh _
        _ ≤ 3 ^ (k - 1) + 2 * 3 ^ (k - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = 3 * 3 ^ (k - 1) := by ring
    let x := dbl3 k (half3 (k - 1) w + r * 3 ^ (k - 1))
    have hxmod : x % 3 ^ (k - 1) = w := by
      unfold x dbl3
      rw [Nat.mod_mod_of_dvd _ hdvd]
      calc (2 * (half3 (k - 1) w + r * 3 ^ (k - 1))) % 3 ^ (k - 1)
          = (2 * half3 (k - 1) w + (2 * r) * 3 ^ (k - 1)) % 3 ^ (k - 1) := by ring_nf
        _ = (2 * half3 (k - 1) w) % 3 ^ (k - 1) := Nat.add_mul_mod_self_right _ _ _
        _ = w := dbl3_half3_b26 hwlt
    have hxlt : x < 3 ^ k := Nat.mod_lt _ (pow_three_pos_b26 k)
    refine ⟨x / 3 ^ (k - 1), ?_, ?_⟩
    · simp only [Finset.mem_range]
      rw [h3k] at hxlt
      exact Nat.div_lt_of_lt_mul (by linarith)
    · have hxeq : w + (x / 3 ^ (k - 1)) * 3 ^ (k - 1) = x := by
        have := Nat.mod_add_div x (3 ^ (k - 1))
        rw [hxmod] at this
        linarith
      rw [hxeq]
      have hhx : half3 k x = half3 (k - 1) w + r * 3 ^ (k - 1) := half3_dbl3_b26 hrlt
      rw [hhx, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hwh, zero_add]
  · intro j hj
    simp only [Finset.mem_range] at hj
    have hdeq : half3 k (w + j * 3 ^ (k - 1)) =
        half3 (k - 1) w + half3 k (w + j * 3 ^ (k - 1)) / 3 ^ (k - 1) * 3 ^ (k - 1) := by
      have := Nat.mod_add_div (half3 k (w + j * 3 ^ (k - 1))) (3 ^ (k - 1))
      rw [hmod_half_all j hj] at this
      linarith
    rw [← hdeq]

private lemma pushforward3_preserves_KLFeasible3_b26 {k : ℕ} (hk : 3 ≤ k) (γ : ℝ) {p : ℕ → ℝ}
    (hp : KLFeasible3 k γ p) :
    KLFeasible3 (k - 1) γ (pushforward3 k p) := by
  have hk2 : 2 ≤ k := by omega
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b26 (by omega)
  have h3km1 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
    have := pow_three_succ_pred_b26 (k := k - 1) (by omega)
    have hsub : k - 1 - 1 = k - 2 := by omega
    rwa [hsub] at this
  have h9km1 : 9 ∣ 3 ^ (k - 1) := nine_dvd_pow_three_b26 (by omega)
  have h3d : 3 ∣ 3 ^ (k - 1) := three_dvd_pow_three_b26 (by omega)
  have hpos1 : 0 < 3 ^ (k - 1) := pow_three_pos_b26 (k - 1)
  have hpos2 : 0 < 3 ^ (k - 2) := pow_three_pos_b26 (k - 2)
  have hmem_lift : ∀ w ∈ U3 (k - 1), ∀ j < 3, w + j * 3 ^ (k - 1) ∈ U3 k := by
    intro w hw j hj
    rw [mem_U3_iff_b26] at hw ⊢
    refine ⟨?_, ?_⟩
    · rw [h3k]
      calc w + j * 3 ^ (k - 1)
          < 3 ^ (k - 1) + j * 3 ^ (k - 1) := Nat.add_lt_add_right hw.1 _
        _ ≤ 3 ^ (k - 1) + 2 * 3 ^ (k - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = 3 * 3 ^ (k - 1) := by ring
    · rcases h3d with ⟨t, ht⟩
      rw [ht]
      have hrew : w + j * (3 * t) = w + 3 * (j * t) := by ring
      rw [hrew, Nat.add_mul_mod_self_left]
      exact hw.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    exact Finset.sum_nonneg fun j hj =>
      hp.1 _ (hmem_lift w hw j (Finset.mem_range.1 hj))
  · rw [← hp.2.1, sum_U3_fiber_b26 hk2 p]
    rfl
  · intro w hw
    rw [← pushforward3_half_sum_b26 hk2 p w hw]
    unfold pushforward3
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun j hj =>
      hp.2.2.1 _ (hmem_lift w hw j (Finset.mem_range.1 hj))
  · intro w hw
    -- For w ∈ Act3 (k - 1), all three lifts w_r := w + r * 3^(k - 1) lie in Act3 k!
    have hwU : w ∈ U3 (k - 1) := (Finset.mem_filter.1 hw).1
    have hwAct_lift : ∀ r < 3, w + r * 3 ^ (k - 1) ∈ Act3 k := by
      intro r hr
      rw [mem_Act3_iff_b26] at hw ⊢
      have hm := mem_U3_iff_b26.1 (hmem_lift w hwU r hr)
      refine ⟨hm.1, hm.2, ?_⟩
      rcases h9km1 with ⟨t, ht⟩
      rw [ht]
      have hrew : w + r * (9 * t) = w + 9 * (r * t) := by ring
      rw [hrew, Nat.add_mul_mod_self_left]
      exact hw.2.2
    -- Rewrite LHS as sum over 9 elements {oddLift3 (k - 1) w j + s * 3^(k - 1)}
    let q : ℕ → ℝ := fun v => p v - (2 : ℝ) ^ (-γ) * p (half3 k v)
    have hlhs_eq :
        ∑ j ∈ Finset.range 3,
          (pushforward3 k p (oddLift3 (k - 1) w j) -
            (2 : ℝ) ^ (-γ) * pushforward3 k p (half3 (k - 1) (oddLift3 (k - 1) w j))) =
        ∑ j ∈ Finset.range 3, ∑ s ∈ Finset.range 3,
          q (oddLift3 (k - 1) w j + s * 3 ^ (k - 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlj : oddLift3 (k - 1) w j ∈ U3 (k - 1) :=
        oddLift3_mem_U3_b26 (by omega) hw (Finset.mem_range.1 hj)
      rw [← pushforward3_half_sum_b26 hk2 p _ hlj]
      unfold pushforward3
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hlhs_eq]
    -- Rewrite RHS via hp.2.2.2 on each of the 3 lifts w + r * 3^(k - 1) ∈ Act3 k!
    have hrhs_eq :
        ((3 : ℝ) / 2) ^ γ * pushforward3 k p w =
        ∑ r ∈ Finset.range 3, ∑ t ∈ Finset.range 3,
          q (oddLift3 k (w + r * 3 ^ (k - 1)) t) := by
      unfold pushforward3
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      exact (hp.2.2.2 _ (hwAct_lift r (Finset.mem_range.1 hr))).symm
    rw [hrhs_eq]
    -- Both double sums cover the EXACT same 9-element fiber {v < 3^k : v ≡ oddBase3 (k - 1) w (mod 3^(k - 2))}!
    have hsub2 : k - 1 - 1 = k - 2 := by omega
    have hbase_mod : ∀ r < 3,
        oddBase3 k (w + r * 3 ^ (k - 1)) % 3 ^ (k - 2) = oddBase3 (k - 1) w := by
      intro r _
      unfold oddBase3
      rw [hsub2]
      have hdvd2 : 3 ^ (k - 2) ∣ 3 ^ (k - 1) := ⟨3, by rw [h3km1]; ring⟩
      rw [Nat.mod_mod_of_dvd _ hdvd2]
      have hwge1 : 1 ≤ 2 * w := by
        have := (mem_Act3_iff_b26.1 hw).2.2; omega
      have hdiv : (2 * (w + r * 3 ^ (k - 1)) - 1) / 3 =
          (2 * w - 1) / 3 + (2 * r) * 3 ^ (k - 2) := by
        have hrew : 2 * (w + r * 3 ^ (k - 1)) - 1 =
            (2 * w - 1) + 3 * ((2 * r) * 3 ^ (k - 2)) := by
          have hmul : 2 * (r * 3 ^ (k - 1)) = 3 * ((2 * r) * 3 ^ (k - 2)) := by
            rw [h3km1]; ring
          omega
        rw [hrew, Nat.add_mul_div_left _ _ (by omega : 0 < 3)]
      rw [hdiv, Nat.add_mul_mod_self_right]
    have hbase_div_inj : ∀ r1 < 3, ∀ r2 < 3,
        oddBase3 k (w + r1 * 3 ^ (k - 1)) / 3 ^ (k - 2) =
        oddBase3 k (w + r2 * 3 ^ (k - 1)) / 3 ^ (k - 2) → r1 = r2 := by
      intro r1 hr1 r2 hr2 heq
      have hbase_eq : oddBase3 k (w + r1 * 3 ^ (k - 1)) = oddBase3 k (w + r2 * 3 ^ (k - 1)) := by
        have d1 := Nat.mod_add_div (oddBase3 k (w + r1 * 3 ^ (k - 1))) (3 ^ (k - 2))
        have d2 := Nat.mod_add_div (oddBase3 k (w + r2 * 3 ^ (k - 1))) (3 ^ (k - 2))
        rw [hbase_mod r1 hr1] at d1
        rw [hbase_mod r2 hr2] at d2
        rw [heq] at d1
        linarith
      have h1 : oddLift3 k (w + r1 * 3 ^ (k - 1)) 0 = oddLift3 k (w + r2 * 3 ^ (k - 1)) 0 := by
        simp [oddLift3, hbase_eq]
      have h2 := congrArg (parentAct3 k) h1
      rw [parentAct3_oddLift3_b26 hk2 (hwAct_lift r1 hr1),
        parentAct3_oddLift3_b26 hk2 (hwAct_lift r2 hr2)] at h2
      have : r1 * 3 ^ (k - 1) = r2 * 3 ^ (k - 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos1 this
    rw [← Finset.sum_product', ← Finset.sum_product']
    symm
    refine Finset.sum_bij
      (fun p _ => (oddBase3 k (w + p.1 * 3 ^ (k - 1)) / 3 ^ (k - 2), p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      refine ⟨?_, hp.2⟩
      have hlt : oddBase3 k (w + p.1 * 3 ^ (k - 1)) < 3 * 3 ^ (k - 2) := by
        rw [← h3km1]; exact Nat.mod_lt _ hpos1
      exact Nat.div_lt_of_lt_mul (by linarith)
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      exact Prod.ext (hbase_div_inj p1.1 hp1.1 p2.1 hp2.1 h1) h2
    · -- Surjectivity onto (range 3) × (range 3) follows from injectivity + equal finite cardinality!
      intro target ht
      have hfin : (Finset.image (fun r => oddBase3 k (w + r * 3 ^ (k - 1)) / 3 ^ (k - 2))
          (Finset.range 3)) = Finset.range 3 := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
          rcases hy with ⟨r, _, rfl⟩
          have hlt : oddBase3 k (w + r * 3 ^ (k - 1)) < 3 * 3 ^ (k - 2) := by
            rw [← h3km1]; exact Nat.mod_lt _ hpos1
          exact Nat.div_lt_of_lt_mul (by linarith)
        · rw [Finset.card_image_of_injOn (fun r1 hr1 r2 hr2 heq =>
            hbase_div_inj r1 (Finset.mem_range.1 hr1) r2 (Finset.mem_range.1 hr2) heq)]
      simp only [Finset.mem_product, Finset.mem_range] at ht
      have ht1 : target.1 ∈ Finset.image
          (fun r => oddBase3 k (w + r * 3 ^ (k - 1)) / 3 ^ (k - 2)) (Finset.range 3) := by
        rw [hfin]; exact Finset.mem_range.2 ht.1
      rcases Finset.mem_image.1 ht1 with ⟨r, hr, hr_eq⟩
      refine ⟨(r, target.2), Finset.mem_product.2 ⟨hr, Finset.mem_range.2 ht.2⟩, ?_⟩
      exact Prod.ext hr_eq rfl
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      dsimp
      congr 1
      unfold oddLift3
      rw [hsub2]
      have hd := Nat.mod_add_div (oddBase3 k (w + p.1 * 3 ^ (k - 1))) (3 ^ (k - 2))
      rw [hbase_mod p.1 hp.1] at hd
      linarith

private lemma gVec_inner_eq_one_b26 (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) {p : ℕ → ℝ}
    (hp : k = 1 → ∑ u ∈ U3 1, p u = 1) (hf : 2 ≤ k → KLFeasible3 k γ p) :
    ∑ u ∈ U3 k, gVec k γ u * p u = 1 := by
  induction k generalizing p with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [gVec, one_mul]
      exact hp rfl
    | succ n =>
      have hk2 : 2 ≤ n + 2 := by omega
      have hfeas := hf hk2
      change ∑ u ∈ U3 (n + 2), Tgamma (n + 2) γ (gVec (n + 1) γ) u * p u = 1
      rw [Tgamma_adjoint_b26 hk2 γ hfeas (gVec (n + 1) γ)]
      have hstep := ih (by omega) (p := pushforward3 (n + 2) p)
        (fun h1 => by
          have hn0 : n = 0 := by omega
          subst hn0
          rw [← hfeas.2.1, sum_U3_fiber_b26 (by omega : 2 ≤ 2) p]
          rfl)
        (fun hge2 => pushforward3_preserves_KLFeasible3_b26 (by omega : 3 ≤ n + 2) γ hfeas)
      simpa using hstep

private lemma gVec_pos_b26 (k : ℕ) (γ : ℝ) (u : ℕ) : 0 < gVec k γ u := by
  induction k generalizing u with
  | zero => simp [gVec]
  | succ m ih =>
    cases m with
    | zero => simp [gVec]
    | succ n =>
      change 0 < Tgamma (n + 2) γ (gVec (n + 1) γ) u
      unfold Tgamma
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub]
      have h1 : 0 < (2 : ℝ) ^ (-γ) * gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1)) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (ih _)
      have h2 : 0 ≤ if u % 9 = 2 ∨ u % 9 = 8 then
          ((3 : ℝ) / 2) ^ γ * gVec (n + 1) γ (oddBase3 (n + 2) u) else 0 := by
        split_ifs
        · exact le_of_lt (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (ih _))
        · exact le_rfl
      linarith

private lemma gVec_mean_b26 (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) :
    (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, gVec k γ u = h3 γ ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hne : ((U3 1).card : ℝ) ≠ 0 := card_U3_ne_zero_real_b26 (by omega)
      simp only [gVec, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.sub_self, pow_zero]
      field_simp [hne]
    | succ n =>
      have hk2 : 2 ≤ n + 2 := by omega
      have hne : ((U3 (n + 2)).card : ℝ) ≠ 0 := card_U3_ne_zero_real_b26 (by omega)
      have hne1 : ((U3 (n + 1)).card : ℝ) ≠ 0 := card_U3_ne_zero_real_b26 (by omega)
      have hcard_ratio : ((U3 (n + 2)).card : ℝ) = 3 * ((U3 (n + 1)).card : ℝ) := by
        rw [card_U3_b26 (by omega), card_U3_b26 (by omega)]
        have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ']
        have hsub1 : n + 2 - 1 = n + 1 := by omega
        have hsub2 : n + 1 - 1 = n := by omega
        rw [hsub1, hsub2, hpow]
        push_cast
        ring
      -- Compute ∑_{u ∈ U3 (n+2)} Tgamma (n+2) γ (gVec (n+1) γ) u directly!
      have hsum :
          ∑ u ∈ U3 (n + 2), gVec (n + 2) γ u =
            (3 * (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ) * ∑ w ∈ U3 (n + 1), gVec (n + 1) γ w := by
        change ∑ u ∈ U3 (n + 2), Tgamma (n + 2) γ (gVec (n + 1) γ) u = _
        unfold Tgamma
        have hsub0 : n + 2 - 1 = n + 1 := by omega
        rw [hsub0, Finset.sum_add_distrib]
        have heven :
            ∑ u ∈ U3 (n + 2), (2 : ℝ) ^ (-γ) * gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1)) =
              3 * (2 : ℝ) ^ (-γ) * ∑ w ∈ U3 (n + 1), gVec (n + 1) γ w := by
          rw [← Finset.mul_sum]
          have h1 :
              ∑ u ∈ U3 (n + 2), gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1)) =
                ∑ v ∈ U3 (n + 2), gVec (n + 1) γ (v % 3 ^ (n + 1)) := by
            rw [← sum_U3_dbl3_b26 (by omega : 1 ≤ n + 2)
              (fun v => gVec (n + 1) γ (v % 3 ^ (n + 1)))]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hdvd : 3 ^ (n + 1) ∣ 3 ^ (n + 2) := ⟨3, by rw [pow_succ]⟩
            unfold dbl3
            rw [Nat.mod_mod_of_dvd _ hdvd]
          rw [h1, sum_U3_fiber_b26 hk2, hsub0]
          have hfib :
              ∑ w ∈ U3 (n + 1), ∑ j ∈ Finset.range 3,
                gVec (n + 1) γ ((w + j * 3 ^ (n + 1)) % 3 ^ (n + 1)) =
              3 * ∑ w ∈ U3 (n + 1), gVec (n + 1) γ w := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw => ?_
            have hwlt : w < 3 ^ (n + 1) := (mem_U3_iff_b26.1 hw).1
            have hconst : ∀ j ∈ Finset.range 3,
                gVec (n + 1) γ ((w + j * 3 ^ (n + 1)) % 3 ^ (n + 1)) = gVec (n + 1) γ w := by
              intro j _
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwlt]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
            simp [nsmul_eq_mul]
          rw [hfib]
          ring
        have hodd :
            ∑ u ∈ U3 (n + 2),
              (if u % 9 = 2 ∨ u % 9 = 8 then
                ((3 : ℝ) / 2) ^ γ * gVec (n + 1) γ (oddBase3 (n + 2) u) else 0) =
              ((3 : ℝ) / 2) ^ γ * ∑ w ∈ U3 (n + 1), gVec (n + 1) γ w := by
          rw [← Finset.sum_filter]
          change ∑ u ∈ Act3 (n + 2), ((3 : ℝ) / 2) ^ γ * gVec (n + 1) γ (oddBase3 (n + 2) u) = _
          rw [← Finset.mul_sum, sum_Act3_oddBase3_b26 hk2 (gVec (n + 1) γ), hsub0]
        rw [heven, hodd]
        ring
      rw [hsum, hcard_ratio]
      have hih : (1 / ((U3 (n + 1)).card : ℝ)) * ∑ u ∈ U3 (n + 1), gVec (n + 1) γ u = h3 γ ^ n := by
        simpa using ih (by omega)
      have hsub : n + 1 + 1 - 1 = n + 1 := by omega
      rw [hsub, pow_succ']
      unfold h3 hGen
      calc (1 / (3 * ((U3 (n + 1)).card : ℝ))) *
            ((3 * (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ) * ∑ w ∈ U3 (n + 1), gVec (n + 1) γ w)
          = ((2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3) *
              ((1 / ((U3 (n + 1)).card : ℝ)) * ∑ w ∈ U3 (n + 1), gVec (n + 1) γ w) := by
              field_simp [hne1]
        _ = ((2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3) * h3 γ ^ n := by rw [hih]
        _ = ((2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3) *
              ((2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3) ^ n := by rfl

private lemma finset_cauchy_schwarz_b26 {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i j : ι, (a i * b j - a j * b i) ^ 2 =
        (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 - 2 * ((a i * b i) * (a j * b j)) := by
      intro i j; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

private lemma mod9_active_mass_and_cs_b26 {k : ℕ} (hk : 2 ≤ k) (γ : ℝ) {p : ℕ → ℝ}
    (hp : KLFeasible3 k γ p) :
    (∑ u ∈ Act3 k, p u = ((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ)) ∧
    (1 + (9 / 2 : ℝ) * ((1 / 3 : ℝ) - (((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ))) ^ 2 ≤ kappa2 k p) := by
  -- Step 1: exact active mass from Tgamma_adjoint applied to f ≡ 1!
  have h1 := Tgamma_adjoint_b26 hk γ hp (fun _ => 1)
  have hrhs1 : ∑ w ∈ U3 (k - 1), (1 : ℝ) * pushforward3 k p w = 1 := by
    simp only [one_mul]
    rw [← hp.2.1, sum_U3_fiber_b26 hk p]
    rfl
  rw [hrhs1] at h1
  unfold Tgamma at h1
  simp only [mul_one, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2.1] at h1
  have hact_sum :
      ∑ u ∈ U3 k, (if u % 9 = 2 ∨ u % 9 = 8 then ((3 : ℝ) / 2) ^ γ else 0) * p u =
        ((3 : ℝ) / 2) ^ γ * ∑ u ∈ Act3 k, p u := by
    rw [Finset.mul_sum, Act3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [hact_sum] at h1
  have h32pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
  have hmass : ∑ u ∈ Act3 k, p u = ((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ) := by
    have hmul : ((3 : ℝ) / 2) ^ γ * ∑ u ∈ Act3 k, p u = 1 - (2 : ℝ) ^ (-γ) := by linarith
    have hinv : (((3 : ℝ) / 2) ^ γ)⁻¹ = ((2 : ℝ) / 3) ^ γ := by
      rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num
    have hprod : ((2 : ℝ) / 3) ^ γ * (2 : ℝ) ^ (-γ) = (3 : ℝ) ^ (-γ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      norm_num
    calc ∑ u ∈ Act3 k, p u
        = (((3 : ℝ) / 2) ^ γ)⁻¹ * (((3 : ℝ) / 2) ^ γ * ∑ u ∈ Act3 k, p u) := by
            field_simp [ne_of_gt h32pos]
      _ = ((2 : ℝ) / 3) ^ γ * (1 - (2 : ℝ) ^ (-γ)) := by rw [hinv, hmul]
      _ = ((2 : ℝ) / 3) ^ γ - ((2 : ℝ) / 3) ^ γ * (2 : ℝ) ^ (-γ) := by ring
      _ = ((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ) := by rw [hprod]
  refine ⟨hmass, ?_⟩
  -- Step 2: 2-bin Cauchy–Schwarz on Act3 k (card = n/3) and U3 k \ Act3 k (card = 2n/3)!
  let A := Act3 k
  let B := (U3 k).filter (fun u => ¬ (u % 9 = 2 ∨ u % 9 = 8))
  have hdisj : Disjoint A B := by
    dsimp only [A, B, Act3]
    rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
  have hunion : A ∪ B = U3 k := Finset.filter_union_filter_not_eq _ _
  have hcardA : (A.card : ℝ) = ((U3 k).card : ℝ) / 3 := by
    have hA := card_Act3_b26 hk
    have hU := card_U3_b26 (by omega : 1 ≤ k)
    have hpow : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
      have hsplit : k - 1 = 1 + (k - 2) := by omega
      conv_lhs => rw [hsplit, pow_add]
      norm_num
    rw [hA, hU, hpow]
    push_cast
    ring
  have hcardB : (B.card : ℝ) = 2 * ((U3 k).card : ℝ) / 3 := by
    have htot : (A.card : ℝ) + (B.card : ℝ) = ((U3 k).card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion] : A.card + B.card = (U3 k).card)
    linarith [hcardA]
  have hn_pos : (0 : ℝ) < ((U3 k).card : ℝ) := card_U3_pos_real_b26 (by omega)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by linarith
  have hsum_split : ∑ u ∈ U3 k, (p u) ^ 2 = (∑ u ∈ A, (p u) ^ 2) + (∑ u ∈ B, (p u) ^ 2) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hsum_p_split : ∑ u ∈ A, p u + ∑ u ∈ B, p u = 1 := by
    rw [← Finset.sum_union hdisj, hunion, hp.2.1]
  have hcsA : (∑ u ∈ A, p u) ^ 2 ≤ (A.card : ℝ) * ∑ u ∈ A, (p u) ^ 2 := by
    have h := finset_cauchy_schwarz_b26 A (fun _ => 1) p
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hcsB : (∑ u ∈ B, p u) ^ 2 ≤ (B.card : ℝ) * ∑ u ∈ B, (p u) ^ 2 := by
    have h := finset_cauchy_schwarz_b26 B (fun _ => 1) p
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  set m := ∑ u ∈ A, p u with hm_def
  have hB_sum : ∑ u ∈ B, p u = 1 - m := by linarith
  have hleA : 3 * m ^ 2 ≤ ((U3 k).card : ℝ) * ∑ u ∈ A, (p u) ^ 2 := by
    rw [hcardA] at hcsA
    linarith
  have hleB : (3 / 2 : ℝ) * (1 - m) ^ 2 ≤ ((U3 k).card : ℝ) * ∑ u ∈ B, (p u) ^ 2 := by
    rw [hB_sum, hcardB] at hcsB
    linarith
  unfold kappa2
  rw [hsum_split, mul_add, ← hmass]
  nlinarith [hleA, hleB]

private lemma dualGrad_inner_ge_b26 {k : ℕ} (hk : 2 ≤ k) (γ y0 : ℝ) (yeq μ : ℕ → ℝ)
    (hμ : ∀ u ∈ U3 k, 0 ≤ μ u) {p : ℕ → ℝ} (hp : KLFeasible3 k γ p) :
    ∑ u ∈ U3 k, dualGrad k γ y0 yeq μ u * p u =
      y0 + ∑ v ∈ U3 k, μ v * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v)) ∧
    y0 ≤ ∑ u ∈ U3 k, dualGrad k γ y0 yeq μ u * p u := by
  let wq : ℕ → ℝ := fun v => μ v + yeq (parentAct3 k v)
  have hstep1 :
      ∑ u ∈ U3 k, dualGrad k γ y0 yeq μ u * p u =
        y0 - (∑ u ∈ Act3 k, ((3 : ℝ) / 2) ^ γ * yeq u * p u) +
          (∑ u ∈ U3 k, wq u * p u) -
          (∑ u ∈ U3 k, (2 : ℝ) ^ (-γ) * wq (dbl3 k u) * p u) := by
    have hpt : ∀ u ∈ U3 k,
        dualGrad k γ y0 yeq μ u * p u =
          y0 * p u - (if u % 9 = 2 ∨ u % 9 = 8 then ((3 : ℝ) / 2) ^ γ * yeq u else 0) * p u +
            wq u * p u - (2 : ℝ) ^ (-γ) * wq (dbl3 k u) * p u := by
      intro u _
      unfold dualGrad
      dsimp only [wq]
      ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ u ∈ U3 k, y0 * p u = y0 := by rw [← Finset.mul_sum, hp.2.1, mul_one]
    have h2 :
        ∑ u ∈ U3 k, (if u % 9 = 2 ∨ u % 9 = 8 then ((3 : ℝ) / 2) ^ γ * yeq u else 0) * p u =
          ∑ u ∈ Act3 k, ((3 : ℝ) / 2) ^ γ * yeq u * p u := by
      rw [Act3, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [h1, h2]
  have hdbl_term :
      ∑ u ∈ U3 k, (2 : ℝ) ^ (-γ) * wq (dbl3 k u) * p u =
        ∑ v ∈ U3 k, wq v * ((2 : ℝ) ^ (-γ) * p (half3 k v)) := by
    rw [← sum_U3_dbl3_b26 (by omega : 1 ≤ k) (fun v => wq v * ((2 : ℝ) ^ (-γ) * p (half3 k v)))]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [half3_dbl3_b26 (mem_U3_iff_b26.1 hu).1]
    ring
  have hdiff :
      (∑ u ∈ U3 k, wq u * p u) - (∑ u ∈ U3 k, (2 : ℝ) ^ (-γ) * wq (dbl3 k u) * p u) =
        ∑ v ∈ U3 k, wq v * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v)) := by
    rw [hdbl_term, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hyeq_term :
      ∑ v ∈ U3 k, yeq (parentAct3 k v) * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v)) =
        ∑ u ∈ Act3 k, ((3 : ℝ) / 2) ^ γ * yeq u * p u := by
    rw [sum_U3_eq_sum_Act3_oddLift3_b26 hk]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hinner :
        ∑ j ∈ Finset.range 3,
          yeq (parentAct3 k (oddLift3 k u j)) *
            (p (oddLift3 k u j) - (2 : ℝ) ^ (-γ) * p (half3 k (oddLift3 k u j))) =
        yeq u * ∑ j ∈ Finset.range 3,
            (p (oddLift3 k u j) - (2 : ℝ) ^ (-γ) * p (half3 k (oddLift3 k u j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [parentAct3_oddLift3_b26 hk hu]
    rw [hinner, hp.2.2.2 u hu]
    ring
  have hsplit_wq :
      ∑ v ∈ U3 k, wq v * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v)) =
        (∑ v ∈ U3 k, μ v * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v))) +
        (∑ v ∈ U3 k, yeq (parentAct3 k v) * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v))) := by
    dsimp only [wq]
    simp_rw [add_mul, Finset.sum_add_distrib]
  have heq_main :
      ∑ u ∈ U3 k, dualGrad k γ y0 yeq μ u * p u =
        y0 + ∑ v ∈ U3 k, μ v * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v)) := by
    linarith [hstep1, hdiff, hsplit_wq, hyeq_term]
  refine ⟨heq_main, ?_⟩
  rw [heq_main]
  have hnn : 0 ≤ ∑ v ∈ U3 k, μ v * (p v - (2 : ℝ) ^ (-γ) * p (half3 k v)) :=
    Finset.sum_nonneg fun v hv => mul_nonneg (hμ v hv) (hp.2.2.1 v hv)
  linarith

/-- General Finset `3`-Term Hölder Negative-Moment Lower Bound (`∀ q > 1, ∀ s > 0`):
If `∑_{u ∈ S} p_u = 1` (`p ≥ 0`) and `∑_{u ∈ S} g_u · p_u ≤ 1` (`g > 0`), then
`|S|^{q - 1} ∑_{u ∈ S} p_u^q ≥ ((1 / |S|) ∑_{u ∈ S} g_u^{-s})^{-(q - 1)}`. -/
private lemma three_term_holder_finset_b26 {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {p g : ι → ℝ} (hp0 : ∀ u ∈ S, 0 ≤ p u) (hg0 : ∀ u ∈ S, 0 < g u)
    (hp1 : ∑ u ∈ S, p u = 1) (hgp1 : ∑ u ∈ S, g u * p u ≤ 1)
    {q s : ℝ} (hq : 1 < q) (hs : 0 < s) :
    (((1 : ℝ) / (S.card : ℝ)) * ∑ u ∈ S, (g u) ^ (-s)) ^ (-(q - 1)) ≤
      (S.card : ℝ) ^ (q - 1) * ∑ u ∈ S, (p u) ^ q := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  -- Step 1 (Jensen/Hölder): 1 ≤ ∑_{u ∈ S} p_u * g_u^{-α} for α = s * (q - 1) / q > 0
  let α : ℝ := s * (q - 1) / q
  have hα : 0 < α := by positivity
  let t : ℝ := α / (1 + α)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one (by linarith)]
    linarith
  have h1mt : 0 < 1 - t := by linarith
  have hconj1 : Real.HolderConjugate (1 / t) (1 / (1 - t)) :=
    Real.holderConjugate_iff.2 ⟨by rw [one_lt_div ht0]; exact ht1,
      by simp only [one_div, inv_inv]; ring⟩
  have hfac1 : ∀ u ∈ S, p u = (g u * p u) ^ t * ((p u) ^ (1 - t) * (g u) ^ (-t)) := by
    intro u hu
    have hpu := hp0 u hu
    have hgu := hg0 u hu
    rw [Real.mul_rpow (le_of_lt hgu) hpu]
    by_cases hpz : p u = 0
    · simp [hpz, Real.zero_rpow (ne_of_gt ht0), Real.zero_rpow (ne_of_gt h1mt)]
    · have hppos : 0 < p u := lt_of_le_of_ne hpu (Ne.symm hpz)
      calc p u = p u ^ (1 : ℝ) * (1 : ℝ) := by simp
        _ = p u ^ (t + (1 - t)) * g u ^ (t + (-t)) := by
              rw [add_sub_cancel, add_neg_cancel, Real.rpow_zero]
        _ = (p u ^ t * p u ^ (1 - t)) * (g u ^ t * g u ^ (-t)) := by
              rw [Real.rpow_add hppos, Real.rpow_add hgu]
        _ = (g u ^ t * p u ^ t) * (p u ^ (1 - t) * g u ^ (-t)) := by ring
  have hholder1 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S)
    (f := fun u => (g u * p u) ^ t)
    (g := fun u => (p u) ^ (1 - t) * (g u) ^ (-t))
    hconj1
    (fun u hu => Real.rpow_nonneg (mul_nonneg (le_of_lt (hg0 u hu)) (hp0 u hu)) _)
    (fun u hu => mul_nonneg (Real.rpow_nonneg (hp0 u hu) _) (Real.rpow_nonneg (le_of_lt (hg0 u hu)) _))
  have hlhs1 : ∑ u ∈ S, (g u * p u) ^ t * ((p u) ^ (1 - t) * (g u) ^ (-t)) = 1 := by
    calc ∑ u ∈ S, (g u * p u) ^ t * ((p u) ^ (1 - t) * (g u) ^ (-t))
        = ∑ u ∈ S, p u := Finset.sum_congr rfl fun u hu => (hfac1 u hu).symm
      _ = 1 := hp1
  have htermA : ∑ u ∈ S, ((g u * p u) ^ t) ^ (1 / t) = ∑ u ∈ S, g u * p u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Real.rpow_mul (mul_nonneg (le_of_lt (hg0 u hu)) (hp0 u hu)),
      mul_one_div_cancel (ne_of_gt ht0), Real.rpow_one]
  have hdiv_t : t / (1 - t) = α := by
    dsimp only [t]
    field_simp [show (1 : ℝ) + α ≠ 0 by linarith]
    ring
  have htermB :
      ∑ u ∈ S, ((p u) ^ (1 - t) * (g u) ^ (-t)) ^ (1 / (1 - t)) =
        ∑ u ∈ S, p u * (g u) ^ (-α) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hp0 u hu) _) (Real.rpow_nonneg (le_of_lt (hg0 u hu)) _),
      ← Real.rpow_mul (hp0 u hu), ← Real.rpow_mul (le_of_lt (hg0 u hu)),
      mul_one_div_cancel (ne_of_gt h1mt), Real.rpow_one]
    congr 2
    rw [neg_mul, ← div_eq_mul_one_div, hdiv_t]
  rw [hlhs1, htermA, htermB] at hholder1
  simp only [one_div_one_div] at hholder1
  have hA_le1 : (∑ u ∈ S, g u * p u) ^ t ≤ 1 := by
    have hnn : 0 ≤ ∑ u ∈ S, g u * p u :=
      Finset.sum_nonneg fun u hu => mul_nonneg (le_of_lt (hg0 u hu)) (hp0 u hu)
    calc (∑ u ∈ S, g u * p u) ^ t ≤ (1 : ℝ) ^ t := Real.rpow_le_rpow hnn hgp1 (le_of_lt ht0)
      _ = 1 := Real.one_rpow t
  have hB_nn : 0 ≤ ∑ u ∈ S, p u * (g u) ^ (-α) :=
    Finset.sum_nonneg fun u hu => mul_nonneg (hp0 u hu) (Real.rpow_nonneg (le_of_lt (hg0 u hu)) _)
  have hB_ge1_pow : 1 ≤ (∑ u ∈ S, p u * (g u) ^ (-α)) ^ (1 - t) := by
    have h1 := mul_le_mul_of_nonneg_right hA_le1 (Real.rpow_nonneg hB_nn (1 - t))
    linarith
  have hB_ge1 : 1 ≤ ∑ u ∈ S, p u * (g u) ^ (-α) := by
    have hpow := Real.rpow_le_rpow (by norm_num) hB_ge1_pow (le_of_lt (one_div_pos.2 h1mt))
    rw [Real.one_rpow, ← Real.rpow_mul hB_nn, mul_one_div_cancel (ne_of_gt h1mt), Real.rpow_one] at hpow
    exact hpow
  -- Step 2 (Hölder with conjugate exponents (q, q / (q - 1))):
  let q' : ℝ := q / (q - 1)
  have hconj2 : Real.HolderConjugate q q' :=
    Real.holderConjugate_iff.2 ⟨hq, by dsimp only [q']; field_simp [ne_of_gt hq0, ne_of_gt hqm1]; ring⟩
  have hholder2 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S)
    (f := p) (g := fun u => (g u) ^ (-α)) hconj2 hp0
    (fun u hu => Real.rpow_nonneg (le_of_lt (hg0 u hu)) _)
  have hgpow : ∑ u ∈ S, ((g u) ^ (-α)) ^ q' = ∑ u ∈ S, (g u) ^ (-s) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Real.rpow_mul (le_of_lt (hg0 u hu))]
    congr 1
    dsimp only [α, q']
    field_simp [ne_of_gt hq0, ne_of_gt hqm1]
  rw [hgpow] at hholder2
  have h1le : 1 ≤ (∑ u ∈ S, (p u) ^ q) ^ (1 / q) * (∑ u ∈ S, (g u) ^ (-s)) ^ (1 / q') :=
    le_trans hB_ge1 hholder2
  -- Step 3: raise to the q-th power!
  have hpq_nn : 0 ≤ ∑ u ∈ S, (p u) ^ q :=
    Finset.sum_nonneg fun u hu => Real.rpow_nonneg (hp0 u hu) _
  have hgs_pos : 0 < ∑ u ∈ S, (g u) ^ (-s) :=
    Finset.sum_pos (fun u hu => Real.rpow_pos_of_pos (hg0 u hu) _) hS
  have hpowq := Real.rpow_le_rpow (by norm_num) h1le (le_of_lt hq0)
  rw [Real.one_rpow,
    Real.mul_rpow (Real.rpow_nonneg hpq_nn _) (Real.rpow_nonneg (le_of_lt hgs_pos) _),
    ← Real.rpow_mul hpq_nn, ← Real.rpow_mul (le_of_lt hgs_pos),
    one_div_mul_cancel (ne_of_gt hq0), Real.rpow_one] at hpowq
  have hq'q : 1 / q' * q = q - 1 := by
    dsimp only [q']
    field_simp [ne_of_gt hq0, ne_of_gt hqm1]
  rw [hq'q] at hpowq
  -- Factor ∑ g^{-s} = |S| * ((1 / |S|) * ∑ g^{-s})
  have hmean_pos : 0 < ((1 : ℝ) / (S.card : ℝ)) * ∑ u ∈ S, (g u) ^ (-s) :=
    mul_pos (one_div_pos.2 hcard_pos) hgs_pos
  have hsplit_g : (∑ u ∈ S, (g u) ^ (-s)) ^ (q - 1) =
      (S.card : ℝ) ^ (q - 1) * (((1 : ℝ) / (S.card : ℝ)) * ∑ u ∈ S, (g u) ^ (-s)) ^ (q - 1) := by
    rw [← Real.mul_rpow (le_of_lt hcard_pos) (le_of_lt hmean_pos)]
    congr 1
    field_simp [ne_of_gt hcard_pos]
  rw [hsplit_g] at hpowq
  have hprod : 1 ≤ ((S.card : ℝ) ^ (q - 1) * ∑ u ∈ S, (p u) ^ q) *
      (((1 : ℝ) / (S.card : ℝ)) * ∑ u ∈ S, (g u) ^ (-s)) ^ (q - 1) := by
    linarith
  have hmpow_pos : 0 < (((1 : ℝ) / (S.card : ℝ)) * ∑ u ∈ S, (g u) ^ (-s)) ^ (q - 1) :=
    Real.rpow_pos_of_pos hmean_pos _
  rw [Real.rpow_neg (le_of_lt hmean_pos), ← one_div, div_le_iff₀ hmpow_pos]
  linarith

private lemma strictConvexOn_const_mul_b26 {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ => c * f x) := by
  refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith

private lemma strictConvexOn_rpow_base_b26 {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) :
    StrictConvexOn ℝ Set.univ (fun γ : ℝ => a ^ γ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy u v hu hv huv
  have hlog_ne : Real.log a ≠ 0 := by
    intro h0
    rcases (Real.log_eq_zero.1 h0) with h | h | h
    · linarith
    · exact ha1 h
    · linarith
  have hsc := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log a)) (Set.mem_univ (y * Real.log a))
    (fun heq => hxy (mul_right_cancel₀ hlog_ne heq)) hu hv huv
  simpa only [smul_eq_mul, Real.rpow_def_of_pos ha0,
    show (u * x + v * y) * Real.log a = u * (x * Real.log a) + v * (y * Real.log a) by ring,
    mul_comm (Real.log a)] using hsc

private lemma q2_strictConvex_and_window_b26 :
    q2 (1 / 2) = 1 ∧ q2 1 = 1 ∧ StrictConvexOn ℝ Set.univ q2 ∧
    ∀ γ : ℝ, q2 γ < 1 ↔ (1 / 2 : ℝ) < γ ∧ γ < 1 := by
  have hhalf : q2 (1 / 2) = 1 := by
    unfold q2
    have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have h94 : ((9 : ℝ) / 4) ^ (1 / 2 : ℝ) = 3 / 2 := by
      rw [← Real.sqrt_eq_rpow, show ((9 : ℝ) / 4) = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h4, h94]
    norm_num
  have hone : q2 1 = 1 := by
    unfold q2
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_one, Real.rpow_one]
    norm_num
  have hsc1 : StrictConvexOn ℝ Set.univ (fun γ : ℝ => ((1 / 4 : ℝ) ^ γ)) :=
    strictConvexOn_rpow_base_b26 (by norm_num) (by norm_num)
  have hsc2 : StrictConvexOn ℝ Set.univ (fun γ : ℝ => ((9 / 4 : ℝ) ^ γ)) :=
    strictConvexOn_rpow_base_b26 (by norm_num) (by norm_num)
  have hsc : StrictConvexOn ℝ Set.univ q2 := by
    have hqeq : q2 = fun γ => (1 / 4 : ℝ) ^ γ + (1 / 3 : ℝ) * ((9 / 4 : ℝ) ^ γ) := by
      funext γ
      unfold q2
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4)]
      ring_nf
    rw [hqeq]
    exact hsc1.add (strictConvexOn_const_mul_b26 (by norm_num : (0 : ℝ) < 1 / 3) hsc2)
  refine ⟨hhalf, hone, hsc, fun γ => ?_⟩
  constructor
  · intro hlt
    by_contra hnot
    by_cases hle : γ ≤ 1 / 2
    · by_cases heq : γ = 1 / 2
      · rw [heq, hhalf] at hlt; linarith
      · have hlt' : γ < 1 / 2 := lt_of_le_of_ne hle heq
        let t : ℝ := (1 / 2 - γ) / (1 - γ)
        have ht0 : 0 < t := div_pos (by linarith) (by linarith)
        have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
        have hcomb : (1 - t) * γ + t * 1 = 1 / 2 := by
          dsimp only [t]; field_simp [show (1 : ℝ) - γ ≠ 0 by linarith]; ring
        have hsc' := hsc.2 (Set.mem_univ γ) (Set.mem_univ 1) (by linarith)
          (show 0 < 1 - t by linarith) ht0 (by ring)
        simp only [smul_eq_mul] at hsc'
        rw [hcomb, hhalf, hone] at hsc'
        nlinarith
    · have hge : 1 ≤ γ := by
        have : (1 / 2 : ℝ) < γ := lt_of_not_ge hle
        by_contra hlt1
        exact hnot ⟨this, lt_of_not_ge hlt1⟩
      by_cases heq : γ = 1
      · rw [heq, hone] at hlt; linarith
      · have hgt1 : 1 < γ := lt_of_le_of_ne hge (Ne.symm heq)
        let t : ℝ := (1 / 2 : ℝ) / (γ - 1 / 2)
        have ht0 : 0 < t := div_pos (by norm_num) (by linarith)
        have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
        have hcomb : (1 - t) * (1 / 2) + t * γ = 1 := by
          have hden : (2 : ℝ) * γ - 1 ≠ 0 := by linarith
          dsimp only [t]
          field_simp [show γ - 1 / 2 ≠ 0 by linarith]
          ring
        have hsc' := hsc.2 (Set.mem_univ (1 / 2)) (Set.mem_univ γ) (by linarith)
          (show 0 < 1 - t by linarith) ht0 (by ring)
        simp only [smul_eq_mul] at hsc'
        rw [hcomb, hhalf, hone] at hsc'
        nlinarith
  · rintro ⟨h1, h2⟩
    let t : ℝ := 2 * γ - 1
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
    have hcomb : (1 - t) * (1 / 2) + t * 1 = γ := by dsimp only [t]; ring
    have hsc' := hsc.2 (Set.mem_univ (1 / 2)) (Set.mem_univ 1) (by norm_num)
      (show 0 < 1 - t by linarith) ht0 (by ring)
    simp only [smul_eq_mul] at hsc'
    rw [hcomb, hhalf, hone] at hsc'
    linarith

private lemma gVec_second_moment_recurrence_b26 {k : ℕ} (hk : 2 ≤ k) (γ : ℝ) :
    (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ 2 =
      q2 γ * ((1 / ((U3 (k - 1)).card : ℝ)) * ∑ w ∈ U3 (k - 1), (gVec (k - 1) γ w) ^ 2) +
      (2 / 3 : ℝ) * ((3 / 4 : ℝ) ^ γ) *
        ((1 / ((U3 (k - 1)).card : ℝ)) *
          ∑ w ∈ U3 (k - 1), gVec (k - 1) γ ((3 * w + 1) % 3 ^ (k - 1)) * gVec (k - 1) γ w) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hne1 : ((U3 (n + 1)).card : ℝ) ≠ 0 := card_U3_ne_zero_real_b26 (by omega)
  have hcard_ratio : ((U3 (n + 2)).card : ℝ) = 3 * ((U3 (n + 1)).card : ℝ) := by
    rw [card_U3_b26 (by omega), card_U3_b26 (by omega)]
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ']
    have hsub1 : n + 2 - 1 = n + 1 := by omega
    have hsub2 : n + 1 - 1 = n := by omega
    rw [hsub1, hsub2, hpow]
    push_cast
    ring
  have hdvd : 3 ^ (n + 1) ∣ 3 ^ (n + 2) := ⟨3, by rw [pow_succ]⟩
  have hsub0 : n + 2 - 1 = n + 1 := by omega
  have hsq_expand :
      ∑ u ∈ U3 (n + 2), (gVec (n + 2) γ u) ^ 2 =
        (∑ u ∈ U3 (n + 2), ((2 : ℝ) ^ (-γ)) ^ 2 * (gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1))) ^ 2) +
        (∑ u ∈ Act3 (n + 2), (((3 : ℝ) / 2) ^ γ) ^ 2 * (gVec (n + 1) γ (oddBase3 (n + 2) u)) ^ 2) +
        2 * ((2 : ℝ) ^ (-γ) * ((3 : ℝ) / 2) ^ γ) *
          (∑ u ∈ Act3 (n + 2),
            gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1)) * gVec (n + 1) γ (oddBase3 (n + 2) u)) := by
    have hterm : ∀ u ∈ U3 (n + 2),
        (gVec (n + 2) γ u) ^ 2 =
          ((2 : ℝ) ^ (-γ)) ^ 2 * (gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1))) ^ 2 +
          (if u % 9 = 2 ∨ u % 9 = 8 then
            (((3 : ℝ) / 2) ^ γ) ^ 2 * (gVec (n + 1) γ (oddBase3 (n + 2) u)) ^ 2 else 0) +
          (if u % 9 = 2 ∨ u % 9 = 8 then
            2 * ((2 : ℝ) ^ (-γ) * ((3 : ℝ) / 2) ^ γ) *
              (gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1)) * gVec (n + 1) γ (oddBase3 (n + 2) u))
            else 0) := by
      intro u _
      change (Tgamma (n + 2) γ (gVec (n + 1) γ) u) ^ 2 = _
      unfold Tgamma
      rw [hsub0]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [← Finset.sum_filter]; rfl
    · rw [← Finset.sum_filter, ← Finset.mul_sum]; rfl
  -- Term 1: 3 * (2^{-γ})^2 * ∑_{w ∈ U3 (n+1)} g_{n+1}(w)^2
  have hT1 :
      ∑ u ∈ U3 (n + 2), ((2 : ℝ) ^ (-γ)) ^ 2 * (gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1))) ^ 2 =
        3 * ((2 : ℝ) ^ (-γ)) ^ 2 * ∑ w ∈ U3 (n + 1), (gVec (n + 1) γ w) ^ 2 := by
    rw [← Finset.mul_sum]
    have h1 :
        ∑ u ∈ U3 (n + 2), (gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1))) ^ 2 =
          ∑ v ∈ U3 (n + 2), (gVec (n + 1) γ (v % 3 ^ (n + 1))) ^ 2 := by
      rw [← sum_U3_dbl3_b26 (by omega : 1 ≤ n + 2)
        (fun v => (gVec (n + 1) γ (v % 3 ^ (n + 1))) ^ 2)]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold dbl3
      rw [Nat.mod_mod_of_dvd _ hdvd]
    rw [h1, sum_U3_fiber_b26 (by omega : 2 ≤ n + 2), hsub0]
    have hfib :
        ∑ w ∈ U3 (n + 1), ∑ j ∈ Finset.range 3,
          (gVec (n + 1) γ ((w + j * 3 ^ (n + 1)) % 3 ^ (n + 1))) ^ 2 =
        3 * ∑ w ∈ U3 (n + 1), (gVec (n + 1) γ w) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwlt : w < 3 ^ (n + 1) := (mem_U3_iff_b26.1 hw).1
      have hconst : ∀ j ∈ Finset.range 3,
          (gVec (n + 1) γ ((w + j * 3 ^ (n + 1)) % 3 ^ (n + 1))) ^ 2 = (gVec (n + 1) γ w) ^ 2 := by
        intro j _
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwlt]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
      simp [nsmul_eq_mul]
    rw [hfib]; ring
  -- Term 2: ((3/2)^γ)^2 * ∑_{w ∈ U3 (n+1)} g_{n+1}(w)^2
  have hT2 :
      ∑ u ∈ Act3 (n + 2), (((3 : ℝ) / 2) ^ γ) ^ 2 * (gVec (n + 1) γ (oddBase3 (n + 2) u)) ^ 2 =
        (((3 : ℝ) / 2) ^ γ) ^ 2 * ∑ w ∈ U3 (n + 1), (gVec (n + 1) γ w) ^ 2 := by
    rw [← Finset.mul_sum, sum_Act3_oddBase3_b26 (by omega : 2 ≤ n + 2)
      (fun w => (gVec (n + 1) γ w) ^ 2), hsub0]
  -- Term 3: cross sum via dbl3_mod_pred_of_Act3_b26 + sum_Act3_oddBase3_b26
  have hT3 :
      ∑ u ∈ Act3 (n + 2),
        gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1)) * gVec (n + 1) γ (oddBase3 (n + 2) u) =
      ∑ w ∈ U3 (n + 1),
        gVec (n + 1) γ ((3 * w + 1) % 3 ^ (n + 1)) * gVec (n + 1) γ w := by
    have hrew :
        ∑ u ∈ Act3 (n + 2),
          gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1)) * gVec (n + 1) γ (oddBase3 (n + 2) u) =
        ∑ u ∈ Act3 (n + 2),
          gVec (n + 1) γ ((3 * oddBase3 (n + 2) u + 1) % 3 ^ (n + 1)) *
            gVec (n + 1) γ (oddBase3 (n + 2) u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hd := dbl3_mod_pred_of_Act3_b26 (by omega : 2 ≤ n + 2) hu
      rw [hsub0] at hd
      rw [hd]
    rw [hrew]
    have hbij := sum_Act3_oddBase3_b26 (by omega : 2 ≤ n + 2)
      (fun w => gVec (n + 1) γ ((3 * w + 1) % 3 ^ (n + 1)) * gVec (n + 1) γ w)
    rwa [hsub0] at hbij
  -- Power identities
  have hw2sq : ((2 : ℝ) ^ (-γ)) ^ 2 = (4 : ℝ) ^ (-γ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-γ) * (2 : ℕ) = (2 : ℝ) * (-γ) by norm_num; ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hw32sq : (((3 : ℝ) / 2) ^ γ) ^ 2 = ((9 : ℝ) / 4) ^ γ := by
    rw [← Real.rpow_natCast (((3 : ℝ) / 2) ^ γ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      show γ * (2 : ℕ) = (2 : ℝ) * γ by norm_num; ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  have hcrossw : (2 : ℝ) ^ (-γ) * ((3 : ℝ) / 2) ^ γ = ((3 : ℝ) / 4) ^ γ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  rw [hsq_expand, hT1, hT2, hT3, hw2sq, hw32sq, hcrossw, hcard_ratio]
  unfold q2
  rw [hsub0]
  field_simp [hne1]

private lemma hGen_deriv_at_one_b26 {m : ℕ} (hm : 3 ≤ m) :
    HasDerivAt (hGen m) ((1 / 2 : ℝ) * Real.log ((m : ℝ) / 4)) 1 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have h1 : HasDerivAt (fun γ : ℝ => (2 : ℝ) ^ (-γ)) (-((2 : ℝ) ^ (-(1 : ℝ)) * Real.log 2)) 1 := by
    have hcomp := (hasDerivAt_neg (1 : ℝ)).const_rpow (by norm_num : (0 : ℝ) < 2)
    convert hcomp using 1
    ring
  have h2 : HasDerivAt (fun γ : ℝ => ((m : ℝ) / 2) ^ γ / (m : ℝ))
      ((((m : ℝ) / 2) ^ (1 : ℝ) * Real.log ((m : ℝ) / 2)) / (m : ℝ)) 1 := by
    have hd := ((hasDerivAt_id' (1 : ℝ)).const_rpow hm2).div_const (m : ℝ)
    convert hd using 1
    ring
  have hsum := h1.add h2
  have hval :
      -((2 : ℝ) ^ (-(1 : ℝ)) * Real.log 2) +
        (((m : ℝ) / 2) ^ (1 : ℝ) * Real.log ((m : ℝ) / 2)) / (m : ℝ) =
      (1 / 2 : ℝ) * Real.log ((m : ℝ) / 4) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one, Real.rpow_one]
    have hlog1 : Real.log ((m : ℝ) / 2) = Real.log (m : ℝ) - Real.log 2 :=
      Real.log_div (ne_of_gt hm0) (by norm_num)
    have hlog2 : Real.log ((m : ℝ) / 4) = Real.log (m : ℝ) - Real.log 4 :=
      Real.log_div (ne_of_gt hm0) (by norm_num)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog1, hlog2, hlog4]
    field_simp [ne_of_gt hm0]
    ring
  rw [hval] at hsum
  exact hsum

private lemma hGen_strictConvex_b26 {m : ℕ} (hm : 3 ≤ m) :
    StrictConvexOn ℝ Set.univ (hGen m) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hm2ne1 : (m : ℝ) / 2 ≠ 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsc1 : StrictConvexOn ℝ Set.univ (fun γ : ℝ => (1 / 2 : ℝ) ^ γ) :=
    strictConvexOn_rpow_base_b26 (by norm_num) (by norm_num)
  have hsc2 : StrictConvexOn ℝ Set.univ (fun γ : ℝ => ((m : ℝ) / 2) ^ γ) :=
    strictConvexOn_rpow_base_b26 hm2 hm2ne1
  have heq : hGen m = fun γ => (1 / 2 : ℝ) ^ γ + (1 / (m : ℝ)) * (((m : ℝ) / 2) ^ γ) := by
    funext γ
    unfold hGen
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  rw [heq]
  exact hsc1.add (strictConvexOn_const_mul_b26 (one_div_pos.2 hm0) hsc2)

private lemma hGen_at_zero_b26 {m : ℕ} : hGen m 0 = 1 + 1 / (m : ℝ) := by
  unfold hGen
  simp

private lemma hGen_at_one_b26 {m : ℕ} (hm : 1 ≤ m) : hGen m 1 = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold hGen
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one, Real.rpow_one]
  field_simp [hm0]
  ring

private lemma h3_gt_one_on_Ioo_b26 {γ : ℝ} (hγ1 : γ < 1) : 1 < h3 γ := by
  have hderiv : HasDerivAt (hGen 3) ((1 / 2 : ℝ) * Real.log (3 / 4 : ℝ)) 1 :=
    hGen_deriv_at_one_b26 (by omega)
  have hsc : StrictConvexOn ℝ Set.univ (hGen 3) := hGen_strictConvex_b26 (by omega)
  have hneg : (1 / 2 : ℝ) * Real.log (3 / 4 : ℝ) < 0 := by
    have hlog : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  -- By strict convexity, the tangent at 1 lies strictly below hGen 3 at γ ≠ 1!
  have hcvx := hsc.convexOn
  have hslope_lt : (hGen 3 1 - hGen 3 γ) / (1 - γ) < (1 / 2 : ℝ) * Real.log (3 / 4 : ℝ) := by
    -- Actually from strict convexity, secant (h(1) - h(γ)) / (1 - γ) < h'(1)!
    -- Wait: let's prove secant < h'(1) cleanly from StrictConvexOn + HasDerivAt!
    -- For every t ∈ (0, 1), h(1 - t*(1-γ)) < (1-t)*h(1) + t*h(γ), i.e.,
    -- (h(1) - h(1 - t*(1-γ))) / (t*(1-γ)) > (h(1) - h(γ)) / (1-γ).
    -- Better: split at midpoint m = (γ + 1) / 2!
    -- Strict convexity on [γ, 1] gives h(m) < (h(γ) + h(1)) / 2, hence secant on [γ, 1] < secant on [m, 1] ≤ h'(1)!
    let mid : ℝ := (γ + 1) / 2
    have hmid_lt : hGen 3 mid < (1 / 2 : ℝ) * hGen 3 γ + (1 / 2 : ℝ) * hGen 3 1 := by
      have h := hsc.2 (Set.mem_univ γ) (Set.mem_univ 1) (by linarith)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h
      have harg : (1 / 2 : ℝ) * γ + (1 / 2 : ℝ) * 1 = mid := by dsimp only [mid]; ring
      rwa [harg] at h
    -- Also for all x ∈ (mid, 1), slope (h(1) - h(x)) / (1 - x) ≥ (h(1) - h(mid)) / (1 - mid) by ConvexOn!
    have hsec_le_deriv : (hGen 3 1 - hGen 3 mid) / (1 - mid) ≤ (1 / 2 : ℝ) * Real.log (3 / 4 : ℝ) := by
      have htend : Filter.Tendsto (slope (hGen 3) 1)
          (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 / 2 : ℝ) * Real.log (3 / 4 : ℝ))) :=
        (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
          (nhdsWithin_mono 1 (fun x (hx : x < 1) => ne_of_lt hx))
      have hge : ∀ᶠ x in nhdsWithin 1 (Set.Iio 1),
          (hGen 3 1 - hGen 3 mid) / (1 - mid) ≤ slope (hGen 3) 1 x := by
        filter_upwards [Ioo_mem_nhdsLT (show mid < 1 by dsimp only [mid]; linarith)] with x hx
        have hxm : mid < x := hx.1
        have hx1 : x < 1 := hx.2
        have hsl := hcvx.secant_mono (Set.mem_univ 1) (Set.mem_univ mid) (Set.mem_univ x)
          (ne_of_lt (by dsimp only [mid]; linarith)) (ne_of_lt hx1) (le_of_lt hxm)
        rw [slope_def_field]
        have hrew1 : (hGen 3 mid - hGen 3 1) / (mid - 1) = (hGen 3 1 - hGen 3 mid) / (1 - mid) := by
          field_simp [show mid - 1 ≠ 0 by dsimp only [mid]; linarith,
            show 1 - mid ≠ 0 by dsimp only [mid]; linarith]
          ring
        linarith
      exact ge_of_tendsto htend hge
    have hmid_sub : 1 - mid = (1 - γ) / 2 := by dsimp only [mid]; ring
    have hsec_lt : (hGen 3 1 - hGen 3 γ) / (1 - γ) < (hGen 3 1 - hGen 3 mid) / (1 - mid) := by
      rw [hmid_sub, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  have h1 : hGen 3 1 = 1 := hGen_at_one_b26 (by omega)
  rw [h1] at hslope_lt
  have hnum : 1 - hGen 3 γ < 0 := by
    have := (div_lt_iff₀ (show 0 < 1 - γ by linarith)).1 (lt_trans hslope_lt hneg)
    linarith
  unfold h3
  linarith

/-- **Theorem 4 (`[LJ3B]` + `[LK3A]` + `[LK3B]` — ZERO-SOLVER Analytic Exponential Wall-1 `⇒`
Wall-2 `L^2` / `L^q` Bridge, Exact `mod 9` Cauchy–Schwarz, Dual Certificates, `3`-Term Hölder,
& Exact `q_2(γ)` Criticality + Second-Moment Recurrence)**:
1. **Exact Fiber-Averaging Conservation**: for ALL `k ≥ 2`, `γ : ℝ`, `KLFeasible3 k γ p`, and
   `f : ℕ → ℝ`, `⟨T_γ f, p⟩ = ⟨f, Π_* p⟩`, and for `k ≥ 3`, `Π_* p` preserves `KLFeasible3`.
2. **Exact All-`k` Normalization & Exponential Growth of `g_k = T_γ^{k - 1} 1`**:
   `∑_{u ∈ U_3(k)} g_k(u) · p(u) == 1` identically for ALL `k ≥ 2`, while
   `E_{U_3(k)}[g_k] = h_3(γ)^{k - 1}` with `h_3(γ) > 1` strictly for ALL `γ ∈ (0, 1)`.
3. **Exact `2`-Line `mod 9` Cauchy–Schwarz Wall-1 `⇒` Wall-2 Gap**:
   for ALL `k ≥ 2`, `γ ∈ (0, 1)`, and `KLFeasible3 k γ p`,
   `∑_{u ∈ Act_3(k)} p(u) = (2 / 3)^γ - 3^{-γ}` AND
   `κ_2(p) ≥ 1 + (9 / 2) · (1 / 3 - ((2 / 3)^γ - 3^{-γ}))^2 > 1` strictly!
4. **Exact General Dual Cauchy–Schwarz Certificate Theorem**:
   for ALL `k ≥ 2`, `γ`, `KLFeasible3 k γ p`, `y_0 > 0`, `y_eq`, `μ ≥ 0`,
   `κ_2(p) ≥ |U_3(k)| · y_0^2 / ∑_{u ∈ U_3(k)} (dualGrad k γ y_0 y_eq μ u)^2`.
5. **Exact `3`-Line `3`-Term Hölder `L^q` Bridge (ALL `q > 1`, ALL `s > 0`, ZERO solver!)**:
   for ALL `k ≥ 2`, `γ`, `q > 1`, `s > 0`, and `KLFeasible3 k γ p`,
   `κ_q(p) ≥ ((1 / |U_3(k)|) ∑_{u ∈ U_3(k)} (g_k(u))^{-s})^{-(q - 1)}`.
6. **Exact `L^2` Criticality of `T_γ` & Exact Second-Moment Recurrence**:
   `q_2(1 / 2) = q_2(1) = 1`, `StrictConvexOn ℝ univ q_2`, `q_2(γ) < 1 ↔ γ ∈ (1 / 2, 1)`, AND
   `E[g_k^2] = q_2(γ) E[g_{k - 1}^2] + (2 / 3)(3 / 4)^γ E_w[g_{k - 1}(3w + 1) g_{k - 1}(w)]` (`∀ k ≥ 2`). -/
theorem zero_solver_analytic_wall1_to_wall2_lq_bridge :
    (∀ (k : ℕ) (γ : ℝ) (p f : ℕ → ℝ), 2 ≤ k → KLFeasible3 k γ p →
      ∑ u ∈ U3 k, Tgamma k γ f u * p u = ∑ w ∈ U3 (k - 1), f w * pushforward3 k p w) ∧
    (∀ (k : ℕ) (γ : ℝ) (p : ℕ → ℝ), 3 ≤ k → KLFeasible3 k γ p →
      KLFeasible3 (k - 1) γ (pushforward3 k p)) ∧
    (∀ (k : ℕ) (γ : ℝ) (p : ℕ → ℝ), 2 ≤ k → KLFeasible3 k γ p →
      ∑ u ∈ U3 k, gVec k γ u * p u = 1) ∧
    (∀ (k : ℕ) (γ : ℝ), 1 ≤ k →
      (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, gVec k γ u = h3 γ ^ (k - 1)) ∧
    (∀ (k : ℕ) (γ : ℝ) (p : ℕ → ℝ), 2 ≤ k → 0 < γ → γ < 1 → KLFeasible3 k γ p →
      ∑ u ∈ Act3 k, p u = ((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ) ∧
      1 < 1 + (9 / 2 : ℝ) * ((1 / 3 : ℝ) - (((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ))) ^ 2 ∧
      1 + (9 / 2 : ℝ) * ((1 / 3 : ℝ) - (((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ))) ^ 2 ≤ kappa2 k p) ∧
    (∀ (k : ℕ) (γ y0 : ℝ) (yeq μ p : ℕ → ℝ), 2 ≤ k → 0 < y0 →
      (∀ u ∈ U3 k, 0 ≤ μ u) → KLFeasible3 k γ p →
      0 < ∑ u ∈ U3 k, (dualGrad k γ y0 yeq μ u) ^ 2 →
      ((U3 k).card : ℝ) * y0 ^ 2 / ∑ u ∈ U3 k, (dualGrad k γ y0 yeq μ u) ^ 2 ≤ kappa2 k p) ∧
    (∀ (k : ℕ) (γ q s : ℝ) (p : ℕ → ℝ), 2 ≤ k → 1 < q → 0 < s → KLFeasible3 k γ p →
      (((1 : ℝ) / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s)) ^ (-(q - 1)) ≤
        kappaQ k q p) ∧
    (q2 (1 / 2) = 1 ∧ q2 1 = 1 ∧ StrictConvexOn ℝ Set.univ q2 ∧
      (∀ γ : ℝ, q2 γ < 1 ↔ (1 / 2 : ℝ) < γ ∧ γ < 1) ∧
      (∀ (k : ℕ) (γ : ℝ), 2 ≤ k →
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ 2 =
          q2 γ * ((1 / ((U3 (k - 1)).card : ℝ)) * ∑ w ∈ U3 (k - 1), (gVec (k - 1) γ w) ^ 2) +
          (2 / 3 : ℝ) * ((3 / 4 : ℝ) ^ γ) *
            ((1 / ((U3 (k - 1)).card : ℝ)) *
              ∑ w ∈ U3 (k - 1),
                gVec (k - 1) γ ((3 * w + 1) % 3 ^ (k - 1)) * gVec (k - 1) γ w))) := by
  refine ⟨fun k γ p f hk hp => Tgamma_adjoint_b26 hk γ hp f,
    fun k γ p hk hp => pushforward3_preserves_KLFeasible3_b26 hk γ hp,
    fun k γ p hk hp => gVec_inner_eq_one_b26 k (by omega) γ (fun h => by omega) (fun _ => hp),
    fun k γ hk => gVec_mean_b26 k hk γ,
    ?_, ?_, ?_, ?_⟩
  · -- Part 5: exact mod 9 CS gap > 1 for all γ ∈ (0, 1)
    intro k γ p hk hγ0 hγ1 hp
    have hmod := mod9_active_mass_and_cs_b26 hk γ hp
    have hh3 := h3_gt_one_on_Ioo_b26 hγ1
    -- Note 1/3 - ((2/3)^γ - 3^{-γ}) = (h_3(γ) - 1) / (3/2)^γ > 0!
    have h32pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
    have hdiff_eq :
        ((3 : ℝ) / 2) ^ γ * ((1 / 3 : ℝ) - (((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ))) = h3 γ - 1 := by
      have hp1 : ((3 : ℝ) / 2) ^ γ * ((2 : ℝ) / 3) ^ γ = 1 := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        norm_num
      have hp2 : ((3 : ℝ) / 2) ^ γ * (3 : ℝ) ^ (-γ) = (2 : ℝ) ^ (-γ) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 3⁻¹)]
        norm_num
      unfold h3 hGen
      calc ((3 : ℝ) / 2) ^ γ * ((1 / 3 : ℝ) - (((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ)))
          = ((3 : ℝ) / 2) ^ γ / 3 - ((3 : ℝ) / 2) ^ γ * ((2 : ℝ) / 3) ^ γ +
              ((3 : ℝ) / 2) ^ γ * (3 : ℝ) ^ (-γ) := by ring
        _ = ((3 : ℝ) / 2) ^ γ / 3 - 1 + (2 : ℝ) ^ (-γ) := by rw [hp1, hp2]
        _ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 - 1 := by ring
    have hdiff_pos : 0 < (1 / 3 : ℝ) - (((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ)) := by
      nlinarith
    exact ⟨hmod.1, by nlinarith [sq_pos_of_pos hdiff_pos], hmod.2⟩
  · -- Part 6: general dual Cauchy–Schwarz certificate
    intro k γ y0 yeq μ p hk hy0 hμ hp hnorm_pos
    have hinner := (dualGrad_inner_ge_b26 hk γ y0 yeq μ hμ hp).2
    have hcs := finset_cauchy_schwarz_b26 (U3 k) (dualGrad k γ y0 yeq μ) p
    have hy0sq : y0 ^ 2 ≤ (∑ u ∈ U3 k, dualGrad k γ y0 yeq μ u * p u) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hy0) hinner 2
    have hcomb : y0 ^ 2 ≤ (∑ u ∈ U3 k, (dualGrad k γ y0 yeq μ u) ^ 2) * ∑ u ∈ U3 k, (p u) ^ 2 :=
      le_trans hy0sq hcs
    have hn_pos : (0 : ℝ) < ((U3 k).card : ℝ) := card_U3_pos_real_b26 (by omega)
    rw [div_le_iff₀ hnorm_pos]
    unfold kappa2
    nlinarith
  · -- Part 7: 3-line 3-term Hölder L^q bridge
    intro k γ q s p hk hq hs hp
    have hne : (U3 k).Nonempty := Finset.card_pos.1 (card_U3_pos_b26 (by omega))
    have hg1 : ∑ u ∈ U3 k, gVec k γ u * p u = 1 :=
      gVec_inner_eq_one_b26 k (by omega) γ (fun h => by omega) (fun _ => hp)
    exact three_term_holder_finset_b26 (U3 k) hne hp.1 (fun u _ => gVec_pos_b26 k γ u)
      hp.2.1 (le_of_eq hg1) hq hs
  · -- Part 8: q_2 criticality + exact second-moment recurrence
    obtain ⟨h1, h2, h3, h4⟩ := q2_strictConvex_and_window_b26
    exact ⟨h1, h2, h3, h4, fun k γ hk => gVec_second_moment_recurrence_b26 hk γ⟩

private lemma harmonic_split_ineq_b26 {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (a + b) ≤ θ ^ 2 / a + (1 - θ) ^ 2 / b := by
  have hab : 0 < a + b := by linarith
  rw [div_le_iff₀ hab]
  have hsq : 0 ≤ (θ * b - (1 - θ) * a) ^ 2 := sq_nonneg _
  have h1 : (θ ^ 2 / a + (1 - θ) ^ 2 / b) * (a + b) - 1 =
      (θ * b - (1 - θ) * a) ^ 2 / (a * b) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
    ring
  have hnn : 0 ≤ (θ * b - (1 - θ) * a) ^ 2 / (a * b) := div_nonneg hsq (le_of_lt (mul_pos ha hb))
  linarith

private lemma harmonic_bellman_step_b26 {L k : ℕ} (hL : 2 ≤ L) (hLk : L ≤ k)
    (γ ρ : ℝ) {c θ : ℕ → ℝ}
    (hc : ∀ v ∈ U3 L, 0 < c v)
    (hθ_out : ∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → θ u = 1)
    (hcert : ∀ v ∈ U3 L,
      c (half3 L v) * (θ (half3 L v)) ^ 2 * (2 : ℝ) ^ γ +
        (1 / 3 : ℝ) * c (parentAct3 L v) * (1 - θ (parentAct3 L v)) ^ 2 * ((2 : ℝ) / 3) ^ γ ≤
        ρ * c v) :
    (1 / ((U3 (k + 1)).card : ℝ)) * ∑ u ∈ U3 (k + 1), c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-(1 : ℝ)) ≤
      ρ * ((1 / ((U3 k).card : ℝ)) * ∑ v ∈ U3 k, c (v % 3 ^ L) * (gVec k γ v) ^ (-(1 : ℝ))) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k + 1 := by omega
  have hL1 : 1 ≤ L := by omega
  have hdvdLk : 3 ^ L ∣ 3 ^ k := pow_dvd_pow 3 hLk
  have hdvdLk1 : 3 ^ L ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (by omega)
  have hdvd3L : 3 ∣ 3 ^ L := three_dvd_pow_three_b26 hL1
  have hdvd9L : 9 ∣ 3 ^ L := nine_dvd_pow_three_b26 hL
  have hcard_ratio : ((U3 (k + 1)).card : ℝ) = 3 * ((U3 k).card : ℝ) := by
    rw [card_U3_b26 (by omega), card_U3_b26 hk1]
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b26 hk1
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, hpow]
    push_cast
    ring
  have hmemL : ∀ u ∈ U3 (k + 1), u % 3 ^ L ∈ U3 L := by
    intro u hu
    rw [mem_U3_iff_b26] at hu ⊢
    exact ⟨Nat.mod_lt _ (pow_three_pos_b26 L), by rw [Nat.mod_mod_of_dvd _ hdvd3L]; exact hu.2⟩
  have hmemLk : ∀ v ∈ U3 k, v % 3 ^ L ∈ U3 L := by
    intro v hv
    rw [mem_U3_iff_b26] at hv ⊢
    exact ⟨Nat.mod_lt _ (pow_three_pos_b26 L), by rw [Nat.mod_mod_of_dvd _ hdvd3L]; exact hv.2⟩
  have hinv2 : ((2 : ℝ) ^ (-γ))⁻¹ = (2 : ℝ) ^ γ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  have hinv32 : (((3 : ℝ) / 2) ^ γ)⁻¹ = ((2 : ℝ) / 3) ^ γ := by
    rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  -- Pointwise harmonic split on every u ∈ U3 (k + 1)!
  have hpt : ∀ u ∈ U3 (k + 1),
      c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-(1 : ℝ)) ≤
        c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ 2 * (2 : ℝ) ^ γ * (gVec k γ ((2 * u) % 3 ^ k)) ^ (-(1 : ℝ)) +
        if u % 9 = 2 ∨ u % 9 = 8 then
          c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ 2 * ((2 : ℝ) / 3) ^ γ *
            (gVec k γ (oddBase3 (k + 1) u)) ^ (-(1 : ℝ))
        else 0 := by
    intro u hu
    have hcpos : 0 < c (u % 3 ^ L) := hc _ (hmemL u hu)
    have ha_pos : 0 < (2 : ℝ) ^ (-γ) * gVec k γ ((2 * u) % 3 ^ k) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (gVec_pos_b26 k γ _)
    have hgk1_eq : gVec (k + 1) γ u = Tgamma (k + 1) γ (gVec k γ) u := by
      cases k with
      | zero => omega
      | succ m => rfl
    rw [hgk1_eq]
    unfold Tgamma
    have hsubk : k + 1 - 1 = k := by omega
    rw [hsubk]
    by_cases hact : u % 9 = 2 ∨ u % 9 = 8
    · simp only [hact, ↓reduceIte]
      have hb_pos : 0 < ((3 : ℝ) / 2) ^ γ * gVec k γ (oddBase3 (k + 1) u) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (gVec_pos_b26 k γ _)
      have hhs := harmonic_split_ineq_b26 (θ := θ (u % 3 ^ L)) ha_pos hb_pos
      have hmul := mul_le_mul_of_nonneg_left hhs (le_of_lt hcpos)
      have hrewL : c (u % 3 ^ L) * (1 / ((2 : ℝ) ^ (-γ) * gVec k γ ((2 * u) % 3 ^ k) +
          ((3 : ℝ) / 2) ^ γ * gVec k γ (oddBase3 (k + 1) u))) =
          c (u % 3 ^ L) * ((2 : ℝ) ^ (-γ) * gVec k γ ((2 * u) % 3 ^ k) +
            ((3 : ℝ) / 2) ^ γ * gVec k γ (oddBase3 (k + 1) u)) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div]
      have hrewR :
          c (u % 3 ^ L) * ((θ (u % 3 ^ L)) ^ 2 / ((2 : ℝ) ^ (-γ) * gVec k γ ((2 * u) % 3 ^ k)) +
            (1 - θ (u % 3 ^ L)) ^ 2 / (((3 : ℝ) / 2) ^ γ * gVec k γ (oddBase3 (k + 1) u))) =
          c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ 2 * (2 : ℝ) ^ γ * (gVec k γ ((2 * u) % 3 ^ k)) ^ (-(1 : ℝ)) +
          c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ 2 * ((2 : ℝ) / 3) ^ γ *
            (gVec k γ (oddBase3 (k + 1) u)) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, Real.rpow_neg_one, div_eq_mul_inv, div_eq_mul_inv,
          mul_inv, mul_inv, hinv2, hinv32]
        ring
      linarith
    · simp only [hact, ↓reduceIte, add_zero]
      have hmod9 : (u % 3 ^ L) % 9 = u % 9 := Nat.mod_mod_of_dvd u hdvd9L
      have hθ1 : θ (u % 3 ^ L) = 1 := hθ_out (u % 3 ^ L) (hmemL u hu) (by rwa [hmod9])
      rw [hθ1, one_pow, mul_one, Real.rpow_neg_one, Real.rpow_neg_one, mul_inv, hinv2]
      exact le_of_eq (by ring)
  -- Sum hpt over u ∈ U3 (k + 1) and re-index both sums onto v ∈ U3 k!
  have hsum_le :
      ∑ u ∈ U3 (k + 1), c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-(1 : ℝ)) ≤
        (∑ u ∈ U3 (k + 1),
          c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ 2 * (2 : ℝ) ^ γ *
            (gVec k γ ((2 * u) % 3 ^ k)) ^ (-(1 : ℝ))) +
        (∑ u ∈ Act3 (k + 1),
          c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ 2 * ((2 : ℝ) / 3) ^ γ *
            (gVec k γ (oddBase3 (k + 1) u)) ^ (-(1 : ℝ))) := by
    calc ∑ u ∈ U3 (k + 1), c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-(1 : ℝ))
        ≤ ∑ u ∈ U3 (k + 1),
            (c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ 2 * (2 : ℝ) ^ γ *
              (gVec k γ ((2 * u) % 3 ^ k)) ^ (-(1 : ℝ)) +
            if u % 9 = 2 ∨ u % 9 = 8 then
              c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ 2 * ((2 : ℝ) / 3) ^ γ *
                (gVec k γ (oddBase3 (k + 1) u)) ^ (-(1 : ℝ))
            else 0) := Finset.sum_le_sum hpt
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          rfl
  -- First sum: u % 3^L = half3 L (((2*u) % 3^k) % 3^L), each v ∈ U3 k hit 3 times!
  have hsum1 :
      ∑ u ∈ U3 (k + 1),
        c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ 2 * (2 : ℝ) ^ γ *
          (gVec k γ ((2 * u) % 3 ^ k)) ^ (-(1 : ℝ)) =
      3 * ∑ v ∈ U3 k,
        c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ *
          (gVec k γ v) ^ (-(1 : ℝ)) := by
    have hu_eq : ∀ u ∈ U3 (k + 1), u % 3 ^ L = half3 L (((2 * u) % 3 ^ k) % 3 ^ L) := by
      intro u _
      rw [Nat.mod_mod_of_dvd _ hdvdLk]
      have h2m : (2 * u) % 3 ^ L = dbl3 L (u % 3 ^ L) := by
        unfold dbl3
        simp [Nat.mul_mod]
      rw [h2m, half3_dbl3_b26 (Nat.mod_lt _ (pow_three_pos_b26 L))]
    have hstep1 :
        ∑ u ∈ U3 (k + 1),
          c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ 2 * (2 : ℝ) ^ γ *
            (gVec k γ ((2 * u) % 3 ^ k)) ^ (-(1 : ℝ)) =
        ∑ u ∈ U3 (k + 1),
          c (half3 L (((2 * u) % 3 ^ k) % 3 ^ L)) *
            (θ (half3 L (((2 * u) % 3 ^ k) % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ *
            (gVec k γ ((2 * u) % 3 ^ k)) ^ (-(1 : ℝ)) :=
      Finset.sum_congr rfl fun u hu => by rw [hu_eq u hu]
    rw [hstep1]
    have hdvd_k : 3 ^ k ∣ 3 ^ (k + 1) := ⟨3, by rw [pow_succ]⟩
    let F : ℕ → ℝ := fun v =>
      c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ *
        (gVec k γ v) ^ (-(1 : ℝ))
    have hstep2 : ∑ u ∈ U3 (k + 1), F ((2 * u) % 3 ^ k) = ∑ w ∈ U3 (k + 1), F (w % 3 ^ k) := by
      rw [← sum_U3_dbl3_b26 (by omega : 1 ≤ k + 1) (fun w => F (w % 3 ^ k))]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold dbl3
      rw [Nat.mod_mod_of_dvd _ hdvd_k]
    change ∑ u ∈ U3 (k + 1), F ((2 * u) % 3 ^ k) = 3 * ∑ v ∈ U3 k, F v
    rw [hstep2, sum_U3_fiber_b26 hk2]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvlt : v < 3 ^ k := (mem_U3_iff_b26.1 hv).1
    have hconst : ∀ j ∈ Finset.range 3, F ((v + j * 3 ^ k) % 3 ^ k) = F v := by
      intro j _; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
    simp [nsmul_eq_mul]
  -- Second sum: u % 3^L = parentAct3 L (oddBase3 (k+1) u % 3^L), bijection Act3 (k+1) ↔ U3 k!
  have hsum2 :
      ∑ u ∈ Act3 (k + 1),
        c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ 2 * ((2 : ℝ) / 3) ^ γ *
          (gVec k γ (oddBase3 (k + 1) u)) ^ (-(1 : ℝ)) =
      ∑ v ∈ U3 k,
        c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 * ((2 : ℝ) / 3) ^ γ *
          (gVec k γ v) ^ (-(1 : ℝ)) := by
    have hu_eq : ∀ u ∈ Act3 (k + 1), u % 3 ^ L = parentAct3 L (oddBase3 (k + 1) u % 3 ^ L) := by
      intro u hu
      have h3m := three_mul_oddLift3_add_one_mod_b26 (j := 0) hk2 hu
      simp only [oddLift3, zero_mul, add_zero] at h3m
      have hmodL := congrArg (· % 3 ^ L) h3m
      rw [Nat.mod_mod_of_dvd _ hdvdLk1, Nat.mod_mod_of_dvd _ hdvdLk1] at hmodL
      have h2m : (2 * u) % 3 ^ L = dbl3 L (u % 3 ^ L) := by
        unfold dbl3
        simp [Nat.mul_mod]
      have h3mL : (3 * oddBase3 (k + 1) u + 1) % 3 ^ L =
          (3 * (oddBase3 (k + 1) u % 3 ^ L) + 1) % 3 ^ L := by
        simp [Nat.add_mod, Nat.mul_mod]
      unfold parentAct3
      rw [← h3mL, hmodL, h2m, half3_dbl3_b26 (Nat.mod_lt _ (pow_three_pos_b26 L))]
    have hstep1 :
        ∑ u ∈ Act3 (k + 1),
          c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ 2 * ((2 : ℝ) / 3) ^ γ *
            (gVec k γ (oddBase3 (k + 1) u)) ^ (-(1 : ℝ)) =
        ∑ u ∈ Act3 (k + 1),
          c (parentAct3 L (oddBase3 (k + 1) u % 3 ^ L)) *
            (1 - θ (parentAct3 L (oddBase3 (k + 1) u % 3 ^ L))) ^ 2 * ((2 : ℝ) / 3) ^ γ *
            (gVec k γ (oddBase3 (k + 1) u)) ^ (-(1 : ℝ)) :=
      Finset.sum_congr rfl fun u hu => by rw [hu_eq u hu]
    rw [hstep1]
    have hbij := sum_Act3_oddBase3_b26 hk2
      (fun v => c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 *
        ((2 : ℝ) / 3) ^ γ * (gVec k γ v) ^ (-(1 : ℝ)))
    have hsub : k + 1 - 1 = k := by omega
    rwa [hsub] at hbij
  -- Combine hsum1 + hsum2, divide by 3 * |U3 k|, and apply hcert pointwise!
  have hcard_pos : (0 : ℝ) < ((U3 k).card : ℝ) := card_U3_pos_real_b26 hk1
  have hcard1_pos : (0 : ℝ) < ((U3 (k + 1)).card : ℝ) := card_U3_pos_real_b26 (by omega)
  rw [hsum1, hsum2] at hsum_le
  have hcomb :
      (1 / ((U3 (k + 1)).card : ℝ)) *
        (3 * ∑ v ∈ U3 k,
          c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ *
            (gVec k γ v) ^ (-(1 : ℝ)) +
        ∑ v ∈ U3 k,
          c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 *
            ((2 : ℝ) / 3) ^ γ * (gVec k γ v) ^ (-(1 : ℝ))) =
      (1 / ((U3 k).card : ℝ)) *
        ∑ v ∈ U3 k,
          (c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ +
            (1 / 3 : ℝ) * c (parentAct3 L (v % 3 ^ L)) *
              (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 * ((2 : ℝ) / 3) ^ γ) *
            (gVec k γ v) ^ (-(1 : ℝ)) := by
    rw [hcard_ratio]
    have hsplit_sum :
        ∑ v ∈ U3 k,
          (c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ +
            (1 / 3 : ℝ) * c (parentAct3 L (v % 3 ^ L)) *
              (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 * ((2 : ℝ) / 3) ^ γ) *
            (gVec k γ v) ^ (-(1 : ℝ)) =
        (∑ v ∈ U3 k,
          c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ *
            (gVec k γ v) ^ (-(1 : ℝ))) +
        (1 / 3 : ℝ) * (∑ v ∈ U3 k,
          c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 *
            ((2 : ℝ) / 3) ^ γ * (gVec k γ v) ^ (-(1 : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit_sum]
    set S1 := ∑ v ∈ U3 k,
      c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ *
        (gVec k γ v) ^ (-(1 : ℝ))
    set S2 := ∑ v ∈ U3 k,
      c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 *
        ((2 : ℝ) / 3) ^ γ * (gVec k γ v) ^ (-(1 : ℝ))
    field_simp [ne_of_gt hcard_pos]
  have hcert_sum :
      ∑ v ∈ U3 k,
        (c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ +
          (1 / 3 : ℝ) * c (parentAct3 L (v % 3 ^ L)) *
            (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 * ((2 : ℝ) / 3) ^ γ) *
          (gVec k γ v) ^ (-(1 : ℝ)) ≤
      ρ * ∑ v ∈ U3 k, c (v % 3 ^ L) * (gVec k γ v) ^ (-(1 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hcv := hcert (v % 3 ^ L) (hmemLk v hv)
    have hgnn : 0 ≤ (gVec k γ v) ^ (-(1 : ℝ)) :=
      le_of_lt (Real.rpow_pos_of_pos (gVec_pos_b26 k γ v) _)
    have hmul := mul_le_mul_of_nonneg_right hcv hgnn
    linarith
  calc (1 / ((U3 (k + 1)).card : ℝ)) * ∑ u ∈ U3 (k + 1), c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-(1 : ℝ))
      ≤ (1 / ((U3 (k + 1)).card : ℝ)) *
          (3 * ∑ v ∈ U3 k,
            c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ *
              (gVec k γ v) ^ (-(1 : ℝ)) +
          ∑ v ∈ U3 k,
            c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 *
              ((2 : ℝ) / 3) ^ γ * (gVec k γ v) ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 / ((U3 k).card : ℝ)) *
          ∑ v ∈ U3 k,
            (c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ 2 * (2 : ℝ) ^ γ +
              (1 / 3 : ℝ) * c (parentAct3 L (v % 3 ^ L)) *
                (1 - θ (parentAct3 L (v % 3 ^ L))) ^ 2 * ((2 : ℝ) / 3) ^ γ) *
              (gVec k γ v) ^ (-(1 : ℝ)) := hcomb
    _ ≤ (1 / ((U3 k).card : ℝ)) * (ρ * ∑ v ∈ U3 k, c (v % 3 ^ L) * (gVec k γ v) ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hcert_sum (by positivity)
    _ = ρ * ((1 / ((U3 k).card : ℝ)) * ∑ v ∈ U3 k, c (v % 3 ^ L) * (gVec k γ v) ^ (-(1 : ℝ))) := by
        ring

/-- **Theorem 4B (`[LL3A]` — The `6`-Line Pure-Rational Harmonic-Mean Contraction Theorem:
All-`k`, All-`q > 1` Exponential Wall-1 `⇒` Wall-2 `L^q` Bridge)**:
For ANY level `L ≥ 2`, ANY `γ : ℝ`, ANY `ρ > 0`, and ANY positive certificate `(c, θ)` on `U_3(L)`
(`c > 0`, `θ(u) = 1` outside `Act_3(L)`) with `c_min ≤ c(v)` (`∀ v ∈ U_3(L)`, `c_min > 0`)
satisfying the finite `2 · 3^{L - 1}`-inequality Bellman certificate
`c(v/2) · θ(v/2)^2 · 2^γ + (1/3) · c((3v + 1)/2) · (1 - θ((3v + 1)/2))^2 · (2/3)^γ ≤ ρ · c(v)`
for every `v ∈ U_3(L)`:
1. **Exact All-`k` Negative-Moment Exponential Decay (`∀ k ≥ L`)**:
   `E_{U_3(k)}[(gVec k γ)^{-1}] ≤ (Φ_L / c_min) · ρ^{k - L}`, where
   `Φ_L := (1 / |U_3(L)|) ∑_{u ∈ U_3(L)} c(u) · (gVec L γ u)^{-1} > 0`.
2. **Unconditional All-`k`, All-`q > 1` Exponential `L^q` Blowup (`∀ k ≥ L, ∀ q > 1, ∀ KLFeasible3 k γ p`)**:
   `κ_q(p) ≥ (c_min / Φ_L)^{q - 1} · (ρ^{-(q - 1)})^{k - L}`
   (which grows EXPONENTIALLY in `k → ∞` whenever `ρ < 1`!). -/
theorem harmonic_mean_contraction_all_k_lq_bridge
    {L : ℕ} (hL : 2 ≤ L) (γ ρ cmin : ℝ) (hρ : 0 < ρ) (hcmin : 0 < cmin)
    {c θ : ℕ → ℝ}
    (hc_lb : ∀ v ∈ U3 L, cmin ≤ c v)
    (hθ_out : ∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → θ u = 1)
    (hcert : ∀ v ∈ U3 L,
      c (half3 L v) * (θ (half3 L v)) ^ 2 * (2 : ℝ) ^ γ +
        (1 / 3 : ℝ) * c (parentAct3 L v) * (1 - θ (parentAct3 L v)) ^ 2 * ((2 : ℝ) / 3) ^ γ ≤
        ρ * c v) :
    let ΦL := (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))
    0 < ΦL ∧
    (∀ k : ℕ, L ≤ k →
      (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-(1 : ℝ)) ≤
        (ΦL / cmin) * ρ ^ (k - L)) ∧
    (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
      (cmin / ΦL) ^ (q - 1) * (ρ ^ (-(q - 1))) ^ (k - L) ≤ kappaQ k q p) := by
  dsimp only
  have hcpos : ∀ v ∈ U3 L, 0 < c v := fun v hv => lt_of_lt_of_le hcmin (hc_lb v hv)
  have hneL : (U3 L).Nonempty := Finset.card_pos.1 (card_U3_pos_b26 (by omega))
  have hΦL_pos :
      0 < (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ)) := by
    refine mul_pos (one_div_pos.2 (card_U3_pos_real_b26 (by omega))) ?_
    exact Finset.sum_pos (fun u hu => mul_pos (hcpos u hu) (Real.rpow_pos_of_pos (gVec_pos_b26 L γ u) _)) hneL
  -- Induction on m = k - L: Φ_{L + m} ≤ ρ^m * Φ_L!
  have hind : ∀ m : ℕ,
      (1 / ((U3 (L + m)).card : ℝ)) *
        ∑ u ∈ U3 (L + m), c (u % 3 ^ L) * (gVec (L + m) γ u) ^ (-(1 : ℝ)) ≤
      ρ ^ m * ((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      refine le_of_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Nat.mod_eq_of_lt (mem_U3_iff_b26.1 hu).1]
    | succ n ih =>
      have hstep := harmonic_bellman_step_b26 (k := L + n) hL (by omega) γ ρ hcpos hθ_out hcert
      have hadd : L + (n + 1) = (L + n) + 1 := by omega
      rw [hadd, pow_succ']
      calc (1 / ((U3 (L + n + 1)).card : ℝ)) *
            ∑ u ∈ U3 (L + n + 1), c (u % 3 ^ L) * (gVec (L + n + 1) γ u) ^ (-(1 : ℝ))
          ≤ ρ * ((1 / ((U3 (L + n)).card : ℝ)) *
              ∑ v ∈ U3 (L + n), c (v % 3 ^ L) * (gVec (L + n) γ v) ^ (-(1 : ℝ))) := hstep
        _ ≤ ρ * (ρ ^ n * ((1 / ((U3 L).card : ℝ)) *
              ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ)))) :=
            mul_le_mul_of_nonneg_left ih (le_of_lt hρ)
        _ = ρ * ρ ^ n * ((1 / ((U3 L).card : ℝ)) *
              ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))) := by ring
  have hdecay : ∀ k : ℕ, L ≤ k →
      (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-(1 : ℝ)) ≤
        (((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))) / cmin) *
          ρ ^ (k - L) := by
    intro k hLk
    have hk_eq : k = L + (k - L) := by omega
    have hmemLk : ∀ u ∈ U3 k, u % 3 ^ L ∈ U3 L := by
      intro u hu
      rw [mem_U3_iff_b26] at hu ⊢
      exact ⟨Nat.mod_lt _ (pow_three_pos_b26 L),
        by rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b26 (by omega))]; exact hu.2⟩
    have hlb :
        cmin * ((1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-(1 : ℝ))) ≤
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, c (u % 3 ^ L) * (gVec k γ u) ^ (-(1 : ℝ)) := by
      have hrew :
          cmin * ((1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-(1 : ℝ))) =
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, cmin * (gVec k γ u) ^ (-(1 : ℝ)) := by
        rw [← Finset.mul_sum]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_)
        (one_div_nonneg.2 (le_of_lt (card_U3_pos_real_b26 (by omega))))
      exact mul_le_mul_of_nonneg_right (hc_lb _ (hmemLk u hu))
        (le_of_lt (Real.rpow_pos_of_pos (gVec_pos_b26 k γ u) _))
    have hind_k :
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, c (u % 3 ^ L) * (gVec k γ u) ^ (-(1 : ℝ)) ≤
        ρ ^ (k - L) * ((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))) := by
      have h := hind (k - L)
      rwa [← hk_eq] at h
    have hcomb_c :
        cmin * ((1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-(1 : ℝ))) ≤
        ((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))) * ρ ^ (k - L) := by
      linarith
    have hrhs_div :
        (((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))) / cmin) *
          ρ ^ (k - L) =
        (((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))) *
          ρ ^ (k - L)) / cmin := div_mul_eq_mul_div _ _ _
    rw [hrhs_div, le_div_iff₀ hcmin]
    linarith
  refine ⟨hΦL_pos, hdecay, ?_⟩
  intro k q p hLk hq hp
  have hqm1 : 0 < q - 1 := by linarith
  have hmean_pos : 0 < (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-(1 : ℝ)) := by
    refine mul_pos (one_div_pos.2 (card_U3_pos_real_b26 (by omega))) ?_
    exact Finset.sum_pos (fun u _ => Real.rpow_pos_of_pos (gVec_pos_b26 k γ u) _)
      (Finset.card_pos.1 (card_U3_pos_b26 (by omega)))
  have hholder := zero_solver_analytic_wall1_to_wall2_lq_bridge.2.2.2.2.2.2.1 k γ q 1 p
    (by omega) hq (by norm_num) hp
  have hdec := hdecay k hLk
  -- Since 0 < E[g_k^{-1}] ≤ (Φ_L / cmin) * ρ^{k - L} and -(q - 1) < 0, rpow reverses the inequality!
  have hrev :
      ((((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))) / cmin) *
        ρ ^ (k - L)) ^ (-(q - 1)) ≤
      ((1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-(1 : ℝ))) ^ (-(q - 1)) := by
    rw [Real.rpow_neg (le_of_lt (mul_pos (div_pos hΦL_pos hcmin) (pow_pos hρ _))),
      Real.rpow_neg (le_of_lt hmean_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hmean_pos _)
      (Real.rpow_le_rpow (le_of_lt hmean_pos) hdec (le_of_lt hqm1))
  have hrhs_eq :
      ((((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))) / cmin) *
        ρ ^ (k - L)) ^ (-(q - 1)) =
      (cmin / ((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ)))) ^ (q - 1) *
        (ρ ^ (-(q - 1))) ^ (k - L) := by
    rw [Real.mul_rpow (le_of_lt (div_pos hΦL_pos hcmin)) (le_of_lt (pow_pos hρ _))]
    congr 1
    · rw [Real.rpow_neg (le_of_lt (div_pos hΦL_pos hcmin)),
        ← Real.inv_rpow (le_of_lt (div_pos hΦL_pos hcmin)), inv_div]
    · rw [← Real.rpow_natCast ρ (k - L), ← Real.rpow_mul (le_of_lt hρ),
        mul_comm ((k - L : ℕ) : ℝ) (-(q - 1)), Real.rpow_mul (le_of_lt hρ), Real.rpow_natCast]
  rw [hrhs_eq] at hrev
  exact le_trans hrev hholder

/-! ============================================================================================
    §4. `[LJ3C]` + `[LK3C]` Mandatory Brutal Falsification: Exact `m < 4` vs `m > 4`
        Uniform-Equilibrium Bifurcation & `5x + 1` / `7x + 1` Sub-`1` Uniform Feasibility
    ============================================================================================ -/

/-- General odd-`m` active odd-branch residue set on `U_m(k)`:
`Act_m(k) := {u ∈ U_m(k) : m ∣ (2u - 1) ∧ ¬ m^2 ∣ (2u - 1)}`. -/
def ActGen (m k : ℕ) : Finset ℕ :=
  (Um m k).filter (fun u => (2 * u - 1) % m = 0 ∧ (2 * u - 1) % (m * m) ≠ 0)

/-- General odd-`m` `j`-th odd-branch lift modulo `m^k` (`j ∈ {0, …, m - 1}`). -/
def oddLiftGen (m k u j : ℕ) : ℕ :=
  ((2 * u - 1) / m) % m ^ (k - 1) + j * m ^ (k - 1)

/-- General odd-`m` stationary `m^k` Krasikov–Lagarias primal feasibility predicate on `U_m(k)`. -/
def KLFeasibleGen (m k : ℕ) (γ : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ u ∈ Um m k, 0 ≤ p u) ∧
  (∑ u ∈ Um m k, p u = 1) ∧
  (∀ u ∈ Um m k, 0 ≤ p u - (2 : ℝ) ^ (-γ) * p (halfModOdd (m ^ k) u)) ∧
  (∀ u ∈ ActGen m k,
    ∑ j ∈ Finset.range m,
      (p (oddLiftGen m k u j) - (2 : ℝ) ^ (-γ) * p (halfModOdd (m ^ k) (oddLiftGen m k u j))) =
        ((m : ℝ) / 2) ^ γ * p u)

/-- General odd-`m` `L^q` flatness ratio `κ_q^{(m)}(p) := |U_m(k)|^{q - 1} ∑_{u ∈ U_m(k)} p(u)^q`. -/
noncomputable def kappaQGen (m k : ℕ) (q : ℝ) (p : ℕ → ℝ) : ℝ :=
  ((Um m k).card : ℝ) ^ (q - 1) * ∑ u ∈ Um m k, (p u) ^ q

private lemma hGen_continuous_b26 {m : ℕ} (hm : 3 ≤ m) : Continuous (hGen m) := by
  have hm2 : (0 : ℝ) < (m : ℝ) / 2 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  unfold hGen
  have h1 : Continuous (fun γ : ℝ => (2 : ℝ) ^ (-γ)) :=
    (Continuous.rpow continuous_const continuous_neg (fun _ => Or.inl (by norm_num)))
  have h2 : Continuous (fun γ : ℝ => ((m : ℝ) / 2) ^ γ / (m : ℝ)) :=
    (Continuous.rpow continuous_const continuous_id (fun _ => Or.inl (ne_of_gt hm2))).div_const _
  exact h1.add h2

private lemma hGen_unique_subone_root_b26 {m : ℕ} (hm : 5 ≤ m) :
    ∃! γ : ℝ, γ ∈ Set.Ioo (0 : ℝ) 1 ∧ hGen m γ = 1 := by
  have hm3 : 3 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsc : StrictConvexOn ℝ Set.univ (hGen m) := hGen_strictConvex_b26 hm3
  have hcont : Continuous (hGen m) := hGen_continuous_b26 hm3
  have h0 : 1 < hGen m 0 := by
    rw [hGen_at_zero_b26]
    have : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.2 hm0
    linarith
  have h1 : hGen m 1 = 1 := hGen_at_one_b26 (by omega)
  have hderiv : HasDerivAt (hGen m) ((1 / 2 : ℝ) * Real.log ((m : ℝ) / 4)) 1 :=
    hGen_deriv_at_one_b26 hm3
  have hdpos : 0 < (1 / 2 : ℝ) * Real.log ((m : ℝ) / 4) := by
    have hgt1 : (1 : ℝ) < (m : ℝ) / 4 := by
      have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact mul_pos (by norm_num) (Real.log_pos hgt1)
  -- Since h'(1) > 0, there exists c ∈ (0, 1) with h(c) < h(1) = 1!
  have hex_lt : ∃ c ∈ Set.Ioo (0 : ℝ) 1, hGen m c < 1 := by
    have htend : Filter.Tendsto (slope (hGen m) 1)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 / 2 : ℝ) * Real.log ((m : ℝ) / 4))) :=
      (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
        (nhdsWithin_mono 1 (fun x (hx : x < 1) => ne_of_lt hx))
    have hev_pos : ∀ᶠ x in nhdsWithin 1 (Set.Iio 1), 0 < slope (hGen m) 1 x :=
      htend.eventually (Ioi_mem_nhds hdpos)
    have hev_Ioo : ∀ᶠ x in nhdsWithin 1 (Set.Iio 1), x ∈ Set.Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
    have hne : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := nhdsLT_neBot 1
    obtain ⟨c, hc_pos, hc_Ioo⟩ := (hev_pos.and hev_Ioo).exists
    refine ⟨c, hc_Ioo, ?_⟩
    rw [slope_def_field, h1] at hc_pos
    have hc1 : c - 1 < 0 := by linarith [hc_Ioo.2]
    have hnum : hGen m c - 1 < 0 := by
      by_contra hge
      have hge' : 0 ≤ hGen m c - 1 := not_lt.1 hge
      have hle0 : (hGen m c - 1) / (c - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge' (le_of_lt hc1)
      linarith
    linarith
  obtain ⟨c, hc_Ioo, hc_lt⟩ := hex_lt
  -- Apply Intermediate Value Theorem on [0, c] (since h(c) < 1 < h(0))!
  have hmem : (1 : ℝ) ∈ Set.Icc (hGen m c) (hGen m 0) := ⟨le_of_lt hc_lt, le_of_lt h0⟩
  obtain ⟨γ, hγ_Icc, hγ_eq⟩ := intermediate_value_Icc' (le_of_lt hc_Ioo.1) hcont.continuousOn hmem
  have hγ_Ioo : γ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, lt_of_le_of_lt hγ_Icc.2 hc_Ioo.2⟩
    by_contra hle0
    have hγ0 : γ = 0 := le_antisymm (not_lt.1 hle0) hγ_Icc.1
    rw [hγ0] at hγ_eq
    linarith
  refine ⟨γ, ⟨hγ_Ioo, hγ_eq⟩, ?_⟩
  -- Uniqueness by strict convexity: three distinct points γ, γ', 1 cannot all satisfy h = 1!
  rintro γ' ⟨hγ'_Ioo, hγ'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- γ' < γ < 1: write γ = (1 - t) * γ' + t * 1
    let t : ℝ := (γ - γ') / (1 - γ')
    have ht0 : 0 < t := div_pos (by linarith) (by linarith [hγ'_Ioo.2])
    have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith [hγ'_Ioo.2])]; linarith [hγ_Ioo.2]
    have hcomb : (1 - t) * γ' + t * 1 = γ := by
      dsimp only [t]; field_simp [show (1 : ℝ) - γ' ≠ 0 by linarith [hγ'_Ioo.2]]; ring
    have hsc' := hsc.2 (Set.mem_univ γ') (Set.mem_univ 1) (by linarith [hγ'_Ioo.2])
      (show 0 < 1 - t by linarith) ht0 (by ring)
    simp only [smul_eq_mul] at hsc'
    rw [hcomb, hγ_eq, hγ'_eq, h1] at hsc'
    linarith
  · -- γ < γ' < 1: write γ' = (1 - t) * γ + t * 1
    let t : ℝ := (γ' - γ) / (1 - γ)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith [hγ_Ioo.2])
    have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith [hγ_Ioo.2])]; linarith [hγ'_Ioo.2]
    have hcomb : (1 - t) * γ + t * 1 = γ' := by
      dsimp only [t]; field_simp [show (1 : ℝ) - γ ≠ 0 by linarith [hγ_Ioo.2]]; ring
    have hsc' := hsc.2 (Set.mem_univ γ) (Set.mem_univ 1) (by linarith [hγ_Ioo.2])
      (show 0 < 1 - t by linarith) ht0 (by ring)
    simp only [smul_eq_mul] at hsc'
    rw [hcomb, hγ_eq, hγ'_eq, h1] at hsc'
    linarith

private lemma hGen_sign_around_root_b26 {m : ℕ} (hm : 3 ≤ m) {γu : ℝ}
    (hγu0 : 0 < γu) (hγu1 : γu < 1) (hγu_eq : hGen m γu = 1) :
    (∀ γ, γ < γu → 1 < hGen m γ) ∧
    (∀ γ, γu < γ → γ < 1 → hGen m γ < 1) := by
  have hsc : StrictConvexOn ℝ Set.univ (hGen m) := hGen_strictConvex_b26 hm
  have h1 : hGen m 1 = 1 := hGen_at_one_b26 (by omega)
  constructor
  · intro γ hlt
    let t : ℝ := (γu - γ) / (1 - γ)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
    have hcomb : (1 - t) * γ + t * 1 = γu := by
      dsimp only [t]; field_simp [show (1 : ℝ) - γ ≠ 0 by linarith]; ring
    have hsc' := hsc.2 (Set.mem_univ γ) (Set.mem_univ 1) (by linarith)
      (show 0 < 1 - t by linarith) ht0 (by ring)
    simp only [smul_eq_mul] at hsc'
    rw [hcomb, hγu_eq, h1] at hsc'
    nlinarith
  · intro γ hgt hlt
    let t : ℝ := (γ - γu) / (1 - γu)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
    have hcomb : (1 - t) * γu + t * 1 = γ := by
      dsimp only [t]; field_simp [show (1 : ℝ) - γu ≠ 0 by linarith]; ring
    have hsc' := hsc.2 (Set.mem_univ γu) (Set.mem_univ 1) (by linarith)
      (show 0 < 1 - t by linarith) ht0 (by ring)
    simp only [smul_eq_mul] at hsc'
    rw [hcomb, hγu_eq, h1] at hsc'
    linarith

private lemma uniform_feasible_at_hGen_one_b26 {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hbal : hGen m γ = 1) :
    let p_unif : ℕ → ℝ := fun _ => (1 : ℝ) / ((Um m k).card : ℝ)
    KLFeasibleGen m k γ p_unif ∧ (∀ q : ℝ, 1 < q → kappaQGen m k q p_unif = 1) := by
  dsimp only
  have hcard : (Um m k).card = (m - 1) * m ^ (k - 1) := card_Um_b26 (by omega) (by omega)
  have hcard_pos : 0 < (Um m k).card := by
    rw [hcard]
    have h1 : 0 < m - 1 := by omega
    have h2 : 0 < m ^ (k - 1) := by positivity
    exact Nat.mul_pos h1 h2
  have hcardR_pos : (0 : ℝ) < ((Um m k).card : ℝ) := by exact_mod_cast hcard_pos
  have hcardR_ne : ((Um m k).card : ℝ) ≠ 0 := ne_of_gt hcardR_pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2le1 : (2 : ℝ) ^ (-γ) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hγ0)
  have hm_eq : (m : ℝ) * (1 - (2 : ℝ) ^ (-γ)) = ((m : ℝ) / 2) ^ γ := by
    unfold hGen at hbal
    field_simp [ne_of_gt hm0] at hbal ⊢
    linarith
  refine ⟨⟨fun _ _ => by positivity, ?_, ?_, ?_⟩, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul, hcardR_ne]
  · intro _ _
    have hnn : (0 : ℝ) ≤ 1 / ((Um m k).card : ℝ) := by positivity
    nlinarith
  · intro _ _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (m : ℝ) * (1 / ((Um m k).card : ℝ) - (2 : ℝ) ^ (-γ) * (1 / ((Um m k).card : ℝ)))
        = ((m : ℝ) * (1 - (2 : ℝ) ^ (-γ))) * (1 / ((Um m k).card : ℝ)) := by ring
      _ = ((m : ℝ) / 2) ^ γ * (1 / ((Um m k).card : ℝ)) := by rw [hm_eq]
  · intro q _
    unfold kappaQGen
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [one_div, Real.inv_rpow (le_of_lt hcardR_pos)]
    have hsplit : ((Um m k).card : ℝ) ^ q = ((Um m k).card : ℝ) ^ (q - 1) * ((Um m k).card : ℝ) := by
      rw [← Real.rpow_add_one (ne_of_gt hcardR_pos), sub_add_cancel]
    have hpow_ne : ((Um m k).card : ℝ) ^ (q - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hcardR_pos _)
    rw [hsplit]
    field_simp [hcardR_ne, hpow_ne]

private lemma hGen_5_brackets_b26 :
    1 < hGen 5 (1 / 2) ∧ hGen 5 (2 / 3) < 1 := by
  constructor
  · -- hGen 5 (1/2) = 1/√2 + √(5/2)/5 = (5 + √5) / (5√2) > 1 ⇔ 5 + √5 > 5√2 ⇔ 30 + 10√5 > 50 ⇔ √5 > 2!
    unfold hGen
    push_cast
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    have h52 : ((5 : ℝ) / 2) ^ (1 / 2 : ℝ) = Real.sqrt 5 / Real.sqrt 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
    rw [h2, h52]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs5 : (2 : ℝ) < Real.sqrt 5 := by
      have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) < 5)
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hlt_sq : (5 * Real.sqrt 2) ^ 2 < (5 + Real.sqrt 5) ^ 2 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : 5 * Real.sqrt 2 < 5 + Real.sqrt 5 := by
      nlinarith [sq_nonneg (5 + Real.sqrt 5 - 5 * Real.sqrt 2),
        Real.sqrt_nonneg 5, Real.sqrt_nonneg 2]
    have hrw : (Real.sqrt 2)⁻¹ + Real.sqrt 5 / Real.sqrt 2 / 5 =
        (5 + Real.sqrt 5) / (5 * Real.sqrt 2) := by
      field_simp [ne_of_gt hs2]
    rw [hrw, one_lt_div (by positivity)]
    exact hlt
  · -- hGen 5 (2/3) = 2^{-2/3} + (5/2)^{2/3}/5 < 1 ⇔ 1 + 5^{-1/3} < 2^{2/3} via separator 117/200!
    unfold hGen
    push_cast
    have h2p : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h5m : (5 : ℝ) ^ (-(1 : ℝ) / 3) < (117 : ℝ) / 200 := by
      have hcube : ((5 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) < ((117 : ℝ) / 200) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((5 : ℝ) ^ (-(1 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
        have hexp : (-(1 : ℝ) / 3) * (3 : ℕ) = -(1 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg_one]
        norm_num
      by_contra hge
      have hge' : (117 : ℝ) / 200 ≤ (5 : ℝ) ^ (-(1 : ℝ) / 3) := not_lt.1 hge
      have := pow_le_pow_left₀ (by norm_num) hge' 3
      linarith
    have h2l : (317 : ℝ) / 200 < (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      have hcube : ((317 : ℝ) / 200) ^ (3 : ℕ) < ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        norm_num
      by_contra hle
      have hle' : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (317 : ℝ) / 200 := not_lt.1 hle
      have := pow_le_pow_left₀ (le_of_lt h2p) hle' 3
      linarith
    have hmul : (2 : ℝ) ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ (-((2 : ℝ) / 3)) +
        ((5 : ℝ) / 2) ^ ((2 : ℝ) / 3) / 5) = 1 + (5 : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h1 : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-((2 : ℝ) / 3)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) * (((5 : ℝ) / 2) ^ ((2 : ℝ) / 3) / 5) =
          (5 : ℝ) ^ (-(1 : ℝ) / 3) := by
        have hdiv : ((5 : ℝ) / 2) ^ ((2 : ℝ) / 3) = (5 : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.div_rpow (by norm_num) (by norm_num) _
        have h5eq : (5 : ℝ) ^ ((2 : ℝ) / 3) / 5 = (5 : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (5 : ℝ),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 5)]
          congr 1; norm_num
        calc (2 : ℝ) ^ ((2 : ℝ) / 3) * (((5 : ℝ) / 2) ^ ((2 : ℝ) / 3) / 5)
            = (2 : ℝ) ^ ((2 : ℝ) / 3) * ((5 : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((2 : ℝ) / 3) / 5) := by
                rw [hdiv]
          _ = (5 : ℝ) ^ ((2 : ℝ) / 3) / 5 := by field_simp [ne_of_gt h2p]
          _ = (5 : ℝ) ^ (-(1 : ℝ) / 3) := h5eq
      rw [mul_add, h1, h2]
    nlinarith

private lemma hGen_7_brackets_b26 :
    1 < hGen 7 (1 / 3) ∧ hGen 7 (1 / 2) < 1 := by
  constructor
  · -- hGen 7 (1/3) > 1 ⇔ 1 + 7^{-2/3} > 2^{1/3} via separator 27/100!
    unfold hGen
    push_cast
    have h2p : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h7m : (27 : ℝ) / 100 < (7 : ℝ) ^ (-(2 : ℝ) / 3) := by
      have hcube : ((27 : ℝ) / 100) ^ (3 : ℕ) < ((7 : ℝ) ^ (-(2 : ℝ) / 3)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((7 : ℝ) ^ (-(2 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7)]
        have hexp : (-(2 : ℝ) / 3) * (3 : ℕ) = -(2 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 7),
          show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      by_contra hle
      have hle' : (7 : ℝ) ^ (-(2 : ℝ) / 3) ≤ (27 : ℝ) / 100 := not_lt.1 hle
      have := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle' 3
      linarith
    have h2u : (2 : ℝ) ^ ((1 : ℝ) / 3) < (127 : ℝ) / 100 := by
      have hcube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) < ((127 : ℝ) / 100) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : ((1 : ℝ) / 3) * (3 : ℕ) = (1 : ℝ) := by norm_num
        rw [hexp, Real.rpow_one]
        norm_num
      by_contra hge
      have hge' : (127 : ℝ) / 100 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := not_lt.1 hge
      have := pow_le_pow_left₀ (by norm_num) hge' 3
      linarith
    have hmul : (2 : ℝ) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ (-((1 : ℝ) / 3)) +
        ((7 : ℝ) / 2) ^ ((1 : ℝ) / 3) / 7) = 1 + (7 : ℝ) ^ (-(2 : ℝ) / 3) := by
      have h1 : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ (-((1 : ℝ) / 3)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) * (((7 : ℝ) / 2) ^ ((1 : ℝ) / 3) / 7) =
          (7 : ℝ) ^ (-(2 : ℝ) / 3) := by
        have hdiv : ((7 : ℝ) / 2) ^ ((1 : ℝ) / 3) = (7 : ℝ) ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.div_rpow (by norm_num) (by norm_num) _
        have h7eq : (7 : ℝ) ^ ((1 : ℝ) / 3) / 7 = (7 : ℝ) ^ (-(2 : ℝ) / 3) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (7 : ℝ),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 7)]
          congr 1; norm_num
        calc (2 : ℝ) ^ ((1 : ℝ) / 3) * (((7 : ℝ) / 2) ^ ((1 : ℝ) / 3) / 7)
            = (2 : ℝ) ^ ((1 : ℝ) / 3) * ((7 : ℝ) ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((1 : ℝ) / 3) / 7) := by
                rw [hdiv]
          _ = (7 : ℝ) ^ ((1 : ℝ) / 3) / 7 := by field_simp [ne_of_gt h2p]
          _ = (7 : ℝ) ^ (-(2 : ℝ) / 3) := h7eq
      rw [mul_add, h1, h2]
    nlinarith
  · -- hGen 7 (1/2) = (7 + √7)/(7√2) < 1 ⇔ (7 + √7)^2 < 98 ⇔ √7 < 3 ⇔ 7 < 9!
    unfold hGen
    push_cast
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    have h72 : ((7 : ℝ) / 2) ^ (1 / 2 : ℝ) = Real.sqrt 7 / Real.sqrt 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
    rw [h2, h72]
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hs7 : Real.sqrt 7 < 3 := by
      have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) < 9)
      rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hlt_sq : (7 + Real.sqrt 7) ^ 2 < (7 * Real.sqrt 2) ^ 2 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : 7 + Real.sqrt 7 < 7 * Real.sqrt 2 := by
      nlinarith [sq_nonneg (7 * Real.sqrt 2 - (7 + Real.sqrt 7)),
        Real.sqrt_nonneg 7, Real.sqrt_nonneg 2]
    have hrw : (Real.sqrt 2)⁻¹ + Real.sqrt 7 / Real.sqrt 2 / 7 =
        (7 + Real.sqrt 7) / (7 * Real.sqrt 2) := by
      field_simp [ne_of_gt hs2]
    rw [hrw, div_lt_one (by positivity)]
    exact hlt

/-- **Theorem 5 (`[LJ3C]` + `[LK3C]` — Mandatory Brutal Falsification: Exact `m < 4` vs `m > 4`
Uniform-Equilibrium Bifurcation & `5x + 1` / `7x + 1` Sub-`1` Uniform Feasibility)**:
1. **Exact strict convexity & derivative at `γ = 1`**: for ALL `m ≥ 3`, `h_m(0) = 1 + 1 / m`,
   `h_m(1) = 1`, `StrictConvexOn ℝ univ (hGen m)`, and `HasDerivAt (hGen m) ((1/2) ln(m/4)) 1`.
2. **Uniqueness of `m = 3` (`3x + 1`)**: for `m = 3`, `h_3(γ) > 1` on ALL of `(0, 1)` (NO sub-`1`
   uniform equilibrium exists!); whereas for EVERY odd `m ≥ 5`, there exists a UNIQUE sub-`1`
   uniform equilibrium `γ_unif ∈ (0, 1)` (`h_m(γ_unif) = 1`), with `h_m(γ) > 1` for `γ < γ_unif`
   and `h_m(γ) < 1` for `γ ∈ (γ_unif, 1)`.
3. **Exact Sub-`1` Uniform Feasibility (`5x + 1`, `7x + 1`, all odd `m ≥ 5`)**: at `γ_unif`, the
   EXACT UNIFORM distribution `p_unif(u) := 1 / |U_m(k)|` (`κ_q^{(m)}(p_unif) == 1` for ALL `q > 1`!)
   is `m^k`-feasible (`KLFeasibleGen m k γ_unif p_unif`) for EVERY `k ≥ 2`!
4. **Explicit Elementary Brackets**: `γ_5 ∈ (1 / 2, 2 / 3)` (`5x + 1`) and `γ_7 ∈ (1 / 3, 1 / 2)`
   (`7x + 1`). -/
theorem exact_m_lt_4_vs_m_gt_4_uniform_equilibrium_bifurcation :
    (∀ m : ℕ, 3 ≤ m →
      hGen m 0 = 1 + 1 / (m : ℝ) ∧
      hGen m 1 = 1 ∧
      StrictConvexOn ℝ Set.univ (hGen m) ∧
      HasDerivAt (hGen m) ((1 / 2 : ℝ) * Real.log ((m : ℝ) / 4)) 1) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1 → 1 < h3 γ) ∧
    (∀ m : ℕ, 5 ≤ m →
      ∃! γu : ℝ, γu ∈ Set.Ioo (0 : ℝ) 1 ∧ hGen m γu = 1) ∧
    (∀ m : ℕ, 5 ≤ m → ∀ γu : ℝ, γu ∈ Set.Ioo (0 : ℝ) 1 → hGen m γu = 1 →
      (∀ γ, γ < γu → 1 < hGen m γ) ∧
      (∀ γ, γu < γ → γ < 1 → hGen m γ < 1) ∧
      (∀ k : ℕ, 2 ≤ k →
        let p_unif : ℕ → ℝ := fun _ => (1 : ℝ) / ((Um m k).card : ℝ)
        KLFeasibleGen m k γu p_unif ∧ (∀ q : ℝ, 1 < q → kappaQGen m k q p_unif = 1))) ∧
    ((∃! γ5 : ℝ, γ5 ∈ Set.Ioo ((1 : ℝ) / 2) ((2 : ℝ) / 3) ∧ hGen 5 γ5 = 1) ∧
      (∃! γ7 : ℝ, γ7 ∈ Set.Ioo ((1 : ℝ) / 3) ((1 : ℝ) / 2) ∧ hGen 7 γ7 = 1)) := by
  refine ⟨fun m hm => ⟨hGen_at_zero_b26, hGen_at_one_b26 (by omega),
      hGen_strictConvex_b26 hm, hGen_deriv_at_one_b26 hm⟩,
    fun γ _ h1 => h3_gt_one_on_Ioo_b26 h1,
    fun m hm => hGen_unique_subone_root_b26 hm,
    fun m hm γu hγu heq => ?_,
    ?_, ?_⟩
  · have hsign := hGen_sign_around_root_b26 (by omega : 3 ≤ m) hγu.1 hγu.2 heq
    exact ⟨hsign.1, hsign.2, fun k hk => uniform_feasible_at_hGen_one_b26 (by omega) hk (le_of_lt hγu.1) heq⟩
  · -- Unique root γ_5 ∈ (1/2, 2/3)
    obtain ⟨γ5, ⟨h5Ioo, h5eq⟩, h5uniq⟩ := hGen_unique_subone_root_b26 (m := 5) (by omega)
    have h5sign := hGen_sign_around_root_b26 (m := 5) (by omega) h5Ioo.1 h5Ioo.2 h5eq
    have hbr5 := hGen_5_brackets_b26
    have h5gt : (1 : ℝ) / 2 < γ5 := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.1 hle) with rfl | hlt
      · linarith
      · have := h5sign.2 (1 / 2) hlt (by norm_num); linarith
    have h5lt : γ5 < (2 : ℝ) / 3 := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.1 hge) with rfl | hlt
      · linarith
      · have := h5sign.1 (2 / 3) hlt; linarith
    refine ⟨γ5, ⟨⟨h5gt, h5lt⟩, h5eq⟩, fun y ⟨hyIoo, hyeq⟩ =>
      h5uniq y ⟨⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩, hyeq⟩⟩
  · -- Unique root γ_7 ∈ (1/3, 1/2)
    obtain ⟨γ7, ⟨h7Ioo, h7eq⟩, h7uniq⟩ := hGen_unique_subone_root_b26 (m := 7) (by omega)
    have h7sign := hGen_sign_around_root_b26 (m := 7) (by omega) h7Ioo.1 h7Ioo.2 h7eq
    have hbr7 := hGen_7_brackets_b26
    have h7gt : (1 : ℝ) / 3 < γ7 := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.1 hle) with rfl | hlt
      · linarith
      · have := h7sign.2 (1 / 3) hlt (by norm_num); linarith
    have h7lt : γ7 < (1 : ℝ) / 2 := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.1 hge) with rfl | hlt
      · linarith
      · have := h7sign.1 (1 / 2) hlt; linarith
    refine ⟨γ7, ⟨⟨h7gt, h7lt⟩, h7eq⟩, fun y ⟨hyIoo, hyeq⟩ =>
      h7uniq y ⟨⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩, hyeq⟩⟩

/-! ============================================================================================
    §5. Capstone Master Theorem — Batch 26 Unified Pillar 3 Pure-Theory Suite
    ============================================================================================ -/

/-- **Capstone Master Theorem (Batch 26 — `[LH3]` + `[LI3]` + `[LJ3]` + `[LK3]` + `[LL3A]`)**:
Unifies all six headline pure-theory theorems of Phase 25 Pillar 3 Batch 26:
1. **Formal Barrier #32 (`[LH3]`)**: Grand Universal Krasikov–Lagarias Collapse on
   `mod (2^b · 3^k · M)` × `#odd mod L` (`gcd(M, 6) = 1`, `L ≥ 1`, all `d ≥ 0`).
2. **Formal Barrier #34 (`[LI3]`)**: Exact `F(x)` backward-tree linearization, universal
   `2^{L - 1} < F(x) ≤ 2^L` sandwich, and unconditional deterministic `π_F(2^M) ≤ 6 · (2^M)^{7/10}`
   ceiling (`0.70 < 0.84` KL).
3. **Formal Barrier #36 (`[LJ3A]`)**: Universal nonlinear / `L^p` / Cauchy–Schwarz fixed-`3^k` KL
   collapse via exact power-law solutions `F_v(x) = p_v · x^γ`.
4. **ZERO-SOLVER Analytic Exponential Wall-1 `⇒` Wall-2 `L^2` / `L^q` Bridge (`[LJ3B]` + `[LK3A/B]`)**:
   exact `⟨T_γ^{k - 1} 1, p⟩ = 1` vs `E[T_γ^{k - 1} 1] = h_3(γ)^{k - 1}`, exact `mod 9` CS gap `> 1`,
   general dual CS certificates, `3`-line `3`-term Hölder `L^q` bridge, exact `q_2(γ) < 1 ↔ γ ∈ (1/2, 1)`
   criticality, and exact second-moment recurrence for `E[g_k^2]`.
5. **The `6`-Line Pure-Rational Harmonic-Mean Contraction Theorem (`[LL3A]`)**:
   ANY finite `L`-level positive certificate `(c, θ)` with contraction factor `ρ > 0` implies
   EXPONENTIAL negative-moment decay `E[g_k^{-1}] ≤ (Φ_L / c_min) · ρ^{k - L}` AND unconditional
   all-`k`, all-`q > 1` exponential `L^q` blowup
   `κ_q(p) ≥ (c_min / Φ_L)^{q - 1} · (ρ^{-(q - 1)})^{k - L}` (`∀ k ≥ L, ∀ q > 1`).
6. **Mandatory Brutal Falsification (`[LJ3C]` + `[LK3C]`)**: Exact `m < 4` vs `m > 4`
   uniform-equilibrium bifurcation proving `3x + 1` is UNIQUE among all odd `m ≥ 3` while EVERY
   odd `m ≥ 5` (`5x + 1` at `γ_5 ∈ (1/2, 2/3)`, `7x + 1` at `γ_7 ∈ (1/3, 1/2)`) admits an exact
   sub-`1` uniform feasible solution with `κ_q = 1`. -/
theorem universal_grand_krasikov_collapse_nonlinear_barrier_and_analytic_wall1_to_wall2_lq_bridge_master :
    (∀ (b k M L d : ℕ) [NeZero M] [NeZero L],
      1 ≤ k → Nat.Coprime M 6 → ∀ {w2 w32 lam : ℝ}, 0 ≤ w2 → 0 ≤ w32 →
      ((∃ c : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L → ℝ,
          (∀ u ∈ U3 k, ∀ x v l, 0 < c (u, x, v, l)) ∧
          (∀ u ∈ U3 k, ∀ x v l, lam * c (u, x, v, l) ≤ (klOp3BML b k M L w2 w32)^[d] c (u, x, v, l))) ↔
        (∃ C : ℕ → ℝ,
          (∀ u ∈ U3 k, 0 < C u) ∧
          (∀ u ∈ U3 k, lam * C u ≤ (klOp3 k w2 w32)^[d] C u))) ∧
      ((∃ c : ℕ × ZMod (2 ^ b) × ZMod M × ZMod L → ℝ,
          (∀ u ∈ U3 k, ∀ x v l, 0 < c (u, x, v, l)) ∧
          (∀ u ∈ U3 k, ∀ x v l, (klOp3BML b k M L w2 w32)^[d] c (u, x, v, l) ≤ lam * c (u, x, v, l))) ↔
        (∃ C : ℕ → ℝ,
          (∀ u ∈ U3 k, 0 < C u) ∧
          (∀ u ∈ U3 k, (klOp3 k w2 w32)^[d] C u ≤ lam * C u)))) ∧
    (∀ M : ℕ,
      let Fset := (Finset.range (M + 1)).biUnion depthShell
      (∀ x L, 1 ≤ x → ReachesOneIn x L → collatzF x L ≤ (2 : ℤ) ^ M → x ∈ Fset) ∧
      ((Fset.card : ℝ) ≤ 6 * ((2 : ℝ) ^ M) ^ ((7 : ℝ) / 10))) ∧
    (∀ (k : ℕ) (γ : ℝ) (p : ℕ → ℝ), 2 ≤ k → KLFeasible3 k γ p →
      ∀ x : ℝ, 0 < x →
        let F : ℕ → ℝ → ℝ := fun v y => p v * y ^ γ
        (∑ v ∈ U3 k, F v x = x ^ γ) ∧
        (∀ v ∈ U3 k, 0 ≤ F v x - F (half3 k v) (x / 2)) ∧
        (∀ u ∈ Act3 k,
          ∑ j ∈ Finset.range 3,
            (F (oddLift3 k u j) x - F (half3 k (oddLift3 k u j)) (x / 2)) =
              F u ((3 / 2 : ℝ) * x))) ∧
    ((∀ (k : ℕ) (γ q s : ℝ) (p : ℕ → ℝ), 2 ≤ k → 1 < q → 0 < s → KLFeasible3 k γ p →
        (((1 : ℝ) / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s)) ^ (-(q - 1)) ≤
          kappaQ k q p) ∧
      (∀ (k : ℕ) (γ : ℝ) (p : ℕ → ℝ), 2 ≤ k → 0 < γ → γ < 1 → KLFeasible3 k γ p →
        1 < 1 + (9 / 2 : ℝ) * ((1 / 3 : ℝ) - (((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ))) ^ 2 ∧
        1 + (9 / 2 : ℝ) * ((1 / 3 : ℝ) - (((2 : ℝ) / 3) ^ γ - (3 : ℝ) ^ (-γ))) ^ 2 ≤ kappa2 k p) ∧
      (∀ γ : ℝ, q2 γ < 1 ↔ (1 / 2 : ℝ) < γ ∧ γ < 1) ∧
      (∀ {L : ℕ}, 2 ≤ L → ∀ (γ ρ cmin : ℝ), 0 < ρ → 0 < cmin →
        ∀ {c θ : ℕ → ℝ},
          (∀ v ∈ U3 L, cmin ≤ c v) →
          (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → θ u = 1) →
          (∀ v ∈ U3 L,
            c (half3 L v) * (θ (half3 L v)) ^ 2 * (2 : ℝ) ^ γ +
              (1 / 3 : ℝ) * c (parentAct3 L v) * (1 - θ (parentAct3 L v)) ^ 2 * ((2 : ℝ) / 3) ^ γ ≤
              ρ * c v) →
          let ΦL := (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-(1 : ℝ))
          0 < ΦL ∧
          ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            (cmin / ΦL) ^ (q - 1) * (ρ ^ (-(q - 1))) ^ (k - L) ≤ kappaQ k q p)) ∧
    ((∀ γ : ℝ, 0 < γ → γ < 1 → 1 < h3 γ) ∧
      (∀ m : ℕ, 5 ≤ m → ∃ γu ∈ Set.Ioo (0 : ℝ) 1,
        hGen m γu = 1 ∧
        ∀ k : ℕ, 2 ≤ k →
          let p_unif : ℕ → ℝ := fun _ => (1 : ℝ) / ((Um m k).card : ℝ)
          KLFeasibleGen m k γu p_unif ∧ (∀ q : ℝ, 1 < q → kappaQGen m k q p_unif = 1)) ∧
      (∃! γ5 : ℝ, γ5 ∈ Set.Ioo ((1 : ℝ) / 2) ((2 : ℝ) / 3) ∧ hGen 5 γ5 = 1) ∧
      (∃! γ7 : ℝ, γ7 ∈ Set.Ioo ((1 : ℝ) / 3) ((1 : ℝ) / 2) ∧ hGen 7 γ7 = 1)) := by
  have hB34 := formal_barrier34_F_tree_distortion_and_deterministic_ceiling
  have hB36 := formal_barrier36_nonlinear_fixed_3k_collapse
  have hBridge := zero_solver_analytic_wall1_to_wall2_lq_bridge
  have hBif := exact_m_lt_4_vs_m_gt_4_uniform_equilibrium_bifurcation
  refine ⟨?_, hB34.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro b k M L d _ _ hk hcop w2 w32 lam hw2 hw32
    have hB32 := grand_universal_krasikov_lagarias_collapse_barrier32 b k M L d hk hcop
      (lam := lam) hw2 hw32
    exact ⟨hB32.2.2.2.1, hB32.2.2.2.2.1⟩
  · intro k γ p hk hp x hx
    have h := hB36.1 k γ p hk hp x hx
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  · refine ⟨hBridge.2.2.2.2.2.2.1,
      fun k γ p hk h0 h1 hp => ⟨(hBridge.2.2.2.2.1 k γ p hk h0 h1 hp).2.1,
        (hBridge.2.2.2.2.1 k γ p hk h0 h1 hp).2.2⟩,
      hBridge.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    intro L hL γ ρ cmin hρ hcmin c θ hclb hθout hcert
    have hH := harmonic_mean_contraction_all_k_lq_bridge hL γ ρ cmin hρ hcmin hclb hθout hcert
    exact ⟨hH.1, hH.2.2⟩
  · refine ⟨hBif.2.1, ?_, hBif.2.2.2.2.1, hBif.2.2.2.2.2⟩
    intro m hm
    obtain ⟨γu, ⟨hIoo, heq⟩, _⟩ := hBif.2.2.1 m hm
    exact ⟨γu, hIoo, heq, (hBif.2.2.2.1 m hm γu hIoo heq).2.2⟩

end UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge

end
