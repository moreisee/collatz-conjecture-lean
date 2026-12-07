module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Collatz.GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
public import Collatz.ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
public import Collatz.UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
public import Collatz.UniversalAllQPhaseLawWaveletL2HilbertSchmidtSupercontractionAndKLDobrushinBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Formal Barrier `#49` (Foster–Lyapunov Obstruction), Bretagnolle–Huber Overlap, Exact Rank-`1` Perfect Sampler, Triangular `π_z`-Wavelet Annihilation, & Zero-Lyapunov Entropy-to-Global-Descent Bridge

This module is **100% pure theory with ZERO finite tables**, building directly on spliced
Stages 594, 599, 610, 618, 624, and 634 to formalize Pillar 3 breakthroughs `[MB3]`, `[MC3]`,
`[MD3]`, `[ME3]`, and `[MF3]` (the Phase 25 Pillar 3 Crown Jewel!):

1. **`§1` (`[MC3]` — Universal Finite-State Bretagnolle–Huber Overlap Inequalities)**:
   - For ANY finite set `S : Finset ι` and ANY probability distributions `P, Q` on `S` (`Q > 0`):
     * `∑ i ∈ S, min (P i) (Q i) = 1 - finTV S P Q` and `∑ i ∈ S, max (P i) (Q i) = 1 + finTV S P Q`;
     * **Exact Quadratic Bretagnolle–Huber**: `Real.exp (-finKL S P Q) ≤ 1 - (finTV S P Q) ^ 2`;
     * **Sharp Linear Bretagnolle–Huber Overlap** (NO `2 / e` penalty):
       `(1 / 2 : ℝ) * Real.exp (-finKL S P Q) ≤ 1 - finTV S P Q`.

2. **`§2` (`[MB3]` — Formal Barrier `#49`: Exact `3`-Line Telescoping Corridor Identity & Unconditional `1`-Step Foster–Lyapunov Obstruction on `M_{z, L}`)**:
   - Proves the exact `3`-line telescoping identity (`∀ L ≥ 2, ∀ γ : ℝ, ∀ u ∈ U3 L, ∀ t : ℕ`):
     `∏ r ∈ Finset.range t, pDblT γ L ((dbl3 L)^[r] u) = p_0 ^ t * perronZ γ L ((dbl3 L)^[t] u) / perronZ γ L u`,
     and the exact `-1` corridor transition lower bound along `u_t = (half3 L)^[t] (3 ^ L - 1)`:
     `fullMZ γ L V u_t ≥ (1 - p_0) * (p_0 ^ t * perronZ γ L (3 ^ L - 1) / perronZ γ L u_t) * V (3 ^ L - 1)`.
   - Proves exact exponential growth `perronZ γ L (3 ^ L - 1) ≥ ((3 / 2) ^ γ / h3 γ) ^ (L - 1) * perronZ γ 1 2`
     (diverging exponentially whenever `3 ^ γ > 3 / 2`).
   - **Unconditional Barrier `#49A`**: kills 100% of ALL unbounded `v_3(u + 1)`-potentials
     `V_L(u) = f (v3PlusOneCap L u)` (including `c ^ v_3` for EVERY `c > 1`) for ALL `γ, λ, b : ℝ`
     via the 4-line inactive witness `u_1 = (3 ^ L - 1) / 2`.
   - **Unconditional Barrier `#49B`**: proves `perronZ γ L ((half3 L)^[5] (3 ^ L - 1)) ≤ p_0 ^ 4 * (1 + p_0) * perronZ γ L (3 ^ L - 1)`
     for ALL `L ≥ 3, γ : ℝ`, killing 100% of ALL `V_L(u) = (perronZ γ L u) ^ β` (`β ≥ 1`) for EVERY
     `λ ≤ 1, b : ℝ` whenever `3 ^ γ > 3 / 2` and `1 - p_0 > p_0 ^ 3 * (1 + p_0) ^ 2` (in particular
     for ALL `γ ∈ [4 / 5, 1]`).
   - **General Barrier `#49C`**: kills EVERY monotone unbounded `V_L = f (perronZ γ L u)` (including
     `z_L ^ β` for ALL `β > 0` and `log (1 + z_L)`) under bounded corridor weights for ALL `λ ≥ 0, b : ℝ`.

3. **`§3` (`[MC3]` + `[MD3]` — Exact Cylinder-Shift Intertwining, `6`-Line Triangular `π_z`-Wavelet Annihilation, & `4`-Line Exact Rank-`1` Perfect Sampler `M_{z, L}^L = 1 · π_z^T`)**:
   - Proves `fullMZKer γ L` is row-stochastic on `U3 L`, preserves `piZ γ L`, contracts `linfU3 L`,
     and satisfies the exact `m = 0 → 1` and `m → m + 1` cylinder-shift intertwining laws for `fullR0`.
   - Proves the **`6`-Line Exact Triangular `π_z`-Wavelet Annihilation Theorem (`∀ L ≥ 2, ∀ γ : ℝ, ∀ f`)**:
     * `((fullMZ γ L)^[L - m] (waveletZ γ L m f)) u = 0` (`∀ 0 ≤ m ≤ L - 1, ∀ u ∈ U3 L`);
     * `((fullMZ γ L)^[j] f) u = ((fullMZ γ L)^[j] (cylProjZ γ L (L - j) f)) u` (`∀ 0 ≤ j ≤ L, ∀ u ∈ U3 L`).
   - Proves the **`4`-Line Exact Rank-`1` Perfect Sampler**:
     `((fullMZ γ L)^[L] f) u = ∑ w ∈ U3 L, piZ γ L w * f w`, `markovPow (U3 L) (fullMZKer γ L) L u w = piZ γ L w`,
     and `dobrushinTV (U3 L) (markovPow (U3 L) (fullMZKer γ L) L) = 0`.

4. **`§4` (`[MC3]` + `[MD3]` + `[ME3]` + `[MF3]` — Exact Stationary Path-KL Identity, `Δ_0^{(z)}(kl_path) = 0`,
   Unconditional `kl_path ≤ log (11 / 2)` Harnack Ceiling, `3`-Line Zero-Lyapunov `S_max` Escape Bounds,
   `10`-Line Unconditional Log-Sum Proof of `S_max(L) ≤ (L / p) D_L(γ) + (9 / 2) (H(z_L) - H(z_1))`,
   Bretagnolle–Huber Overlap on `M_{B, L}^L`, & PURE-ENTROPY `H(z_L) = O(1)` Global Descent Knockout Bridge!)**:
   - Proves `E_{π_z}[klPathFull] = (1 / (1 - p_0)) * E_{π_z}[klStepTB] ≤ (9 / 2) * fwdKL γ L`,
     exact vanishing `cylProjZ γ L 1 (klPathFull γ L) u = E`, `waveletZ γ L 0 (klPathFull γ L) u = 0`,
     and `((fullMZ γ L)^[L - 1] (klPathFull γ L - E)) u = 0`.
   - Proves UNCONDITIONALLY (`∀ L ≥ 2, ∀ γ ∈ [0, 1], ∀ u ∈ U3 L`): `0 ≤ klPathFull γ L u ≤ Real.log (11 / 2)`.
   - Proves **`[MF3]`'s `1`-Line Cylinder Log-Sum Monotonicity** (`∀ L ≥ 3, ∀ 2 ≤ m < L, ∀ w ∈ U3 m`):
     `cylFwdKL γ L m w ≤ pDblT γ m w * cylFwdKL γ L m (dbl3 m w) + pActT γ m w * cylFwdKL γ (L - 1) (m - 1) (oddBase3 m w)`,
     base identity `cylFwdKL γ L 1 w = fwdKL γ L`, hence UNCONDITIONALLY (`∀ L ≥ 2, ∀ 1 ≤ m < L, ∀ γ : ℝ`):
     `cylFwdKL γ L m w ≤ fwdKL γ (L - m + 1)`, and (`∀ L ≥ 2, ∀ 2 ≤ m ≤ L, ∀ γ ∈ [0, 1]`):
     `0 ≤ cylProjZ γ L m (klPathFull γ L) u ≤ (9 / 2) * fwdKL γ (L - m + 2)`.
   - Telescopes the **`10`-Line Unconditional Zero-Lyapunov `S_max` Bound** (`∀ L ≥ 2, ∀ γ ∈ [0, 1], ∀ u ∈ U3 L`):
     `sPathFull γ L u ≤ (L / (1 - p_0)) * E_{π_z}[klStepTB] + (9 / 2) * (shannonH γ L - shannonH γ 1) ≤ (9 / 2) * ((L : ℝ) * fwdKL γ L + shannonH γ L)`!
   - Proves full-space `L`-step KL Data-Processing, sharp quadratic & linear Bretagnolle–Huber overlap
     on `M_{B, L}^L`, unconditional entropy-only `⟨π_B, d_B⟩` bound, AND via dyadic harmonic divergence
     the **PURE-ENTROPY ZERO-TABLE GLOBAL DESCENT KNOCKOUT**: bounded Shannon entropy
     `∃ CH, ∀ L ≥ 2, shannonH γ L ≤ CH` ALONE (ZERO `S_max`, ZERO `L * fwdKL → 0`, ZERO Foster–Lyapunov,
     ZERO `L^2`/`L^∞`, ZERO finite tables!) unconditionally drives Stage 618's `kappaQ k q p → +∞`!
-/

@[expose] public section

namespace FormalBarrier49BretagnolleHuberTriangularWaveletAnnihilationAndZeroLyapunovBridge

open scoped BigOperators
open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
open GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
open ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
open UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
open UniversalAllQPhaseLawWaveletL2HilbertSchmidtSupercontractionAndKLDobrushinBridge

/-! ### Public Definitions (100% Pure Theory — ZERO Finite Tables!) -/

/-- Forward odd-lift fiber-sum operator `(A f)(u) := 1_{Act}(u) · (1 - p_0) · ∑_{r=0}^2 f(oddLift3 L u r)`. -/
noncomputable def fullA (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u % 9 = 2 ∨ u % 9 = 8 then
    (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
      (f (oddLift3 L u 0) + f (oddLift3 L u 1) + f (oddLift3 L u 2))
  else 0

/-- Forward coalescing resolvent `R_0^{fwd} := (I - p_0 S_2)^{-1} A` on `U_3(L)` in exact finite-sum form. -/
noncomputable def fullR0 (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  let P := 2 * 3 ^ (L - 1)
  let p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  (1 / (1 - p0 ^ P)) * ∑ t ∈ Finset.range P, p0 ^ t * fullA γ L f ((dbl3 L)^[t] u)

/-- Full-space Doob-`h` jump operator `(M_{z, L} f)(u) := z_L(u)^{-1} (R_0^{fwd} (z_L · f))(u)` on `U_3(L)`. -/
noncomputable def fullMZ (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  fullR0 γ L (fun w => perronZ γ L w * f w) u / perronZ γ L u

/-- Full-space Doob-`h` jump Markov kernel `M_{z, L}(u, w)` on `U_3(L)`. -/
noncomputable def fullMZKer (γ : ℝ) (L u w : ℕ) : ℝ :=
  fullMZ γ L (fun x => if x = w then 1 else 0) u

/-- Full-space perturbed Bellman jump Markov kernel `M_{B, L}(u, w)` on `U_3(L)`. -/
noncomputable def fullMBKer (γ : ℝ) (L u w : ℕ) : ℝ :=
  let P := 2 * 3 ^ (L - 1)
  let orbProd : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
  (1 / (1 - orbProd P)) *
    ∑ t ∈ Finset.range P,
      if (dbl3 L)^[t] u = parentAct3 L w then
        orbProd t * (pActB γ L ((dbl3 L)^[t] u) / 3)
      else 0

/-- Cylinder `π_z`-conditional expectation `P_m^{(z)} f(u) := E_{π_z}[f | w ≡ u (mod 3^m)]`. -/
noncomputable def cylProjZ (γ : ℝ) (L m : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  if m = 0 then
    ∑ w ∈ U3 L, piZ γ L w * f w
  else
    let S := (U3 L).filter (fun w => w % 3 ^ m = u % 3 ^ m)
    (∑ w ∈ S, piZ γ L w * f w) / (∑ w ∈ S, piZ γ L w)

/-- `π_z`-weighted `3`-adic Haar wavelet `Δ_m^{(z)} f := P_{m+1}^{(z)} f - P_m^{(z)} f`. -/
noncomputable def waveletZ (γ : ℝ) (L m : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  cylProjZ γ L (m + 1) f u - cylProjZ γ L m f u

/-- Cylinder conditional forward-KL increment `ΔH_{w, m}(L) := E_{π_z}[log(fiberRatio γ L) | x ≡ w (mod 3^m)]`. -/
noncomputable def cylFwdKL (γ : ℝ) (L m w : ℕ) : ℝ :=
  let S := (U3 L).filter (fun x => x % 3 ^ m = w % 3 ^ m)
  (∑ x ∈ S, perronZ γ L x * Real.log (fiberRatio γ L x)) / (∑ x ∈ S, perronZ γ L x)

/-- Full-space excursion path-KL `kl_path := (I - D_z)^{-1} kl_step` on `U_3(L)`. -/
noncomputable def klPathFull (γ : ℝ) (L u : ℕ) : ℝ :=
  let P := 2 * 3 ^ (L - 1)
  let p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  (1 / ((1 - p0 ^ P) * perronZ γ L u)) *
    ∑ t ∈ Finset.range P, p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) * klStepTB γ L ((dbl3 L)^[t] u)

/-- Full-space `L`-step path-KL transient `S_L(u) := ∑_{j < L} (M_{z, L}^j kl_path)(u)` on `U_3(L)`. -/
noncomputable def sPathFull (γ : ℝ) (L u : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L, (fullMZ γ L)^[j] (klPathFull γ L) u

/-- `L^∞` sup norm `‖f‖_∞ := max_{u ∈ U_3(L)} |f u|` on `U_3(L)`. -/
noncomputable def linfU3 (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  if h : (U3 L).Nonempty then (U3 L).sup' h (fun u => |f u|) else 0

/-- Truncated `3`-adic valuation `v_3(u + 1)` capped at `L`: largest `k ≤ L` with `3 ^ k ∣ (u + 1)`. -/
def v3PlusOneCap (L u : ℕ) : ℕ :=
  (Finset.range (L + 1)).sup (fun k => if 3 ^ k ∣ (u + 1) then k else 0)

/-! ### Private Arithmetic, `U_3(L)` / `Act_3(L)`, and Perron Helpers -/

private lemma pow_three_pos_b32 (k : ℕ) : 0 < 3 ^ k := by positivity

private lemma pow_three_succ_pred_b32 {k : ℕ} (hk : 1 ≤ k) : 3 ^ k = 3 * 3 ^ (k - 1) := by
  have h : k = 1 + (k - 1) := by omega
  conv_lhs => rw [h, pow_add]
  norm_num

private lemma pow_three_odd_b32 (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma mem_U3_iff_b32 {k u : ℕ} : u ∈ U3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 := by
  simp [U3, Um]

private lemma mem_Act3_iff_b32 {k u : ℕ} :
    u ∈ Act3 k ↔ u < 3 ^ k ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  simp only [Act3, Finset.mem_filter, mem_U3_iff_b32]
  constructor
  · rintro ⟨⟨hu, _⟩, h9⟩; exact ⟨hu, h9⟩
  · rintro ⟨hu, h9⟩; exact ⟨⟨hu, by omega⟩, h9⟩

private lemma card_U3_eq_b32 {k : ℕ} (hk : 1 ≤ k) : (U3 k).card = 2 * 3 ^ (k - 1) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b32 hk
  have hmul : ((Finset.range (3 ^ k)).filter (fun u => u % 3 = 0)).card = 3 ^ (k - 1) := by
    rw [← Finset.card_range (3 ^ (k - 1))]
    refine Finset.card_bij (fun u _ => u / 3) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨3 * j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (3 ^ k))
    (p := fun u => u % 3 = 0)
  rw [Finset.card_range, hmul] at hpart
  have hU : U3 k = (Finset.range (3 ^ k)).filter (fun u => ¬ u % 3 = 0) := by
    ext u; simp [U3, Um]
  rw [hU]; omega

private lemma card_U3_pos_b32 {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < ((U3 k).card : ℝ) := by
  rw [card_U3_eq_b32 hk]; positivity

private lemma U3_nonempty_b32 {k : ℕ} (hk : 1 ≤ k) : (U3 k).Nonempty :=
  Finset.card_pos.1 (by rw [card_U3_eq_b32 hk]; positivity)

private lemma mem_U3_dbl3_b32 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) :
    dbl3 k u ∈ U3 k := by
  rw [mem_U3_iff_b32] at hu ⊢
  refine ⟨Nat.mod_lt _ (pow_three_pos_b32 k), ?_⟩
  unfold dbl3
  have hmod : (2 * u) % (3 ^ k) % 3 = (2 * u) % 3 :=
    Nat.mod_mod_of_dvd (2 * u) ⟨3 ^ (k - 1), pow_three_succ_pred_b32 hk⟩
  rw [hmod]; omega

private lemma half3_lt_b32 {k u : ℕ} (hu : u < 3 ^ k) : half3 k u < 3 ^ k := by
  unfold half3 halfModOdd; split_ifs <;> omega

private lemma dbl3_half3_b32 {k u : ℕ} (hu : u < 3 ^ k) :
    dbl3 k (half3 k u) = u := by
  unfold dbl3 half3 halfModOdd
  have hodd := pow_three_odd_b32 k
  split_ifs with he
  · rw [show 2 * (u / 2) = u by omega, Nat.mod_eq_of_lt hu]
  · rw [show 2 * ((u + 3 ^ k) / 2) = u + 3 ^ k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma half3_dbl3_b32 {k u : ℕ} (hu : u < 3 ^ k) :
    half3 k (dbl3 k u) = u := by
  unfold dbl3 half3 halfModOdd
  have hodd := pow_three_odd_b32 k
  by_cases hlt : 2 * u < 3 ^ k
  · rw [Nat.mod_eq_of_lt hlt]; split_ifs <;> omega
  · have hlt2 : 2 * u - 3 ^ k < 3 ^ k := by omega
    have hmod : (2 * u) % 3 ^ k = 2 * u - 3 ^ k := by
      have h1 : 2 * u = (2 * u - 3 ^ k) + 3 ^ k := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]; split_ifs <;> omega

private lemma mem_U3_half3_b32 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) :
    half3 k u ∈ U3 k := by
  rw [mem_U3_iff_b32] at hu ⊢
  refine ⟨half3_lt_b32 hu.1, ?_⟩
  intro hz
  have h1 := dbl3_half3_b32 hu.1
  have h2 : (2 * half3 k u) % 3 = u % 3 := by
    calc (2 * half3 k u) % 3
        = (dbl3 k (half3 k u)) % 3 :=
          (Nat.mod_mod_of_dvd _ ⟨3 ^ (k - 1), pow_three_succ_pred_b32 hk⟩).symm
      _ = u % 3 := by rw [h1]
  have hzero : (2 * half3 k u) % 3 = 0 := by omega
  exact hu.2 (h2.symm.trans hzero)

private lemma dbl3_iterate_mem_U3_b32 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) (n : ℕ) :
    (dbl3 k)^[n] u ∈ U3 k := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Function.iterate_succ_apply']; exact mem_U3_dbl3_b32 hk ih

private lemma half3_iterate_mem_U3_b32 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) (n : ℕ) :
    (half3 k)^[n] u ∈ U3 k := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Function.iterate_succ_apply']; exact mem_U3_half3_b32 hk ih

private lemma dbl3_iterate_eq_b32 {k u : ℕ} (hu : u < 3 ^ k) (n : ℕ) :
    (dbl3 k)^[n] u = (2 ^ n * u) % 3 ^ k := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hu]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    unfold dbl3
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma dbl3_iterate_half3_iterate_b32 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) (n : ℕ) :
    (dbl3 k)^[n] ((half3 k)^[n] u) = u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    have hm : (half3 k)^[n] (half3 k u) ∈ U3 k :=
      half3_iterate_mem_U3_b32 hk (mem_U3_half3_b32 hk hu) n
    have hcomm : (dbl3 k)^[n] ((half3 k)^[n] (half3 k u)) = half3 k u := by
      clear hm ih
      induction n generalizing u with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
        have hstep := ihm (mem_U3_half3_b32 hk hu)
        rw [hstep]
        exact dbl3_half3_b32 (mem_U3_iff_b32.1 (mem_U3_half3_b32 hk hu)).1
    rw [hcomm]
    exact dbl3_half3_b32 (mem_U3_iff_b32.1 hu).1

private lemma two_pow_totient_mod_three_pow_b32 (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (2 * 3 ^ (k - 1)) % 3 ^ k = 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hrm : 1 ≤ r + 1 := by omega
      have hih := ih hrm
      simp only [Nat.add_sub_cancel] at hih ⊢
      have hpow : 2 * 3 ^ (r + 1) = (2 * 3 ^ r) * 3 := by rw [pow_succ]; ring
      rw [hpow, pow_mul]
      have hdiv : 3 ^ (r + 1) ∣ (2 ^ (2 * 3 ^ r) - 1) := by
        have hpos : 1 ≤ 2 ^ (2 * 3 ^ r) := Nat.one_le_two_pow
        have h3pos := pow_three_pos_b32 (r + 1)
        have hmod : (2 ^ (2 * 3 ^ r) - 1) % 3 ^ (r + 1) = 0 := by
          have h1 : 2 ^ (2 * 3 ^ r) = 3 ^ (r + 1) * (2 ^ (2 * 3 ^ r) / 3 ^ (r + 1)) + 1 := by
            have := Nat.div_add_mod (2 ^ (2 * 3 ^ r)) (3 ^ (r + 1)); omega
          have h2 : 2 ^ (2 * 3 ^ r) - 1 = 3 ^ (r + 1) * (2 ^ (2 * 3 ^ r) / 3 ^ (r + 1)) := by omega
          rw [h2, Nat.mul_mod_right]
        exact Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨c, hc⟩ := hdiv
      have hpos : 1 ≤ 2 ^ (2 * 3 ^ r) := Nat.one_le_two_pow
      have hval : 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * c := by omega
      rw [hval]
      have hexp : (1 + 3 ^ (r + 1) * c) ^ 3 =
          1 + 3 ^ (r + 2) * (c + 3 ^ (r + 1) * c ^ 2 + 3 ^ (2 * r + 1) * c ^ 3) := by
        have h1 : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [pow_succ]; ring
        have h2 : (3 ^ (r + 1)) ^ 2 = 3 ^ (r + 2) * 3 ^ r := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have h3 : (3 ^ (r + 1)) ^ 3 = 3 ^ (r + 2) * 3 ^ (2 * r + 1) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        calc (1 + 3 ^ (r + 1) * c) ^ 3
            = 1 + 3 * 3 ^ (r + 1) * c + 3 * (3 ^ (r + 1)) ^ 2 * c ^ 2 + (3 ^ (r + 1)) ^ 3 * c ^ 3 := by ring
          _ = 1 + 3 ^ (r + 2) * c + 3 * (3 ^ (r + 2) * 3 ^ r) * c ^ 2 + (3 ^ (r + 2) * 3 ^ (2 * r + 1)) * c ^ 3 := by
                rw [← h1, h2, h3]
          _ = 1 + 3 ^ (r + 2) * (c + 3 ^ (r + 1) * c ^ 2 + 3 ^ (2 * r + 1) * c ^ 3) := by
                have h4 : 3 * 3 ^ r = 3 ^ (r + 1) := by rw [pow_succ]; ring
                calc _ = 1 + 3 ^ (r + 2) * (c + (3 * 3 ^ r) * c ^ 2 + 3 ^ (2 * r + 1) * c ^ 3) := by ring
                  _ = _ := by rw [h4]
      rw [hexp, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        have : 3 ^ 2 ≤ 3 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)

private lemma dbl3_iterate_period_b32 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) :
    (dbl3 k)^[2 * 3 ^ (k - 1)] u = u := by
  have hu' := mem_U3_iff_b32.1 hu
  rw [dbl3_iterate_eq_b32 hu'.1, Nat.mul_mod, two_pow_totient_mod_three_pow_b32 k hk,
    one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu'.1]

private lemma oddBase3_mem_U3_b32 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    oddBase3 k u ∈ U3 (k - 1) := by
  rw [mem_Act3_iff_b32] at hu
  rw [mem_U3_iff_b32]
  refine ⟨Nat.mod_lt _ (pow_three_pos_b32 _), ?_⟩
  have hmod : oddBase3 k u % 3 = ((2 * u - 1) / 3) % 3 := by
    unfold oddBase3
    exact Nat.mod_mod_of_dvd _ ⟨3 ^ (k - 2), pow_three_succ_pred_b32 (by omega)⟩
  rw [hmod]; omega

private lemma oddLift3_mem_U3_b32 {k u r : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) (hr : r < 3) :
    oddLift3 k u r ∈ U3 k := by
  have hb := mem_U3_iff_b32.1 (oddBase3_mem_U3_b32 hk hu)
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b32 (by omega)
  rw [mem_U3_iff_b32]; unfold oddLift3
  refine ⟨by nlinarith, ?_⟩
  have h3p : 3 ∣ 3 ^ (k - 1) := ⟨3 ^ (k - 2), pow_three_succ_pred_b32 (by omega)⟩
  have hmod : (oddBase3 k u + r * 3 ^ (k - 1)) % 3 = oddBase3 k u % 3 := by
    obtain ⟨c, hc⟩ := h3p
    rw [hc, show oddBase3 k u + r * (3 * c) = oddBase3 k u + 3 * (r * c) by ring,
      Nat.add_mul_mod_self_left]
  rw [hmod]; exact hb.2

private lemma parentAct3_mem_Act3_b32 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 k) :
    parentAct3 k v ∈ Act3 k := by
  have h3k : 3 ^ k = 9 * 3 ^ (k - 2) := by
    have h1 : k = 2 + (k - 2) := by omega
    conv_lhs => rw [h1, pow_add]; norm_num
  have hv' := mem_U3_iff_b32.1 hv
  have h3v1_mem : (3 * v + 1) % 3 ^ k ∈ U3 k := by
    rw [mem_U3_iff_b32]
    refine ⟨Nat.mod_lt _ (pow_three_pos_b32 k), ?_⟩
    have hmod : (3 * v + 1) % 3 ^ k % 3 = (3 * v + 1) % 3 :=
      Nat.mod_mod_of_dvd _ ⟨3 ^ (k - 1), pow_three_succ_pred_b32 (by omega)⟩
    rw [hmod]; omega
  have hpa_U := mem_U3_half3_b32 (by omega) h3v1_mem
  have hdbl : dbl3 k (parentAct3 k v) = (3 * v + 1) % 3 ^ k :=
    dbl3_half3_b32 (Nat.mod_lt _ (pow_three_pos_b32 k))
  have hmod9 : (2 * parentAct3 k v) % 9 = (3 * v + 1) % 9 := by
    have h1 : (2 * parentAct3 k v) % 3 ^ k % 9 = (2 * parentAct3 k v) % 9 :=
      Nat.mod_mod_of_dvd _ ⟨3 ^ (k - 2), h3k⟩
    have h2 : (3 * v + 1) % 3 ^ k % 9 = (3 * v + 1) % 9 :=
      Nat.mod_mod_of_dvd _ ⟨3 ^ (k - 2), h3k⟩
    rw [← h1, ← h2]
    exact congrArg (· % 9) hdbl
  rw [mem_Act3_iff_b32]
  refine ⟨(mem_U3_iff_b32.1 hpa_U).1, ?_⟩
  omega

private lemma parentAct3_mod_eq_b32 {k v : ℕ} (hk : 2 ≤ k) :
    parentAct3 k (v % 3 ^ (k - 1)) = parentAct3 k v := by
  unfold parentAct3
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b32 (by omega)
  have h : (3 * (v % 3 ^ (k - 1)) + 1) % 3 ^ k = (3 * v + 1) % 3 ^ k := by
    have hq : v = 3 ^ (k - 1) * (v / 3 ^ (k - 1)) + v % 3 ^ (k - 1) := (Nat.div_add_mod v _).symm
    conv_rhs => rw [hq]
    rw [show 3 * (3 ^ (k - 1) * (v / 3 ^ (k - 1)) + v % 3 ^ (k - 1)) + 1 =
      3 ^ k * (v / 3 ^ (k - 1)) + (3 * (v % 3 ^ (k - 1)) + 1) by rw [h3k]; ring,
      Nat.mul_add_mod]
  rw [h]

private lemma oddBase3_parentAct3_b32 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 (k - 1)) :
    oddBase3 k (parentAct3 k v) = v := by
  have hv' := mem_U3_iff_b32.1 hv
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b32 (by omega)
  have h3v1_lt : 3 * v + 1 < 3 ^ k := by omega
  have h3v1_mem : (3 * v + 1) % 3 ^ k ∈ U3 k := by
    rw [mem_U3_iff_b32, Nat.mod_eq_of_lt h3v1_lt]; exact ⟨h3v1_lt, by omega⟩
  have hdbl : dbl3 k (parentAct3 k v) = 3 * v + 1 := by
    rw [show 3 * v + 1 = (3 * v + 1) % 3 ^ k from (Nat.mod_eq_of_lt h3v1_lt).symm]
    exact dbl3_half3_b32 (Nat.mod_lt _ (pow_three_pos_b32 k))
  have hpa_lt : parentAct3 k v < 3 ^ k := (mem_U3_iff_b32.1 (mem_U3_half3_b32 (by omega) h3v1_mem)).1
  unfold dbl3 at hdbl; unfold oddBase3
  have hcase : 2 * parentAct3 k v = 3 * v + 1 ∨ 2 * parentAct3 k v = 3 ^ k + (3 * v + 1) := by
    by_cases hlt : 2 * parentAct3 k v < 3 ^ k
    · left; rwa [Nat.mod_eq_of_lt hlt] at hdbl
    · right
      have hlt2 : 2 * parentAct3 k v - 3 ^ k < 3 ^ k := by omega
      have hmod : (2 * parentAct3 k v) % 3 ^ k = 2 * parentAct3 k v - 3 ^ k := by
        have h1 : 2 * parentAct3 k v = (2 * parentAct3 k v - 3 ^ k) + 3 ^ k := by omega
        conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod] at hdbl; omega
  rcases hcase with h0 | h1
  · rw [show 2 * parentAct3 k v - 1 = 3 * v by omega,
      Nat.mul_div_right _ (by norm_num), Nat.mod_eq_of_lt hv'.1]
  · rw [show 2 * parentAct3 k v - 1 = 3 * (3 ^ (k - 1) + v) by rw [h1, h3k]; omega,
      Nat.mul_div_right _ (by norm_num), Nat.add_mod_left, Nat.mod_eq_of_lt hv'.1]

private lemma parentAct3_oddBase3_b32 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    parentAct3 k (oddBase3 k u) = u := by
  have hu' := mem_Act3_iff_b32.1 hu
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b32 (by omega)
  have h2u_mod : (3 * oddBase3 k u + 1) % 3 ^ k = dbl3 k u := by
    unfold oddBase3 dbl3
    have h3div : 3 * ((2 * u - 1) / 3) = 2 * u - 1 := by omega
    have h1 : 3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) = (2 * u - 1) % 3 ^ k := by
      rw [h3k, ← Nat.mul_mod_mul_left, h3div]
    rw [h1]
    have hpos : 1 ≤ 2 * u := by omega
    have hmod_add : ((2 * u - 1) % 3 ^ k + 1) % 3 ^ k = ((2 * u - 1) + 1) % 3 ^ k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_add, Nat.sub_add_cancel hpos]
  unfold parentAct3
  rw [h2u_mod]
  exact half3_dbl3_b32 hu'.1

private lemma parentAct3_oddLift3_b32 {k u r : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) (_hr : r < 3) :
    parentAct3 k (oddLift3 k u r) = u := by
  have hb := mem_U3_iff_b32.1 (oddBase3_mem_U3_b32 hk hu)
  rw [← parentAct3_mod_eq_b32 hk]
  unfold oddLift3
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb.1]
  exact parentAct3_oddBase3_b32 hk hu

private lemma sum_U3_by_parentAct3_b32 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ w ∈ U3 k, f w =
      ∑ u ∈ Act3 k, (f (oddLift3 k u 0) + f (oddLift3 k u 1) + f (oddLift3 k u 2)) := by
  have hmaps : ∀ w ∈ U3 k, parentAct3 k w ∈ Act3 k := fun w hw => parentAct3_mem_Act3_b32 hk hw
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hfib : (U3 k).filter (fun w => parentAct3 k w = u) =
      ({oddLift3 k u 0, oddLift3 k u 1, oddLift3 k u 2} : Finset ℕ) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hpa⟩
      have hw' := mem_U3_iff_b32.1 hw
      have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b32 (by omega)
      have hwm : w % 3 ^ (k - 1) ∈ U3 (k - 1) := by
        rw [mem_U3_iff_b32]
        refine ⟨Nat.mod_lt _ (pow_three_pos_b32 _), ?_⟩
        have h3d : 3 ∣ 3 ^ (k - 1) := ⟨3 ^ (k - 2), pow_three_succ_pred_b32 (by omega)⟩
        rw [Nat.mod_mod_of_dvd w h3d]; exact hw'.2
      have hob : oddBase3 k u = w % 3 ^ (k - 1) := by
        rw [← hpa, ← parentAct3_mod_eq_b32 hk, oddBase3_parentAct3_b32 hk hwm]
      have hq : w / 3 ^ (k - 1) < 3 := by
        have h1 : 3 ^ (k - 1) * (w / 3 ^ (k - 1)) ≤ w := Nat.mul_div_le w _
        nlinarith
      have hdecomp : w = oddBase3 k u + (w / 3 ^ (k - 1)) * 3 ^ (k - 1) := by
        rw [hob]; have := Nat.div_add_mod w (3 ^ (k - 1)); linarith
      unfold oddLift3
      generalize w / 3 ^ (k - 1) = q at hq hdecomp
      have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · left; exact hdecomp
      · right; left; exact hdecomp
      · right; right; exact hdecomp
    · rintro (rfl | rfl | rfl)
      · exact ⟨oddLift3_mem_U3_b32 hk hu (by norm_num), parentAct3_oddLift3_b32 hk hu (by norm_num)⟩
      · exact ⟨oddLift3_mem_U3_b32 hk hu (by norm_num), parentAct3_oddLift3_b32 hk hu (by norm_num)⟩
      · exact ⟨oddLift3_mem_U3_b32 hk hu (by norm_num), parentAct3_oddLift3_b32 hk hu (by norm_num)⟩
  rw [hfib]
  have hpos := pow_three_pos_b32 (k - 1)
  have h01 : oddLift3 k u 0 ≠ oddLift3 k u 1 := by unfold oddLift3; omega
  have h02 : oddLift3 k u 0 ≠ oddLift3 k u 2 := by unfold oddLift3; omega
  have h12 : oddLift3 k u 1 ≠ oddLift3 k u 2 := by unfold oddLift3; omega
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  ring

private lemma h3_pos_b32 (γ : ℝ) : 0 < h3 γ := by
  unfold h3 hGen; norm_num; positivity

private lemma p0_pos_b32 (γ : ℝ) : 0 < (2 : ℝ) ^ (-γ) / h3 γ :=
  div_pos (by positivity) (h3_pos_b32 γ)

private lemma p0_lt_one_b32 (γ : ℝ) : (2 : ℝ) ^ (-γ) / h3 γ < 1 := by
  rw [div_lt_one (h3_pos_b32 γ)]
  unfold h3 hGen; norm_num
  have h : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ / 3 := by positivity
  linarith

private lemma one_sub_p0_eq_b32 (γ : ℝ) :
    1 - (2 : ℝ) ^ (-γ) / h3 γ = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
  have hh := ne_of_gt (h3_pos_b32 γ)
  have hh3 : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
  field_simp [hh]
  linarith

private lemma one_sub_p0_pos_b32 (γ : ℝ) : 0 < 1 - (2 : ℝ) ^ (-γ) / h3 γ :=
  sub_pos.2 (p0_lt_one_b32 γ)

private lemma perronZ_pos_b32 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < perronZ γ L u :=
  universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.1
    L γ hL u hu

private lemma perronZ_coarseProj_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {v : ℕ} (hv : v ∈ U3 (L - 1)) :
    perronZ γ L (v + 0 * 3 ^ (L - 1)) + perronZ γ L (v + 1 * 3 ^ (L - 1)) +
      perronZ γ L (v + 2 * 3 ^ (L - 1)) = 3 * perronZ γ (L - 1) v := by
  have hcp := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).2.2.1 v hv
  unfold coarseProj at hcp
  rw [Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hv).1, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hcp
  linarith

private lemma perronZ_sum_oddLift3_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ Act3 L) :
    perronZ γ L (oddLift3 L u 0) + perronZ γ L (oddLift3 L u 1) + perronZ γ L (oddLift3 L u 2) =
      3 * perronZ γ (L - 1) (oddBase3 L u) := by
  unfold oddLift3
  exact perronZ_coarseProj_b32 hL γ (oddBase3_mem_U3_b32 hL hu)

private lemma perronZ_eigen_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    perronZ γ L u - ((2 : ℝ) ^ (-γ) / h3 γ) * perronZ γ L (dbl3 L u) =
      if u % 9 = 2 ∨ u % 9 = 8 then
        (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (L - 1) (oddBase3 L u)
      else 0 := by
  have h1 := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).1 u hu
  unfold Aunif3 at h1
  have hh := ne_of_gt (h3_pos_b32 γ)
  split_ifs with hact
  · have hu_act : u ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hu).1, hact⟩
    have hsum : ∑ j ∈ Finset.range 3, perronZ γ L (oddLift3 L u j) =
        3 * perronZ γ (L - 1) (oddBase3 L u) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
      exact perronZ_sum_oddLift3_b32 hL γ hu_act
    rw [hsum] at h1
    simp only [hact, ↓reduceIte] at h1
    have h2 : h3 γ * perronZ γ L u - (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) =
        ((3 : ℝ) / 2) ^ γ * perronZ γ (L - 1) (oddBase3 L u) := by linarith
    field_simp [hh]
    linarith
  · simp only [hact, ↓reduceIte] at h1
    have h2 : h3 γ * perronZ γ L u - (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) = 0 := by linarith
    field_simp [hh]
    linarith

private lemma perronZ_sum_U3_b32 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    ∑ u ∈ U3 L, perronZ γ L u = ((U3 L).card : ℝ) := by
  cases L with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      have hU1 : U3 1 = ({1, 2} : Finset ℕ) := by decide
      rw [hU1, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [perronZ, Finset.card_insert_of_notMem (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.card_singleton]
      have hden : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt (add_pos (by positivity) (h3_pos_b32 γ))
      norm_num
      field_simp [hden]
    | succ r =>
      have h1 := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 (r + 2) γ (by omega)).2.1
      have hc := ne_of_gt (card_U3_pos_b32 (show 1 ≤ r + 2 by omega))
      have h2 : (1 / ((U3 (r + 2)).card : ℝ)) * ∑ u ∈ U3 (r + 2), perronZ γ (r + 2) u = 1 := h1
      field_simp [hc] at h2
      linarith

private lemma piZ_pos_b32 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < piZ γ L u :=
  div_pos (perronZ_pos_b32 hL γ hu) (card_U3_pos_b32 hL)

private lemma sum_U3_piZ_eq_one_b32 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    ∑ u ∈ U3 L, piZ γ L u = 1 := by
  unfold piZ
  rw [← Finset.sum_div, perronZ_sum_U3_b32 hL γ, div_self (ne_of_gt (card_U3_pos_b32 hL))]

private lemma pDblT_pos_b32 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < pDblT γ L u := by
  unfold pDblT
  exact div_pos (mul_pos (by positivity) (perronZ_pos_b32 hL γ (mem_U3_dbl3_b32 hL hu)))
    (mul_pos (h3_pos_b32 γ) (perronZ_pos_b32 hL γ hu))

private lemma pDblT_add_pActT_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    pDblT γ L u + pActT γ L u = 1 := by
  have heig := perronZ_eigen_b32 hL γ hu
  have hz := ne_of_gt (perronZ_pos_b32 (by omega) γ hu)
  have hh := ne_of_gt (h3_pos_b32 γ)
  unfold pDblT pActT
  split_ifs with hact
  · have hu_act : u ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hu).1, hact⟩
    have ham : arithMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
        (perronZ γ L (oddLift3 L u 2)) = perronZ γ (L - 1) (oddBase3 L u) := by
      unfold arithMean3
      rw [perronZ_sum_oddLift3_b32 hL γ hu_act]; ring
    rw [ham]
    simp only [hact, ↓reduceIte] at heig
    field_simp [hh, hz] at heig ⊢
    linarith
  · simp only [hact, ↓reduceIte] at heig
    field_simp [hh, hz] at heig ⊢
    linarith

private lemma fullA_perronZ_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    fullA γ L (perronZ γ L) u =
      if u % 9 = 2 ∨ u % 9 = 8 then
        (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (L - 1) (oddBase3 L u)
      else 0 := by
  unfold fullA
  split_ifs with hact
  · have hu_act : u ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hu).1, hact⟩
    rw [perronZ_sum_oddLift3_b32 hL γ hu_act, one_sub_p0_eq_b32]
    ring
  · rfl

private lemma resolvent_eq_unique_b32 {k : ℕ} (hk : 1 ≤ k) (γ : ℝ) (f rhs : ℕ → ℝ)
    (heq : ∀ u ∈ U3 k, f u - ((2 : ℝ) ^ (-γ) / h3 γ) * f (dbl3 k u) = rhs u) :
    ∀ u ∈ U3 k,
      f u = (1 / (1 - ((2 : ℝ) ^ (-γ) / h3 γ) ^ (2 * 3 ^ (k - 1)))) *
        ∑ t ∈ Finset.range (2 * 3 ^ (k - 1)),
          ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * rhs ((dbl3 k)^[t] u) := by
  intro u hu
  set P := 2 * 3 ^ (k - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hP_pos : 0 < P := by positivity
  have hp0_lt : p0 ^ P < 1 := pow_lt_one₀ (le_of_lt (p0_pos_b32 γ)) (p0_lt_one_b32 γ) (ne_of_gt hP_pos)
  have hden : 1 - p0 ^ P ≠ 0 := ne_of_gt (sub_pos.2 hp0_lt)
  have htele : ∑ t ∈ Finset.range P, p0 ^ t * rhs ((dbl3 k)^[t] u) =
      f u - p0 ^ P * f ((dbl3 k)^[P] u) := by
    have hterm : ∀ t ∈ Finset.range P,
        p0 ^ t * rhs ((dbl3 k)^[t] u) =
          p0 ^ t * f ((dbl3 k)^[t] u) - p0 ^ (t + 1) * f ((dbl3 k)^[t + 1] u) := by
      intro t _
      have hm := dbl3_iterate_mem_U3_b32 hk hu t
      rw [← heq ((dbl3 k)^[t] u) hm, Function.iterate_succ_apply', pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hsum : ∀ n : ℕ,
        ∑ t ∈ Finset.range n, (p0 ^ t * f ((dbl3 k)^[t] u) - p0 ^ (t + 1) * f ((dbl3 k)^[t + 1] u)) =
          f u - p0 ^ n * f ((dbl3 k)^[n] u) := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    exact hsum P
  rw [htele, dbl3_iterate_period_b32 hk hu]
  have hfact : f u - p0 ^ P * f u = (1 - p0 ^ P) * f u := by ring
  rw [hfact]
  field_simp [hden]

private lemma fullR0_func_eq_b32 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (f : ℕ → ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    fullR0 γ L f u - ((2 : ℝ) ^ (-γ) / h3 γ) * fullR0 γ L f (dbl3 L u) = fullA γ L f u := by
  unfold fullR0
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hP_pos : 0 < P := by positivity
  have hden : 1 - p0 ^ P ≠ 0 := ne_of_gt (sub_pos.2
    (pow_lt_one₀ (le_of_lt (p0_pos_b32 γ)) (p0_lt_one_b32 γ) (ne_of_gt hP_pos)))
  have hshift : p0 * ∑ t ∈ Finset.range P, p0 ^ t * fullA γ L f ((dbl3 L)^[t] (dbl3 L u)) =
      ∑ t ∈ Finset.range P, p0 ^ (t + 1) * fullA γ L f ((dbl3 L)^[t + 1] u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Function.iterate_succ_apply, pow_succ]; ring
  have hdiff :
      (∑ t ∈ Finset.range P, p0 ^ t * fullA γ L f ((dbl3 L)^[t] u)) -
        (∑ t ∈ Finset.range P, p0 ^ (t + 1) * fullA γ L f ((dbl3 L)^[t + 1] u)) =
      fullA γ L f u - p0 ^ P * fullA γ L f ((dbl3 L)^[P] u) := by
    rw [← Finset.sum_sub_distrib]
    have hsum : ∀ n : ℕ,
        ∑ t ∈ Finset.range n,
          (p0 ^ t * fullA γ L f ((dbl3 L)^[t] u) - p0 ^ (t + 1) * fullA γ L f ((dbl3 L)^[t + 1] u)) =
          fullA γ L f u - p0 ^ n * fullA γ L f ((dbl3 L)^[n] u) := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    exact hsum P
  have hper : (dbl3 L)^[P] u = u := dbl3_iterate_period_b32 hL hu
  have hcomb :
      (1 / (1 - p0 ^ P)) * (∑ t ∈ Finset.range P, p0 ^ t * fullA γ L f ((dbl3 L)^[t] u)) -
        p0 * ((1 / (1 - p0 ^ P)) * ∑ t ∈ Finset.range P, p0 ^ t * fullA γ L f ((dbl3 L)^[t] (dbl3 L u))) =
      (1 / (1 - p0 ^ P)) * ((1 - p0 ^ P) * fullA γ L f u) := by
    calc (1 / (1 - p0 ^ P)) * (∑ t ∈ Finset.range P, p0 ^ t * fullA γ L f ((dbl3 L)^[t] u)) -
          p0 * ((1 / (1 - p0 ^ P)) * ∑ t ∈ Finset.range P, p0 ^ t * fullA γ L f ((dbl3 L)^[t] (dbl3 L u)))
        = (1 / (1 - p0 ^ P)) * ((∑ t ∈ Finset.range P, p0 ^ t * fullA γ L f ((dbl3 L)^[t] u)) -
            p0 * ∑ t ∈ Finset.range P, p0 ^ t * fullA γ L f ((dbl3 L)^[t] (dbl3 L u))) := by ring
      _ = (1 / (1 - p0 ^ P)) * (fullA γ L f u - p0 ^ P * fullA γ L f ((dbl3 L)^[P] u)) := by
            rw [hshift, hdiff]
      _ = (1 / (1 - p0 ^ P)) * ((1 - p0 ^ P) * fullA γ L f u) := by rw [hper]; ring
  rw [hcomb]
  field_simp [hden]

private lemma fullR0_perronZ_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    fullR0 γ L (perronZ γ L) u = perronZ γ L u := by
  have heq : ∀ v ∈ U3 L,
      perronZ γ L v - ((2 : ℝ) ^ (-γ) / h3 γ) * perronZ γ L (dbl3 L v) =
        fullA γ L (perronZ γ L) v := fun v hv => by
    rw [perronZ_eigen_b32 hL γ hv, fullA_perronZ_b32 hL γ hv]
  exact (resolvent_eq_unique_b32 (by omega) γ (perronZ γ L) (fullA γ L (perronZ γ L)) heq u hu).symm

/-! ### §1: Universal Finite-State Bretagnolle–Huber Overlap Inequalities (`[MC3]`) -/

private lemma sum_min_max_tv_b32 {ι : Type*} (S : Finset ι) {P Q : ι → ℝ}
    (hP_sum : ∑ i ∈ S, P i = 1) (hQ_sum : ∑ i ∈ S, Q i = 1) :
    (∑ i ∈ S, min (P i) (Q i) = 1 - finTV S P Q) ∧
    (∑ i ∈ S, max (P i) (Q i) = 1 + finTV S P Q) := by
  have hmin : ∀ i : ι, min (P i) (Q i) = (P i + Q i - |P i - Q i|) / 2 := fun i => by
    rcases le_total (P i) (Q i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  have hmax : ∀ i : ι, max (P i) (Q i) = (P i + Q i + |P i - Q i|) / 2 := fun i => by
    rcases le_total (P i) (Q i) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  unfold finTV
  constructor
  · calc ∑ i ∈ S, min (P i) (Q i)
        = ∑ i ∈ S, (P i + Q i - |P i - Q i|) / 2 := Finset.sum_congr rfl fun i _ => hmin i
      _ = ((∑ i ∈ S, P i) + (∑ i ∈ S, Q i) - ∑ i ∈ S, |P i - Q i|) / 2 := by
            rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 1 - (1 / 2 : ℝ) * ∑ i ∈ S, |P i - Q i| := by rw [hP_sum, hQ_sum]; ring
  · calc ∑ i ∈ S, max (P i) (Q i)
        = ∑ i ∈ S, (P i + Q i + |P i - Q i|) / 2 := Finset.sum_congr rfl fun i _ => hmax i
      _ = ((∑ i ∈ S, P i) + (∑ i ∈ S, Q i) + ∑ i ∈ S, |P i - Q i|) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 1 + (1 / 2 : ℝ) * ∑ i ∈ S, |P i - Q i| := by rw [hP_sum, hQ_sum]; ring

private lemma bretagnolle_huber_b32 {ι : Type*} (S : Finset ι) {P Q : ι → ℝ}
    (hP_nn : ∀ i ∈ S, 0 ≤ P i) (hP_sum : ∑ i ∈ S, P i = 1)
    (hQ_pos : ∀ i ∈ S, 0 < Q i) (hQ_sum : ∑ i ∈ S, Q i = 1) :
    Real.exp (-finKL S P Q) ≤ 1 - (finTV S P Q) ^ 2 ∧
    (1 / 2 : ℝ) * Real.exp (-finKL S P Q) ≤ 1 - finTV S P Q := by
  classical
  have hmm := sum_min_max_tv_b32 S hP_sum hQ_sum
  set Sp := S.filter (fun i => 0 < P i)
  have hSp_sum : ∑ i ∈ Sp, P i = 1 := by
    rw [← hP_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
    simp only [Sp, Finset.mem_filter, not_and, not_lt] at hni
    exact le_antisymm (hni hi) (hP_nn i hi)
  have hKL_eq : finKL S P Q = ∑ i ∈ Sp, P i * Real.log (P i / Q i) := by
    unfold finKL
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => 0 < P i)]
    have hzero : ∑ i ∈ S.filter (fun i => ¬ 0 < P i),
        (if P i = 0 then 0 else P i * Real.log (P i / Q i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, not_lt] at hi
      have h0 : P i = 0 := le_antisymm hi.2 (hP_nn i hi.1)
      simp [h0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hp : P i ≠ 0 := ne_of_gt (Finset.mem_filter.1 hi).2
    simp [hp]
  -- Step 1: Exponential Jensen on `Sp`: `exp(-(1/2) KL) ≤ ∑_{i ∈ Sp} √(P i * Q i)`.
  have hjensen : Real.exp (-(1 / 2 : ℝ) * finKL S P Q) ≤ ∑ i ∈ S, Real.sqrt (P i * Q i) := by
    have hconv := convexOn_exp.map_sum_le (t := Sp) (w := P)
      (p := fun i => (1 / 2 : ℝ) * Real.log (Q i / P i))
      (fun i hi => le_of_lt (Finset.mem_filter.1 hi).2) hSp_sum (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    have hlhs : ∑ i ∈ Sp, P i * ((1 / 2 : ℝ) * Real.log (Q i / P i)) =
        -(1 / 2 : ℝ) * finKL S P Q := by
      rw [hKL_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_filter.1 hi
      have hlog : Real.log (Q i / P i) = -Real.log (P i / Q i) := by
        rw [Real.log_div (ne_of_gt (hQ_pos i hi'.1)) (ne_of_gt hi'.2),
          Real.log_div (ne_of_gt hi'.2) (ne_of_gt (hQ_pos i hi'.1))]
        ring
      rw [hlog]; ring
    have hrhs : ∑ i ∈ Sp, P i * Real.exp ((1 / 2 : ℝ) * Real.log (Q i / P i)) =
        ∑ i ∈ Sp, Real.sqrt (P i * Q i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_filter.1 hi
      have hPpos := hi'.2
      have hQpos := hQ_pos i hi'.1
      have hsqrt_eq : Real.exp ((1 / 2 : ℝ) * Real.log (Q i / P i)) = Real.sqrt (Q i / P i) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hQpos hPpos), mul_comm]
      rw [hsqrt_eq]
      have h1 : P i * Real.sqrt (Q i / P i) = Real.sqrt ((P i) ^ 2 * (Q i / P i)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hPpos)]
      rw [h1]
      congr 1
      field_simp [ne_of_gt hPpos]
    have hsub : ∑ i ∈ Sp, Real.sqrt (P i * Q i) ≤ ∑ i ∈ S, Real.sqrt (P i * Q i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Real.sqrt_nonneg _
    rw [hlhs, hrhs] at hconv
    exact le_trans hconv hsub
  -- Step 2: Cauchy–Schwarz on `√(min P Q)` and `√(max P Q)`: `(∑ √(P Q))^2 ≤ (1 - TV)(1 + TV) = 1 - TV^2`.
  have hcs : (∑ i ∈ S, Real.sqrt (P i * Q i)) ^ 2 ≤ 1 - (finTV S P Q) ^ 2 := by
    have hprod : ∀ i ∈ S, Real.sqrt (P i * Q i) =
        Real.sqrt (min (P i) (Q i)) * Real.sqrt (max (P i) (Q i)) := fun i hi => by
      have hmn : 0 ≤ min (P i) (Q i) := le_min (hP_nn i hi) (le_of_lt (hQ_pos i hi))
      rw [← Real.sqrt_mul hmn]
      congr 1
      rcases le_total (P i) (Q i) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, mul_comm]
    rw [Finset.sum_congr rfl hprod]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun i => Real.sqrt (min (P i) (Q i))) (fun i => Real.sqrt (max (P i) (Q i)))
    have h1 : ∑ i ∈ S, (Real.sqrt (min (P i) (Q i))) ^ 2 = ∑ i ∈ S, min (P i) (Q i) :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (le_min (hP_nn i hi) (le_of_lt (hQ_pos i hi)))
    have h2 : ∑ i ∈ S, (Real.sqrt (max (P i) (Q i))) ^ 2 = ∑ i ∈ S, max (P i) (Q i) :=
      Finset.sum_congr rfl fun i hi =>
        Real.sq_sqrt (le_trans (le_of_lt (hQ_pos i hi)) (le_max_right _ _))
    rw [h1, h2, hmm.1, hmm.2] at hsq
    linarith
  -- Step 3: Square Jensen and combine with Cauchy–Schwarz.
  have hquad : Real.exp (-finKL S P Q) ≤ 1 - (finTV S P Q) ^ 2 := by
    have hexp_sq : Real.exp (-finKL S P Q) = (Real.exp (-(1 / 2 : ℝ) * finKL S P Q)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp_sq]
    exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hjensen 2) hcs
  -- Step 4: Since `TV ≤ 1`, `1 + TV ≤ 2`, giving `(1 / 2) * exp(-KL) ≤ 1 - TV`.
  have htv_le : finTV S P Q ≤ 1 := by
    unfold finTV
    have habs : ∑ i ∈ S, |P i - Q i| ≤ ∑ i ∈ S, (P i + Q i) :=
      Finset.sum_le_sum fun i hi => by
        have h1 : |P i - Q i| ≤ |P i| + |Q i| := abs_sub (P i) (Q i)
        rw [abs_of_nonneg (hP_nn i hi), abs_of_nonneg (le_of_lt (hQ_pos i hi))] at h1
        exact h1
    rw [Finset.sum_add_distrib, hP_sum, hQ_sum] at habs
    linarith
  have htv_nn : 0 ≤ finTV S P Q := by
    unfold finTV; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hlin : (1 / 2 : ℝ) * Real.exp (-finKL S P Q) ≤ 1 - finTV S P Q := by
    have hfac : 1 - (finTV S P Q) ^ 2 ≤ 2 * (1 - finTV S P Q) := by nlinarith
    linarith
  exact ⟨hquad, hlin⟩

/-- **`§1` (`[MC3]` — Universal Finite-State Bretagnolle–Huber Overlap Inequalities)**:
For ANY finite set `S : Finset ι` and ANY probability distributions `P, Q` on `S` (`Q > 0`):
1. Exact min/max TV identities `∑ min(P, Q) = 1 - TV(P, Q)` and `∑ max(P, Q) = 1 + TV(P, Q)`.
2. Exact Quadratic Bretagnolle–Huber Inequality: `Real.exp (-finKL S P Q) ≤ 1 - (finTV S P Q) ^ 2`.
3. Sharp Linear Bretagnolle–Huber Overlap (NO `2 / e` penalty):
   `(1 / 2 : ℝ) * Real.exp (-finKL S P Q) ≤ 1 - finTV S P Q`. -/
theorem universal_finite_state_bretagnolle_huber_overlap_inequalities
    {ι : Type*} (S : Finset ι) (P Q : ι → ℝ)
    (hP_nn : ∀ i ∈ S, 0 ≤ P i) (hP_sum : ∑ i ∈ S, P i = 1)
    (hQ_pos : ∀ i ∈ S, 0 < Q i) (hQ_sum : ∑ i ∈ S, Q i = 1) :
    (∑ i ∈ S, min (P i) (Q i) = 1 - finTV S P Q) ∧
    (∑ i ∈ S, max (P i) (Q i) = 1 + finTV S P Q) ∧
    Real.exp (-finKL S P Q) ≤ 1 - (finTV S P Q) ^ 2 ∧
    (1 / 2 : ℝ) * Real.exp (-finKL S P Q) ≤ 1 - finTV S P Q := by
  have h1 := sum_min_max_tv_b32 S hP_sum hQ_sum
  have h2 := bretagnolle_huber_b32 S hP_nn hP_sum hQ_pos hQ_sum
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! ### §2: Formal Barrier `#49` — Exact `3`-Line Telescoping Corridor Identity & Unconditional `1`-Step Foster–Lyapunov Obstruction (`[MB3]`) -/

private lemma prod_pDblT_telescoping_b32 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L)
    (t : ℕ) :
    ∏ r ∈ Finset.range t, pDblT γ L ((dbl3 L)^[r] u) =
      ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * perronZ γ L ((dbl3 L)^[t] u) / perronZ γ L u := by
  induction t with
  | zero =>
    simp only [Finset.prod_range_zero, pow_zero, Function.iterate_zero_apply, one_mul]
    exact (div_self (ne_of_gt (perronZ_pos_b32 hL γ hu))).symm
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    unfold pDblT
    rw [Function.iterate_succ_apply', pow_succ]
    have hzn := ne_of_gt (perronZ_pos_b32 hL γ (dbl3_iterate_mem_U3_b32 hL hu n))
    have hzu := ne_of_gt (perronZ_pos_b32 hL γ hu)
    have hh := ne_of_gt (h3_pos_b32 γ)
    field_simp [hzn, hzu, hh]

private lemma minus_one_mem_U3_b32 {L : ℕ} (hL : 1 ≤ L) : 3 ^ L - 1 ∈ U3 L := by
  rw [mem_U3_iff_b32]
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b32 hL
  have hpos := pow_three_pos_b32 (L - 1)
  refine ⟨by omega, ?_⟩
  have hsub : 3 ^ L - 1 = 3 * (3 ^ (L - 1) - 1) + 2 := by omega
  omega

private lemma minus_one_mem_Act3_b32 {L : ℕ} (hL : 2 ≤ L) : 3 ^ L - 1 ∈ Act3 L := by
  rw [mem_Act3_iff_b32]
  have h3L : 3 ^ L = 9 * 3 ^ (L - 2) := by
    have h1 : L = 2 + (L - 2) := by omega
    conv_lhs => rw [h1, pow_add]; norm_num
  have hpos := pow_three_pos_b32 (L - 2)
  refine ⟨by omega, ?_⟩
  right
  have hsub : 3 ^ L - 1 = 9 * (3 ^ (L - 2) - 1) + 8 := by omega
  omega

private lemma oddBase3_minus_one_b32 {L : ℕ} (hL : 2 ≤ L) :
    oddBase3 L (3 ^ L - 1) = 3 ^ (L - 1) - 1 := by
  unfold oddBase3
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b32 (by omega)
  have hpos := pow_three_pos_b32 (L - 1)
  have hdiv : (2 * (3 ^ L - 1) - 1) / 3 = 3 ^ (L - 1) + (3 ^ (L - 1) - 1) := by omega
  rw [hdiv, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma oddLift3_minus_one_two_b32 {L : ℕ} (hL : 2 ≤ L) :
    oddLift3 L (3 ^ L - 1) 2 = 3 ^ L - 1 := by
  unfold oddLift3
  rw [oddBase3_minus_one_b32 hL]
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b32 (by omega)
  have hpos := pow_three_pos_b32 (L - 1)
  omega

private lemma fullA_nonneg_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {f : ℕ → ℝ}
    (hf : ∀ w ∈ U3 L, 0 ≤ f w) {u : ℕ} (hu : u ∈ U3 L) :
    0 ≤ fullA γ L f u := by
  unfold fullA
  split_ifs with hact
  · have hu_act : u ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hu).1, hact⟩
    exact mul_nonneg (le_of_lt (one_sub_p0_pos_b32 γ))
      (add_nonneg (add_nonneg (hf _ (oddLift3_mem_U3_b32 hL hu_act (by norm_num)))
        (hf _ (oddLift3_mem_U3_b32 hL hu_act (by norm_num))))
        (hf _ (oddLift3_mem_U3_b32 hL hu_act (by norm_num))))
  · exact le_rfl

private lemma fullMZ_corridor_lower_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {V : ℕ → ℝ}
    (hV : ∀ w ∈ U3 L, 0 ≤ V w) {t : ℕ} (ht : t < 2 * 3 ^ (L - 1)) :
    let u_t := (half3 L)^[t] (3 ^ L - 1)
    u_t ∈ U3 L ∧ (dbl3 L)^[t] u_t = 3 ^ L - 1 ∧
    (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
        (((2 : ℝ) ^ (-γ) / h3 γ) ^ t * perronZ γ L (3 ^ L - 1) / perronZ γ L u_t) *
        V (3 ^ L - 1) ≤ fullMZ γ L V u_t ∧
    (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
        (∏ r ∈ Finset.range t, pDblT γ L ((dbl3 L)^[r] u_t)) * V (3 ^ L - 1) ≤
      fullMZ γ L V u_t := by
  dsimp only
  set u_t := (half3 L)^[t] (3 ^ L - 1)
  have hm1_U : 3 ^ L - 1 ∈ U3 L := minus_one_mem_U3_b32 (by omega)
  have hm1_A : 3 ^ L - 1 ∈ Act3 L := minus_one_mem_Act3_b32 hL
  have hut_U : u_t ∈ U3 L := half3_iterate_mem_U3_b32 (by omega) hm1_U t
  have hdbl_t : (dbl3 L)^[t] u_t = 3 ^ L - 1 := dbl3_iterate_half3_iterate_b32 (by omega) hm1_U t
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hP_pos : 0 < P := by positivity
  have hp0_pos : 0 < p0 := p0_pos_b32 γ
  have hp0_pow_lt : p0 ^ P < 1 := pow_lt_one₀ (le_of_lt hp0_pos) (p0_lt_one_b32 γ) (ne_of_gt hP_pos)
  have hden_pos : 0 < 1 - p0 ^ P := sub_pos.2 hp0_pow_lt
  have hden_le : 1 - p0 ^ P ≤ 1 := by linarith [pow_nonneg (le_of_lt hp0_pos) P]
  have hinv_ge : 1 ≤ 1 / (1 - p0 ^ P) := (one_le_div hden_pos).2 hden_le
  have hzf_nn : ∀ w ∈ U3 L, 0 ≤ perronZ γ L w * V w := fun w hw =>
    mul_nonneg (le_of_lt (perronZ_pos_b32 (by omega) γ hw)) (hV w hw)
  have hterm_le : p0 ^ t * fullA γ L (fun w => perronZ γ L w * V w) ((dbl3 L)^[t] u_t) ≤
      ∑ r ∈ Finset.range P, p0 ^ r * fullA γ L (fun w => perronZ γ L w * V w) ((dbl3 L)^[r] u_t) :=
    Finset.single_le_sum (f := fun r => p0 ^ r * fullA γ L (fun w => perronZ γ L w * V w) ((dbl3 L)^[r] u_t))
      (fun r _ => mul_nonneg (pow_nonneg (le_of_lt hp0_pos) r)
        (fullA_nonneg_b32 hL γ hzf_nn (dbl3_iterate_mem_U3_b32 (by omega) hut_U r)))
      (Finset.mem_range.2 ht)
  have hA_ge : (1 - p0) * (perronZ γ L (3 ^ L - 1) * V (3 ^ L - 1)) ≤
      fullA γ L (fun w => perronZ γ L w * V w) (3 ^ L - 1) := by
    unfold fullA
    have h9 : (3 ^ L - 1) % 9 = 2 ∨ (3 ^ L - 1) % 9 = 8 := (mem_Act3_iff_b32.1 hm1_A).2
    simp only [h9, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (one_sub_p0_pos_b32 γ))
    have h0 := hzf_nn _ (oddLift3_mem_U3_b32 hL hm1_A (r := 0) (by norm_num))
    have h1 := hzf_nn _ (oddLift3_mem_U3_b32 hL hm1_A (r := 1) (by norm_num))
    rw [oddLift3_minus_one_two_b32 hL]
    linarith
  have hR0_ge : p0 ^ t * ((1 - p0) * (perronZ γ L (3 ^ L - 1) * V (3 ^ L - 1))) ≤
      fullR0 γ L (fun w => perronZ γ L w * V w) u_t := by
    unfold fullR0
    have hsum_nn : 0 ≤ p0 ^ t * ((1 - p0) * (perronZ γ L (3 ^ L - 1) * V (3 ^ L - 1))) :=
      mul_nonneg (pow_nonneg (le_of_lt hp0_pos) t)
        (mul_nonneg (le_of_lt (one_sub_p0_pos_b32 γ)) (hzf_nn _ hm1_U))
    calc p0 ^ t * ((1 - p0) * (perronZ γ L (3 ^ L - 1) * V (3 ^ L - 1)))
        = 1 * (p0 ^ t * ((1 - p0) * (perronZ γ L (3 ^ L - 1) * V (3 ^ L - 1)))) := (one_mul _).symm
      _ ≤ (1 / (1 - p0 ^ P)) * (p0 ^ t * fullA γ L (fun w => perronZ γ L w * V w) ((dbl3 L)^[t] u_t)) := by
            rw [hdbl_t]
            exact mul_le_mul hinv_ge (mul_le_mul_of_nonneg_left hA_ge (pow_nonneg (le_of_lt hp0_pos) t))
              hsum_nn (by positivity)
      _ ≤ (1 / (1 - p0 ^ P)) *
            ∑ r ∈ Finset.range P, p0 ^ r * fullA γ L (fun w => perronZ γ L w * V w) ((dbl3 L)^[r] u_t) :=
            mul_le_mul_of_nonneg_left hterm_le (by positivity)
  have hmain : (1 - p0) * (p0 ^ t * perronZ γ L (3 ^ L - 1) / perronZ γ L u_t) * V (3 ^ L - 1) ≤
      fullMZ γ L V u_t := by
    unfold fullMZ
    have hzu_pos := perronZ_pos_b32 (by omega) γ hut_U
    have hrew : (1 - p0) * (p0 ^ t * perronZ γ L (3 ^ L - 1) / perronZ γ L u_t) * V (3 ^ L - 1) =
        p0 ^ t * ((1 - p0) * (perronZ γ L (3 ^ L - 1) * V (3 ^ L - 1))) / perronZ γ L u_t := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hR0_ge (le_of_lt hzu_pos)
  have htele := prod_pDblT_telescoping_b32 (by omega : 1 ≤ L) γ hut_U t
  rw [hdbl_t] at htele
  refine ⟨hut_U, hdbl_t, hmain, ?_⟩
  rw [htele]
  exact hmain

private lemma perronZ_minus_one_ge_pow_b32 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    (((3 : ℝ) / 2) ^ γ / h3 γ) ^ (L - 1) * perronZ γ 1 2 ≤ perronZ γ L (3 ^ L - 1) := by
  induction L with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have hrm : 1 ≤ r + 1 := by omega
      have hih := ih hrm
      have hL2 : 2 ≤ r + 2 := by omega
      have hm1_U := minus_one_mem_U3_b32 (by omega : 1 ≤ r + 2)
      have hm1_A := minus_one_mem_Act3_b32 hL2
      have heig := perronZ_eigen_b32 hL2 γ hm1_U
      simp only [(mem_Act3_iff_b32.1 hm1_A).2, ↓reduceIte, oddBase3_minus_one_b32 hL2] at heig
      have hstep : (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (r + 1) (3 ^ (r + 1) - 1) ≤
          perronZ γ (r + 2) (3 ^ (r + 2) - 1) := by
        have hnn : 0 ≤ ((2 : ℝ) ^ (-γ) / h3 γ) * perronZ γ (r + 2) (dbl3 (r + 2) (3 ^ (r + 2) - 1)) :=
          mul_nonneg (le_of_lt (p0_pos_b32 γ))
            (le_of_lt (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hm1_U)))
        have : r + 2 - 1 = r + 1 := by omega
        rw [this] at heig
        linarith
      have hpow : (((3 : ℝ) / 2) ^ γ / h3 γ) ^ (r + 2 - 1) * perronZ γ 1 2 =
          (((3 : ℝ) / 2) ^ γ / h3 γ) * ((((3 : ℝ) / 2) ^ γ / h3 γ) ^ (r + 1 - 1) * perronZ γ 1 2) := by
        have h1 : r + 2 - 1 = (r + 1 - 1) + 1 := by omega
        rw [h1, pow_succ]; ring
      rw [hpow]
      have h32_nn : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ γ / h3 γ := le_of_lt (div_pos (by positivity) (h3_pos_b32 γ))
      exact le_trans (mul_le_mul_of_nonneg_left hih h32_nn) hstep

private lemma three_p_gt_one_iff_b32 (γ : ℝ) :
    1 < ((3 : ℝ) / 2) ^ γ / h3 γ ↔ (3 : ℝ) / 2 < (3 : ℝ) ^ γ := by
  have hh := h3_pos_b32 γ
  rw [one_lt_div hh]
  have hh3 : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
  rw [hh3]
  have hmul : ((3 : ℝ) / 2) ^ γ = (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
  rw [hmul]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := by positivity
  constructor <;> intro h <;> nlinarith

private lemma perronZ_minus_one_unbounded_b32 {γ : ℝ} (hγ : (3 : ℝ) / 2 < (3 : ℝ) ^ γ) :
    ∀ M : ℝ, ∃ L0 : ℕ, 2 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → M < perronZ γ L (3 ^ L - 1) := by
  intro M
  set r : ℝ := ((3 : ℝ) / 2) ^ γ / h3 γ
  have hr : 1 < r := (three_p_gt_one_iff_b32 γ).2 hγ
  have hz1 : 0 < perronZ γ 1 2 := perronZ_pos_b32 (by omega) γ (by rw [mem_U3_iff_b32]; norm_num)
  have harch : ∃ N : ℕ, M / perronZ γ 1 2 < r ^ N := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((M / perronZ γ 1 2) / (r - 1))
    refine ⟨N, ?_⟩
    have hbern : 1 + (N : ℝ) * (r - 1) ≤ r ^ N := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) N
      simpa using this
    have hr1 : 0 < r - 1 := sub_pos.2 hr
    have hmul := (div_lt_iff₀ hr1).1 hN
    linarith
  obtain ⟨N, hN⟩ := harch
  refine ⟨N + 2, by omega, fun L hL => ?_⟩
  have hpow_le : r ^ N ≤ r ^ (L - 1) := pow_le_pow_right₀ (le_of_lt hr) (by omega)
  have h1 : M < r ^ (L - 1) * perronZ γ 1 2 := by
    have h2 : M < r ^ N * perronZ γ 1 2 := (div_lt_iff₀ hz1).1 hN
    nlinarith
  exact lt_of_lt_of_le h1 (perronZ_minus_one_ge_pow_b32 (by omega) γ)

private lemma v3PlusOneCap_minus_one_b32 (L : ℕ) : v3PlusOneCap L (3 ^ L - 1) = L := by
  unfold v3PlusOneCap
  have hpos : 1 ≤ 3 ^ L := pow_three_pos_b32 L
  rw [Nat.sub_add_cancel hpos]
  apply le_antisymm
  · refine Finset.sup_le fun k hk => ?_
    simp only [Finset.mem_range] at hk
    split_ifs <;> omega
  · have hmem : L ∈ Finset.range (L + 1) := Finset.mem_range.2 (by omega)
    have hge := Finset.le_sup (f := fun k => if 3 ^ k ∣ 3 ^ L then k else 0) hmem
    simpa using hge

private lemma half3_minus_one_eq_b32 (L : ℕ) :
    half3 L (3 ^ L - 1) = (3 ^ L - 1) / 2 := by
  unfold half3 halfModOdd
  have hodd := pow_three_odd_b32 L
  have hpos := pow_three_pos_b32 L
  have heven : (3 ^ L - 1) % 2 = 0 := by omega
  simp [heven]

private lemma v3PlusOneCap_u1_eq_zero_b32 {L : ℕ} (hL : 1 ≤ L) :
    v3PlusOneCap L (half3 L (3 ^ L - 1)) = 0 := by
  rw [half3_minus_one_eq_b32 L]
  unfold v3PlusOneCap
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b32 hL
  have hodd := pow_three_odd_b32 L
  have hpos := pow_three_pos_b32 L
  have hnot3 : ¬ 3 ∣ ((3 ^ L - 1) / 2 + 1) := by omega
  have hall : ∀ k ∈ Finset.range (L + 1), (if 3 ^ k ∣ ((3 ^ L - 1) / 2 + 1) then k else 0) = 0 := by
    intro k _
    cases k with
    | zero => simp
    | succ m =>
      have h3d : 3 ∣ 3 ^ (m + 1) := ⟨3 ^ m, by rw [pow_succ']⟩
      have hnd : ¬ 3 ^ (m + 1) ∣ ((3 ^ L - 1) / 2 + 1) := fun h => hnot3 (dvd_trans h3d h)
      simp [hnd]
  exact le_antisymm (Finset.sup_le fun k hk => by rw [hall k hk]) (Nat.zero_le _)

private lemma u1_inactive_and_z_eq_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    let u1 := half3 L (3 ^ L - 1)
    u1 ∈ U3 L ∧ ¬ (u1 % 9 = 2 ∨ u1 % 9 = 8) ∧
    perronZ γ L u1 = ((2 : ℝ) ^ (-γ) / h3 γ) * perronZ γ L (3 ^ L - 1) := by
  dsimp only
  have hm1_U := minus_one_mem_U3_b32 (by omega : 1 ≤ L)
  have hu1_U := mem_U3_half3_b32 (by omega : 1 ≤ L) hm1_U
  have hdbl := dbl3_half3_b32 (mem_U3_iff_b32.1 hm1_U).1
  have h3L : 3 ^ L = 9 * 3 ^ (L - 2) := by
    have h1 : L = 2 + (L - 2) := by omega
    conv_lhs => rw [h1, pow_add]; norm_num
  have hpos := pow_three_pos_b32 (L - 2)
  have hmod9 : (2 * half3 L (3 ^ L - 1)) % 9 = 8 := by
    have h1 : (2 * half3 L (3 ^ L - 1)) % 3 ^ L % 9 = (2 * half3 L (3 ^ L - 1)) % 9 :=
      Nat.mod_mod_of_dvd _ ⟨3 ^ (L - 2), h3L⟩
    have h2 : (3 ^ L - 1) % 9 = 8 := by
      have : 3 ^ L - 1 = 9 * (3 ^ (L - 2) - 1) + 8 := by omega
      omega
    rw [← h1]
    have : dbl3 L (half3 L (3 ^ L - 1)) % 9 = 8 := by rw [hdbl, h2]
    exact this
  have hnotact : ¬ (half3 L (3 ^ L - 1) % 9 = 2 ∨ half3 L (3 ^ L - 1) % 9 = 8) := by omega
  have heig := perronZ_eigen_b32 hL γ hu1_U
  simp only [hnotact, ↓reduceIte, hdbl] at heig
  exact ⟨hu1_U, hnotact, sub_eq_zero.1 heig⟩

private lemma u5_corridor_upper_b32 {L : ℕ} (hL : 3 ≤ L) (γ : ℝ) :
    let p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
    perronZ γ L ((half3 L)^[5] (3 ^ L - 1)) ≤ p0 ^ 4 * (1 + p0) * perronZ γ L (3 ^ L - 1) := by
  dsimp only
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hm1_U := minus_one_mem_U3_b32 (by omega : 1 ≤ L)
  have h3L : 3 ^ L = 9 * 3 ^ (L - 2) := by
    have h1 : L = 2 + (L - 2) := by omega
    conv_lhs => rw [h1, pow_add]; norm_num
  have hpos2 := pow_three_pos_b32 (L - 2)
  have hmod9_step : ∀ k : ℕ, (2 * (((half3 L)^[k + 1] (3 ^ L - 1)) % 9)) % 9 =
      ((half3 L)^[k] (3 ^ L - 1)) % 9 := by
    intro k
    have hk_U := half3_iterate_mem_U3_b32 (by omega : 1 ≤ L) hm1_U k
    have hdbl : dbl3 L ((half3 L)^[k + 1] (3 ^ L - 1)) = (half3 L)^[k] (3 ^ L - 1) := by
      rw [Function.iterate_succ_apply']
      exact dbl3_half3_b32 (mem_U3_iff_b32.1 hk_U).1
    have h1 : (2 * ((half3 L)^[k + 1] (3 ^ L - 1))) % 3 ^ L % 9 =
        (2 * ((half3 L)^[k + 1] (3 ^ L - 1))) % 9 :=
      Nat.mod_mod_of_dvd _ ⟨3 ^ (L - 2), h3L⟩
    have h2 : (2 * (((half3 L)^[k + 1] (3 ^ L - 1)) % 9)) % 9 =
        (2 * ((half3 L)^[k + 1] (3 ^ L - 1))) % 9 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h2, ← h1]
    exact congrArg (· % 9) hdbl
  have hm0 : ((half3 L)^[0] (3 ^ L - 1)) % 9 = 8 := by
    simp only [Function.iterate_zero_apply]
    have : 3 ^ L - 1 = 9 * (3 ^ (L - 2) - 1) + 8 := by omega
    omega
  have hm1 : ((half3 L)^[1] (3 ^ L - 1)) % 9 = 4 := by
    have h := hmod9_step 0; rw [hm0] at h
    change (2 * (((half3 L)^[1] (3 ^ L - 1)) % 9)) % 9 = 8 at h
    have hl := Nat.mod_lt ((half3 L)^[1] (3 ^ L - 1)) (by norm_num : 0 < 9); omega
  have hm2 : ((half3 L)^[2] (3 ^ L - 1)) % 9 = 2 := by
    have h := hmod9_step 1; rw [hm1] at h
    change (2 * (((half3 L)^[2] (3 ^ L - 1)) % 9)) % 9 = 4 at h
    have hl := Nat.mod_lt ((half3 L)^[2] (3 ^ L - 1)) (by norm_num : 0 < 9); omega
  have hm3 : ((half3 L)^[3] (3 ^ L - 1)) % 9 = 1 := by
    have h := hmod9_step 2; rw [hm2] at h
    change (2 * (((half3 L)^[3] (3 ^ L - 1)) % 9)) % 9 = 2 at h
    have hl := Nat.mod_lt ((half3 L)^[3] (3 ^ L - 1)) (by norm_num : 0 < 9); omega
  have hm4 : ((half3 L)^[4] (3 ^ L - 1)) % 9 = 5 := by
    have h := hmod9_step 3; rw [hm3] at h
    change (2 * (((half3 L)^[4] (3 ^ L - 1)) % 9)) % 9 = 1 at h
    have hl := Nat.mod_lt ((half3 L)^[4] (3 ^ L - 1)) (by norm_num : 0 < 9); omega
  have hm5 : ((half3 L)^[5] (3 ^ L - 1)) % 9 = 7 := by
    have h := hmod9_step 4; rw [hm4] at h
    change (2 * (((half3 L)^[5] (3 ^ L - 1)) % 9)) % 9 = 5 at h
    have hl := Nat.mod_lt ((half3 L)^[5] (3 ^ L - 1)) (by norm_num : 0 < 9); omega
  have hstep_inact : ∀ k : ℕ, ¬ (((half3 L)^[k + 1] (3 ^ L - 1)) % 9 = 2 ∨
      ((half3 L)^[k + 1] (3 ^ L - 1)) % 9 = 8) →
      perronZ γ L ((half3 L)^[k + 1] (3 ^ L - 1)) = p0 * perronZ γ L ((half3 L)^[k] (3 ^ L - 1)) := by
    intro k hn
    have hu := half3_iterate_mem_U3_b32 (by omega : 1 ≤ L) hm1_U (k + 1)
    have hk_U := half3_iterate_mem_U3_b32 (by omega : 1 ≤ L) hm1_U k
    have hdbl : dbl3 L ((half3 L)^[k + 1] (3 ^ L - 1)) = (half3 L)^[k] (3 ^ L - 1) := by
      rw [Function.iterate_succ_apply']
      exact dbl3_half3_b32 (mem_U3_iff_b32.1 hk_U).1
    have heig := perronZ_eigen_b32 (by omega : 2 ≤ L) γ hu
    simp only [hn, ↓reduceIte, hdbl] at heig
    exact sub_eq_zero.1 heig
  have hz1 : perronZ γ L ((half3 L)^[1] (3 ^ L - 1)) = p0 * perronZ γ L (3 ^ L - 1) := by
    simpa using hstep_inact 0 (by rw [hm1]; omega)
  have hz3 := hstep_inact 2 (by rw [hm3]; omega)
  have hz4 := hstep_inact 3 (by rw [hm4]; omega)
  have hz5 := hstep_inact 4 (by rw [hm5]; omega)
  -- Now evaluate `u_2` (`oddBase3 L u_2 = half3 (L - 1) (3 ^ (L - 1) - 1)`!).
  have hu2_U := half3_iterate_mem_U3_b32 (by omega : 1 ≤ L) hm1_U 2
  have hu1_U := half3_iterate_mem_U3_b32 (by omega : 1 ≤ L) hm1_U 1
  have hdbl_u2 : dbl3 L ((half3 L)^[2] (3 ^ L - 1)) = (half3 L)^[1] (3 ^ L - 1) := by
    rw [Function.iterate_succ_apply']
    exact dbl3_half3_b32 (mem_U3_iff_b32.1 hu1_U).1
  have hob_u2 : oddBase3 L ((half3 L)^[2] (3 ^ L - 1)) = half3 (L - 1) (3 ^ (L - 1) - 1) := by
    have hu1_eq : (half3 L)^[1] (3 ^ L - 1) = (3 ^ L - 1) / 2 := by
      simpa using half3_minus_one_eq_b32 L
    have h3L_eq : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b32 (by omega)
    have hodd_Lm1 := pow_three_odd_b32 (L - 1)
    have hpos_Lm1 := pow_three_pos_b32 (L - 1)
    have hu2_lt : (half3 L)^[2] (3 ^ L - 1) < 3 ^ L := (mem_U3_iff_b32.1 hu2_U).1
    have hdbl2 : (2 * ((half3 L)^[2] (3 ^ L - 1))) % 3 ^ L = (3 ^ L - 1) / 2 := by
      rw [← hu1_eq]; exact hdbl_u2
    have hcase : 2 * ((half3 L)^[2] (3 ^ L - 1)) = (3 ^ L - 1) / 2 ∨
        2 * ((half3 L)^[2] (3 ^ L - 1)) = 3 ^ L + (3 ^ L - 1) / 2 := by
      by_cases hlt : 2 * ((half3 L)^[2] (3 ^ L - 1)) < 3 ^ L
      · left; rwa [Nat.mod_eq_of_lt hlt] at hdbl2
      · right
        have hlt2 : 2 * ((half3 L)^[2] (3 ^ L - 1)) - 3 ^ L < 3 ^ L := by omega
        have hmod : (2 * ((half3 L)^[2] (3 ^ L - 1))) % 3 ^ L =
            2 * ((half3 L)^[2] (3 ^ L - 1)) - 3 ^ L := by
          have h1 : 2 * ((half3 L)^[2] (3 ^ L - 1)) =
              (2 * ((half3 L)^[2] (3 ^ L - 1)) - 3 ^ L) + 3 ^ L := by omega
          conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod] at hdbl2; omega
    rw [half3_minus_one_eq_b32 (L - 1)]
    unfold oddBase3
    rcases hcase with h0 | h1
    · have hdiv : (2 * ((half3 L)^[2] (3 ^ L - 1)) - 1) / 3 = (3 ^ (L - 1) - 1) / 2 := by omega
      rw [hdiv, Nat.mod_eq_of_lt (by omega)]
    · have hdiv : (2 * ((half3 L)^[2] (3 ^ L - 1)) - 1) / 3 =
          3 ^ (L - 1) + (3 ^ (L - 1) - 1) / 2 := by omega
      rw [hdiv, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have heig2 := perronZ_eigen_b32 (by omega : 2 ≤ L) γ hu2_U
  simp only [Or.inl hm2, ↓reduceIte, hdbl_u2, hob_u2] at heig2
  have hu1_Lm1 := (u1_inactive_and_z_eq_b32 (by omega : 2 ≤ L - 1) γ).2.2
  rw [hu1_Lm1, hz1] at heig2
  have hstep_m1 : (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (L - 1) (3 ^ (L - 1) - 1) ≤
      perronZ γ L (3 ^ L - 1) := by
    have heig_m1 := perronZ_eigen_b32 (by omega : 2 ≤ L) γ hm1_U
    simp only [(mem_Act3_iff_b32.1 (minus_one_mem_Act3_b32 (by omega : 2 ≤ L))).2, ↓reduceIte,
      oddBase3_minus_one_b32 (by omega : 2 ≤ L)] at heig_m1
    have hnn : 0 ≤ p0 * perronZ γ L (dbl3 L (3 ^ L - 1)) :=
      mul_nonneg (le_of_lt (p0_pos_b32 γ))
        (le_of_lt (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hm1_U)))
    linarith
  have hz2_le : perronZ γ L ((half3 L)^[2] (3 ^ L - 1)) ≤
      p0 * (1 + p0) * perronZ γ L (3 ^ L - 1) := by
    have hz2_eq : perronZ γ L ((half3 L)^[2] (3 ^ L - 1)) =
        p0 ^ 2 * perronZ γ L (3 ^ L - 1) +
          p0 * ((((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (L - 1) (3 ^ (L - 1) - 1)) := by
      have h1 : perronZ γ L ((half3 L)^[2] (3 ^ L - 1)) =
          p0 * (p0 * perronZ γ L (3 ^ L - 1)) +
            (((3 : ℝ) / 2) ^ γ / h3 γ) * (p0 * perronZ γ (L - 1) (3 ^ (L - 1) - 1)) := by
        linarith
      linarith
    rw [hz2_eq]
    have := mul_le_mul_of_nonneg_left hstep_m1 (le_of_lt (p0_pos_b32 γ))
    linarith
  rw [hz5, hz4, hz3]
  have hp0_nn : 0 ≤ p0 ^ 3 := pow_nonneg (le_of_lt (p0_pos_b32 γ)) 3
  have h1 := mul_le_mul_of_nonneg_left hz2_le hp0_nn
  linarith

private lemma gamma_ge_four_fifths_barrier49_conds_b32 {γ : ℝ} (hγ0 : (4 / 5 : ℝ) ≤ γ) :
    (3 : ℝ) / 2 < (3 : ℝ) ^ γ ∧
    let p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
    p0 ^ 3 * (1 + p0) ^ 2 < 1 - p0 := by
  have h3_gt : (3 : ℝ) / 2 < (3 : ℝ) ^ γ := by
    have hpow : ((3 : ℝ) / 2) ^ (5 : ℝ) < ((3 : ℝ) ^ γ) ^ (5 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hle : (3 : ℝ) ^ (4 : ℝ) ≤ (3 : ℝ) ^ (γ * 5) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hlt : ((3 : ℝ) / 2) ^ (5 : ℝ) < (3 : ℝ) ^ (4 : ℝ) := by norm_num
      exact lt_of_lt_of_le hlt hle
    by_contra hge
    have hle := le_of_not_gt hge
    have hle5 : ((3 : ℝ) ^ γ) ^ (5 : ℝ) ≤ ((3 : ℝ) / 2) ^ (5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hle (by norm_num)
    linarith
  have hp0_eq : (2 : ℝ) ^ (-γ) / h3 γ = 1 / (1 + (3 : ℝ) ^ (γ - 1)) := by
    have hh3 : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
    rw [hh3]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := by positivity
    have h32 : ((3 : ℝ) / 2) ^ γ / 3 = (2 : ℝ) ^ (-γ) * (3 : ℝ) ^ (γ - 1) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num),
        Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
      ring
    rw [h32]
    have h1 : (2 : ℝ) ^ (-γ) + (2 : ℝ) ^ (-γ) * (3 : ℝ) ^ (γ - 1) =
        (2 : ℝ) ^ (-γ) * (1 + (3 : ℝ) ^ (γ - 1)) := by ring
    rw [h1]
    have hden : 1 + (3 : ℝ) ^ (γ - 1) ≠ 0 := ne_of_gt (by positivity)
    field_simp [ne_of_gt h2pos, hden]
  have h3gm1 : (11 / 14 : ℝ) < (3 : ℝ) ^ (γ - 1) := by
    have hpow : ((11 / 14 : ℝ)) ^ (5 : ℝ) < ((3 : ℝ) ^ (γ - 1)) ^ (5 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hle : (3 : ℝ) ^ (-1 : ℝ) ≤ (3 : ℝ) ^ ((γ - 1) * 5) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hlt : ((11 / 14 : ℝ)) ^ (5 : ℝ) < (3 : ℝ) ^ (-1 : ℝ) := by norm_num
      exact lt_of_lt_of_le hlt hle
    by_contra hge
    have hle := le_of_not_gt hge
    have hle5 : ((3 : ℝ) ^ (γ - 1)) ^ (5 : ℝ) ≤ ((11 / 14 : ℝ)) ^ (5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hle (by norm_num)
    linarith
  have hp0_le : (2 : ℝ) ^ (-γ) / h3 γ ≤ 14 / 25 := by
    rw [hp0_eq, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (3 : ℝ) ^ (γ - 1))]
    linarith
  have hp0_nn : 0 ≤ (2 : ℝ) ^ (-γ) / h3 γ := le_of_lt (p0_pos_b32 γ)
  refine ⟨h3_gt, ?_⟩
  dsimp only
  set p0 := (2 : ℝ) ^ (-γ) / h3 γ
  have hpoly : p0 ^ 3 * (1 + p0) ^ 2 + p0 ≤ (14 / 25 : ℝ) ^ 3 * (1 + 14 / 25) ^ 2 + 14 / 25 := by
    have h1 : p0 ^ 3 ≤ (14 / 25 : ℝ) ^ 3 := pow_le_pow_left₀ hp0_nn hp0_le 3
    have h2 : (1 + p0) ^ 2 ≤ (1 + 14 / 25 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
    linarith
  have hnum : (14 / 25 : ℝ) ^ 3 * (1 + 14 / 25) ^ 2 + 14 / 25 < 1 := by norm_num
  linarith

/-- **`§2` (`[MB3]` — Formal Barrier `#49`: Exact `3`-Line Telescoping Corridor Identity & Unconditional `1`-Step Foster–Lyapunov Obstruction on `M_{z, L}`)**:
1. Exact `3`-line telescoping identity along ANY doubling orbit (`∀ L ≥ 1, ∀ γ : ℝ, ∀ u ∈ U3 L, ∀ t : ℕ`):
   `∏ r ∈ Finset.range t, pDblT γ L ((dbl3 L)^[r] u) = p_0 ^ t * perronZ γ L ((dbl3 L)^[t] u) / perronZ γ L u`.
2. Exact `-1` backward doubling corridor transition lower bound (`∀ L ≥ 2, ∀ γ : ℝ, ∀ V ≥ 0, ∀ t < 2 * 3 ^ (L - 1)`):
   `fullMZ γ L V u_t ≥ (1 - p_0) * (p_0 ^ t * perronZ γ L (3 ^ L - 1) / perronZ γ L u_t) * V (3 ^ L - 1)`.
3. Exact exponential `-1` growth `perronZ γ L (3 ^ L - 1) ≥ ((3 / 2) ^ γ / h3 γ) ^ (L - 1) * perronZ γ 1 2`
   (diverging exponentially whenever `3 ^ γ > 3 / 2`).
4. **Unconditional Barrier `#49A` (100% ALL `v_3(u + 1)`-Potentials Killed — ALL `γ, λ, b : ℝ`!)**:
   For ANY unbounded nonnegative `f : ℕ → ℝ` (including `f m = c ^ m` for EVERY `c > 1`), NO uniform
   `1`-step Foster–Lyapunov drift `fullMZ γ L (f ∘ v3PlusOneCap L) u ≤ λ * f (v3PlusOneCap L u) + b` exists.
5. **Unconditional Barrier `#49B` (100% Linear & Superlinear `z_L ^ β` Potentials Killed at `u_5`)**:
   `perronZ γ L ((half3 L)^[5] (3 ^ L - 1)) ≤ p_0 ^ 4 * (1 + p_0) * perronZ γ L (3 ^ L - 1)` (`∀ L ≥ 3, γ : ℝ`),
   killing ALL `V_L = z_L ^ β` (`β ≥ 1`) for EVERY `λ ≤ 1, b : ℝ` whenever `3 ^ γ > 3 / 2` and
   `p_0 ^ 3 * (1 + p_0) ^ 2 < 1 - p_0` — proved unconditionally for ALL `γ ≥ 4 / 5`!
6. **General Barrier `#49C` (ALL Unbounded Monotone `f (z_L)` — Including `z_L ^ β` (`β > 0`) & `log (1 + z_L)`)**:
   Under any bounded-corridor witness sequence `(c_0, C_0)`, NO `λ ≥ 0, b : ℝ` satisfies uniform
   `1`-step Foster–Lyapunov drift `fullMZ γ L (f ∘ perronZ γ L) u ≤ λ * f (perronZ γ L u) + b`. -/
theorem formal_barrier_49_telescoping_corridor_and_foster_lyapunov_obstruction :
    (∀ (L : ℕ) (γ : ℝ) (u : ℕ) (t : ℕ), 1 ≤ L → u ∈ U3 L →
      ∏ r ∈ Finset.range t, pDblT γ L ((dbl3 L)^[r] u) =
        ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * perronZ γ L ((dbl3 L)^[t] u) / perronZ γ L u) ∧
    (∀ (L : ℕ) (γ : ℝ) (V : ℕ → ℝ) (t : ℕ), 2 ≤ L → (∀ w ∈ U3 L, 0 ≤ V w) → t < 2 * 3 ^ (L - 1) →
      let u_t := (half3 L)^[t] (3 ^ L - 1)
      u_t ∈ U3 L ∧ (dbl3 L)^[t] u_t = 3 ^ L - 1 ∧
      (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
          (((2 : ℝ) ^ (-γ) / h3 γ) ^ t * perronZ γ L (3 ^ L - 1) / perronZ γ L u_t) *
          V (3 ^ L - 1) ≤ fullMZ γ L V u_t ∧
      (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
          (∏ r ∈ Finset.range t, pDblT γ L ((dbl3 L)^[r] u_t)) * V (3 ^ L - 1) ≤
        fullMZ γ L V u_t) ∧
    (∀ (L : ℕ) (γ : ℝ), 1 ≤ L →
      (((3 : ℝ) / 2) ^ γ / h3 γ) ^ (L - 1) * perronZ γ 1 2 ≤ perronZ γ L (3 ^ L - 1)) ∧
    (∀ (γ : ℝ) (f : ℕ → ℝ) (lam b : ℝ),
      (∀ n : ℕ, 0 ≤ f n) → (∀ M : ℝ, ∃ L : ℕ, 2 ≤ L ∧ M < f L) →
      ¬ (∀ L : ℕ, 2 ≤ L → ∀ u ∈ U3 L,
          fullMZ γ L (fun w => f (v3PlusOneCap L w)) u ≤ lam * f (v3PlusOneCap L u) + b)) ∧
    ((∀ (L : ℕ) (γ : ℝ), 3 ≤ L →
        perronZ γ L ((half3 L)^[5] (3 ^ L - 1)) ≤
          ((2 : ℝ) ^ (-γ) / h3 γ) ^ 4 * (1 + (2 : ℝ) ^ (-γ) / h3 γ) * perronZ γ L (3 ^ L - 1)) ∧
      (∀ (γ β lam b : ℝ), (4 / 5 : ℝ) ≤ γ → 1 ≤ β → lam ≤ 1 →
        ¬ (∀ L : ℕ, 3 ≤ L → ∀ u ∈ U3 L,
            fullMZ γ L (fun w => (perronZ γ L w) ^ β) u ≤ lam * (perronZ γ L u) ^ β + b))) ∧
    (∀ (γ : ℝ) (f : ℝ → ℝ) (c0 C0 lam b : ℝ),
      (3 : ℝ) / 2 < (3 : ℝ) ^ γ → 0 < c0 → 0 < C0 → 0 ≤ lam →
      (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) → MonotoneOn f (Set.Ici 0) →
      (∀ M : ℝ, ∃ X : ℝ, ∀ x : ℝ, X ≤ x → M < f x) →
      (∀ L0 : ℕ, ∃ L : ℕ, L0 ≤ L ∧ ∃ t : ℕ, t < 2 * 3 ^ (L - 1) ∧
        c0 ≤ ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * perronZ γ L (3 ^ L - 1) ∧
        perronZ γ L ((half3 L)^[t] (3 ^ L - 1)) ≤ C0) →
      ¬ (∀ L : ℕ, 2 ≤ L → ∀ u ∈ U3 L,
          fullMZ γ L (fun w => f (perronZ γ L w)) u ≤ lam * f (perronZ γ L u) + b)) := by
  refine ⟨fun L γ u t hL hu => prod_pDblT_telescoping_b32 hL γ hu t,
    fun L γ V t hL hV ht => fullMZ_corridor_lower_b32 hL γ hV ht,
    fun L γ hL => perronZ_minus_one_ge_pow_b32 hL γ, ?_, ⟨fun L γ hL => u5_corridor_upper_b32 hL γ, ?_⟩, ?_⟩
  · -- Part 4: Unconditional Barrier `#49A` (`v_3(u + 1)` potentials) via `u_1 = (3 ^ L - 1) / 2`!
    intro γ f lam b hf_nn hf_unb hFL
    set p := 1 - (2 : ℝ) ^ (-γ) / h3 γ
    have hp_pos : 0 < p := one_sub_p0_pos_b32 γ
    obtain ⟨L, hL, hbig⟩ := hf_unb ((lam * f 0 + b) / p)
    have hP1 : 1 < 2 * 3 ^ (L - 1) := by
      have : 1 ≤ 3 ^ (L - 1) := pow_three_pos_b32 (L - 1)
      omega
    have hcor := fullMZ_corridor_lower_b32 hL γ (fun w _ => hf_nn (v3PlusOneCap L w)) hP1
    have hu1 := u1_inactive_and_z_eq_b32 hL γ
    have hiter1 : (half3 L)^[1] (3 ^ L - 1) = half3 L (3 ^ L - 1) := rfl
    rw [hiter1] at hcor
    have hv1 : v3PlusOneCap L (half3 L (3 ^ L - 1)) = 0 := v3PlusOneCap_u1_eq_zero_b32 (by omega)
    have hvm1 : v3PlusOneCap L (3 ^ L - 1) = L := v3PlusOneCap_minus_one_b32 L
    have hrat : ((2 : ℝ) ^ (-γ) / h3 γ) ^ 1 * perronZ γ L (3 ^ L - 1) /
        perronZ γ L (half3 L (3 ^ L - 1)) = 1 := by
      rw [pow_one, hu1.2.2]
      exact div_self (ne_of_gt (mul_pos (p0_pos_b32 γ)
        (perronZ_pos_b32 (by omega) γ (minus_one_mem_U3_b32 (by omega)))))
    have hlo : p * f L ≤ fullMZ γ L (fun w => f (v3PlusOneCap L w)) (half3 L (3 ^ L - 1)) := by
      have h := hcor.2.2.1
      rw [hrat, hvm1, mul_one] at h
      exact h
    have hhi := hFL L hL (half3 L (3 ^ L - 1)) hu1.1
    rw [hv1] at hhi
    have hlt : lam * f 0 + b < p * f L := (div_lt_iff₀ hp_pos).1 hbig |> fun h => by linarith
    linarith
  · -- Part 5b: Unconditional Barrier `#49B` (`z_L ^ β`, `β ≥ 1`, `γ ≥ 4 / 5`) via `u_5`!
    intro γ β lam b hγ45 hβ hlam hFL
    have hcond := gamma_ge_four_fifths_barrier49_conds_b32 hγ45
    set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
    set p : ℝ := 1 - p0
    have hp0_pos : 0 < p0 := p0_pos_b32 γ
    have hp0_lt1 : p0 < 1 := p0_lt_one_b32 γ
    have hp_pos : 0 < p := one_sub_p0_pos_b32 γ
    set alpha : ℝ := p0 ^ 4 * (1 + p0)
    have halpha_pos : 0 < alpha := by positivity
    have halpha_lt1 : alpha < 1 := by
      have h1 : p0 ^ 3 * (1 + p0) ^ 2 < 1 - p0 := hcond.2
      have h2 : p0 ^ 4 * (1 + p0) < p0 ^ 3 * (1 + p0) ^ 2 := by nlinarith
      linarith
    -- At `u_5`, `M_z (z_L ^ β) u_5 ≥ c_rat * (z_L u_5) ^ β` with `c_rat > 1`!
    set crat : ℝ := (p * p0 / (1 + p0)) * alpha ^ (-β)
    have hcrat_gt1 : 1 < crat := by
      have h1 : alpha ^ (-β) ≥ alpha ^ (-1 : ℝ) := by
        rw [Real.rpow_neg (le_of_lt halpha_pos), Real.rpow_neg (le_of_lt halpha_pos),
          Real.rpow_one]
        have hpow : alpha ^ β ≤ alpha ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge halpha_pos (le_of_lt halpha_lt1) hβ
        rw [Real.rpow_one] at hpow
        exact inv_anti₀ (Real.rpow_pos_of_pos halpha_pos β) hpow
      have hbeta1 : (p * p0 / (1 + p0)) * alpha ^ (-1 : ℝ) = p / (p0 ^ 3 * (1 + p0) ^ 2) := by
        rw [Real.rpow_neg (le_of_lt halpha_pos), Real.rpow_one]
        change (p * p0 / (1 + p0)) * (p0 ^ 4 * (1 + p0))⁻¹ = p / (p0 ^ 3 * (1 + p0) ^ 2)
        have h1p : 1 + p0 ≠ 0 := by linarith
        field_simp [ne_of_gt hp0_pos, h1p]
      have hgt : 1 < p / (p0 ^ 3 * (1 + p0) ^ 2) :=
        (one_lt_div (by positivity : 0 < p0 ^ 3 * (1 + p0) ^ 2)).2 hcond.2
      have hmul : (p * p0 / (1 + p0)) * alpha ^ (-1 : ℝ) ≤ crat :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hgap : 0 < crat - 1 := sub_pos.2 hcrat_gt1
    obtain ⟨L0, _, hL0⟩ := perronZ_minus_one_unbounded_b32 hcond.1
      (max 1 ((max b 0 + 1) / (crat - 1)) / p0 ^ 5)
    set L := max L0 3
    have hL3 : 3 ≤ L := le_max_right _ _
    have hP5 : 5 < 2 * 3 ^ (L - 1) := by
      have : 3 ^ 2 ≤ 3 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hcor := fullMZ_corridor_lower_b32 (by omega : 2 ≤ L) γ
      (fun w hw => le_of_lt (Real.rpow_pos_of_pos (perronZ_pos_b32 (by omega) γ hw) β)) hP5
    set u5 := (half3 L)^[5] (3 ^ L - 1)
    have hzu5_pos : 0 < perronZ γ L u5 := perronZ_pos_b32 (by omega) γ hcor.1
    have hzm1_pos : 0 < perronZ γ L (3 ^ L - 1) :=
      perronZ_pos_b32 (by omega) γ (minus_one_mem_U3_b32 (by omega))
    have hzu5_le : perronZ γ L u5 ≤ alpha * perronZ γ L (3 ^ L - 1) := u5_corridor_upper_b32 hL3 γ
    -- Also `perronZ γ L u5 ≥ p0 ^ 5 * perronZ γ L (3 ^ L - 1)` from 5 steps of `z(u) ≥ p0 z(2u)`.
    have hzu5_ge : p0 ^ 5 * perronZ γ L (3 ^ L - 1) ≤ perronZ γ L u5 := by
      have hstep_ge : ∀ w ∈ U3 L, p0 * perronZ γ L (dbl3 L w) ≤ perronZ γ L w := by
        intro w hw
        have heig := perronZ_eigen_b32 (by omega : 2 ≤ L) γ hw
        have hrhs_nn : 0 ≤ (if w % 9 = 2 ∨ w % 9 = 8 then
            (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (L - 1) (oddBase3 L w) else 0) := by
          split_ifs with hact
          · exact mul_nonneg (le_of_lt (div_pos (by positivity) (h3_pos_b32 γ)))
              (le_of_lt (perronZ_pos_b32 (by omega) γ
                (oddBase3_mem_U3_b32 (by omega) (mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hw).1, hact⟩))))
          · exact le_rfl
        linarith
      have hiter : ∀ k : ℕ, p0 ^ k * perronZ γ L (3 ^ L - 1) ≤
          perronZ γ L ((half3 L)^[k] (3 ^ L - 1)) := by
        intro k
        induction k with
        | zero => simp
        | succ m ihm =>
          have hm_U := half3_iterate_mem_U3_b32 (by omega : 1 ≤ L) (minus_one_mem_U3_b32 (by omega)) m
          have hms_U := half3_iterate_mem_U3_b32 (by omega : 1 ≤ L) (minus_one_mem_U3_b32 (by omega)) (m + 1)
          have hdbl : dbl3 L ((half3 L)^[m + 1] (3 ^ L - 1)) = (half3 L)^[m] (3 ^ L - 1) := by
            rw [Function.iterate_succ_apply']; exact dbl3_half3_b32 (mem_U3_iff_b32.1 hm_U).1
          have h1 := hstep_ge _ hms_U
          rw [hdbl] at h1
          rw [pow_succ', mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left ihm (le_of_lt hp0_pos)) h1
      exact hiter 5
    -- Show `crat * (perronZ γ L u5) ^ β ≤ fullMZ γ L (z^β) u5`.
    have hrat_inv : 1 / alpha ≤ perronZ γ L (3 ^ L - 1) / perronZ γ L u5 := by
      rw [div_le_div_iff₀ halpha_pos hzu5_pos]; linarith
    have hpow_beta : alpha ^ (-β) ≤ (perronZ γ L (3 ^ L - 1) / perronZ γ L u5) ^ β := by
      rw [Real.rpow_neg (le_of_lt halpha_pos), ← Real.inv_rpow (le_of_lt halpha_pos), ← one_div]
      exact Real.rpow_le_rpow (by positivity) hrat_inv (by linarith)
    have hmul_beta : crat * (perronZ γ L u5) ^ β ≤
        p * (p0 ^ 5 * perronZ γ L (3 ^ L - 1) / perronZ γ L u5) * (perronZ γ L (3 ^ L - 1)) ^ β := by
      have hrewrite : p * (p0 ^ 5 * perronZ γ L (3 ^ L - 1) / perronZ γ L u5) *
            (perronZ γ L (3 ^ L - 1)) ^ β =
          p * p0 ^ 5 * (perronZ γ L (3 ^ L - 1) / perronZ γ L u5) *
            (perronZ γ L (3 ^ L - 1) / perronZ γ L u5) ^ β * (perronZ γ L u5) ^ β := by
        rw [Real.div_rpow (le_of_lt hzm1_pos) (le_of_lt hzu5_pos)]
        have hpos_b : (perronZ γ L u5) ^ β ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hzu5_pos β)
        field_simp [hpos_b, ne_of_gt hzu5_pos]
      rw [hrewrite]
      have h1 : p * p0 / (1 + p0) ≤ p * p0 ^ 5 * (perronZ γ L (3 ^ L - 1) / perronZ γ L u5) := by
        have h2 := mul_le_mul_of_nonneg_left hrat_inv (show 0 ≤ p * p0 ^ 5 by positivity)
        have h3 : p * p0 ^ 5 * (1 / alpha) = p * p0 / (1 + p0) := by
          change p * p0 ^ 5 * (1 / (p0 ^ 4 * (1 + p0))) = p * p0 / (1 + p0)
          have h1p : 1 + p0 ≠ 0 := by linarith
          field_simp [ne_of_gt hp0_pos, h1p]
        linarith
      have h2 : crat ≤ p * p0 ^ 5 * (perronZ γ L (3 ^ L - 1) / perronZ γ L u5) *
          (perronZ γ L (3 ^ L - 1) / perronZ γ L u5) ^ β :=
        mul_le_mul h1 hpow_beta (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.rpow_pos_of_pos hzu5_pos β))
    have hFL_u5 := hFL L hL3 u5 hcor.1
    have hzm1_big := hL0 L (le_max_left _ _)
    have hzu5_big : max 1 ((max b 0 + 1) / (crat - 1)) < perronZ γ L u5 := by
      have h1 : max 1 ((max b 0 + 1) / (crat - 1)) < p0 ^ 5 * perronZ γ L (3 ^ L - 1) := by
        have := (div_lt_iff₀ (pow_pos hp0_pos 5)).1 hzm1_big; linarith
      linarith
    have hzu5_gt1 : 1 < perronZ γ L u5 := lt_of_le_of_lt (le_max_left _ _) hzu5_big
    have hzu5_pow_ge : perronZ γ L u5 ≤ (perronZ γ L u5) ^ β := by
      have h1 : (perronZ γ L u5) ^ (1 : ℝ) ≤ (perronZ γ L u5) ^ β :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hzu5_gt1) hβ
      simpa using h1
    have hzu5_pow_big : (max b 0 + 1) / (crat - 1) < (perronZ γ L u5) ^ β :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hzu5_big) hzu5_pow_ge
    have hcontra : b < (crat - 1) * (perronZ γ L u5) ^ β := by
      have h1 : max b 0 + 1 < (crat - 1) * (perronZ γ L u5) ^ β := by
        have := (div_lt_iff₀ hgap).1 hzu5_pow_big; linarith
      linarith [le_max_left b 0]
    have hlam_le : lam * (perronZ γ L u5) ^ β ≤ (perronZ γ L u5) ^ β := by
      nlinarith [Real.rpow_pos_of_pos hzu5_pos β]
    linarith [hcor.2.2.1]
  · -- Part 6: General Barrier `#49C` (ALL unbounded monotone `f (z_L)`)!
    intro γ f c0 C0 lam b hγ hc0 hC0 hlam hf_nn hf_mono hf_unb hwit hFL
    set p := 1 - (2 : ℝ) ^ (-γ) / h3 γ
    have hp_pos : 0 < p := one_sub_p0_pos_b32 γ
    obtain ⟨X, hX⟩ := hf_unb ((lam * f C0 + b) * C0 / (p * c0))
    obtain ⟨L0, hL0_ge, hL0⟩ := perronZ_minus_one_unbounded_b32 hγ X
    obtain ⟨L, hL_ge, t, ht, hc_ge, hC_le⟩ := hwit L0
    have hL2 : 2 ≤ L := le_trans hL0_ge hL_ge
    have hcor := fullMZ_corridor_lower_b32 hL2 γ
      (fun w hw => hf_nn _ (le_of_lt (perronZ_pos_b32 (by omega) γ hw))) ht
    set u_t := (half3 L)^[t] (3 ^ L - 1)
    have hzut_pos : 0 < perronZ γ L u_t := perronZ_pos_b32 (by omega) γ hcor.1
    have hzm1_big : X ≤ perronZ γ L (3 ^ L - 1) := le_of_lt (hL0 L hL_ge)
    have hf_big : (lam * f C0 + b) * C0 / (p * c0) < f (perronZ γ L (3 ^ L - 1)) :=
      hX _ hzm1_big
    have hfu_le : f (perronZ γ L u_t) ≤ f C0 :=
      hf_mono (le_of_lt hzut_pos) (le_of_lt hC0) hC_le
    have hfrac_ge : c0 / C0 ≤ ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * perronZ γ L (3 ^ L - 1) / perronZ γ L u_t :=
      div_le_div₀ (mul_nonneg (pow_nonneg (le_of_lt (p0_pos_b32 γ)) t)
        (le_of_lt (perronZ_pos_b32 (by omega) γ (minus_one_mem_U3_b32 (by omega))))) hc_ge hzut_pos hC_le
    have hlo : p * (c0 / C0) * f (perronZ γ L (3 ^ L - 1)) ≤
        fullMZ γ L (fun w => f (perronZ γ L w)) u_t := by
      have h1 : p * (c0 / C0) * f (perronZ γ L (3 ^ L - 1)) ≤
          p * (((2 : ℝ) ^ (-γ) / h3 γ) ^ t * perronZ γ L (3 ^ L - 1) / perronZ γ L u_t) *
            f (perronZ γ L (3 ^ L - 1)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_ge (le_of_lt hp_pos))
          (hf_nn _ (le_of_lt (perronZ_pos_b32 (by omega) γ (minus_one_mem_U3_b32 (by omega)))))
      exact le_trans h1 hcor.2.2.1
    have hhi := hFL L hL2 u_t hcor.1
    have hstrict : lam * f C0 + b < p * (c0 / C0) * f (perronZ γ L (3 ^ L - 1)) := by
      have h1 : (lam * f C0 + b) * C0 < (p * c0) * f (perronZ γ L (3 ^ L - 1)) := by
        have := (div_lt_iff₀ (mul_pos hp_pos hc0)).1 hf_big; linarith
      have h2 : lam * f C0 + b < ((p * c0) * f (perronZ γ L (3 ^ L - 1))) / C0 :=
        (lt_div_iff₀ hC0).2 h1
      have h3 : ((p * c0) * f (perronZ γ L (3 ^ L - 1))) / C0 =
          p * (c0 / C0) * f (perronZ γ L (3 ^ L - 1)) := by ring
      linarith
    have hlam_mono : lam * f (perronZ γ L u_t) ≤ lam * f C0 :=
      mul_le_mul_of_nonneg_left hfu_le hlam
    linarith

/-! ### §3: Exact Cylinder-Shift Intertwining, `6`-Line Triangular `π_z`-Wavelet Annihilation, & `4`-Line Exact Rank-`1` Perfect Sampler (`[MC3]` + `[MD3]`) -/

private lemma fullA_linear_b32 {L : ℕ} (γ : ℝ) (f g : ℕ → ℝ) (c : ℝ) (u : ℕ) :
    fullA γ L (fun w => f w + g w) u = fullA γ L f u + fullA γ L g u ∧
    fullA γ L (fun w => c * f w) u = c * fullA γ L f u := by
  unfold fullA
  split_ifs <;> constructor <;> ring

private lemma fullR0_linear_b32 {L : ℕ} (γ : ℝ) (f g : ℕ → ℝ) (c : ℝ) (u : ℕ) :
    fullR0 γ L (fun w => f w + g w) u = fullR0 γ L f u + fullR0 γ L g u ∧
    fullR0 γ L (fun w => c * f w) u = c * fullR0 γ L f u := by
  unfold fullR0
  dsimp only
  constructor
  · have h : ∀ t ∈ Finset.range (2 * 3 ^ (L - 1)),
        ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * fullA γ L (fun w => f w + g w) ((dbl3 L)^[t] u) =
          ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * fullA γ L f ((dbl3 L)^[t] u) +
            ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * fullA γ L g ((dbl3 L)^[t] u) := fun t _ => by
      rw [(fullA_linear_b32 γ f g c _).1]; ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]; ring
  · have h : ∀ t ∈ Finset.range (2 * 3 ^ (L - 1)),
        ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * fullA γ L (fun w => c * f w) ((dbl3 L)^[t] u) =
          c * (((2 : ℝ) ^ (-γ) / h3 γ) ^ t * fullA γ L f ((dbl3 L)^[t] u)) := fun t _ => by
      rw [(fullA_linear_b32 γ f g c _).2]; ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum]; ring

private lemma fullR0_congr_U3_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {f g : ℕ → ℝ}
    (hfg : ∀ w ∈ U3 L, f w = g w) {u : ℕ} (hu : u ∈ U3 L) :
    fullR0 γ L f u = fullR0 γ L g u := by
  unfold fullR0
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  have hm := dbl3_iterate_mem_U3_b32 (by omega) hu t
  unfold fullA
  split_ifs with hact
  · have hma : (dbl3 L)^[t] u ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hm).1, hact⟩
    rw [hfg _ (oddLift3_mem_U3_b32 hL hma (r := 0) (by norm_num)),
      hfg _ (oddLift3_mem_U3_b32 hL hma (r := 1) (by norm_num)),
      hfg _ (oddLift3_mem_U3_b32 hL hma (r := 2) (by norm_num))]
  · rfl

private lemma fullR0_finset_sum_b32 {ι : Type*} (T : Finset ι) {L : ℕ} (γ : ℝ)
    (F : ι → ℕ → ℝ) (u : ℕ) :
    fullR0 γ L (fun w => ∑ i ∈ T, F i w) u = ∑ i ∈ T, fullR0 γ L (F i) u := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold fullR0 fullA
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [(fullR0_linear_b32 γ (F a) (fun w => ∑ i ∈ s, F i w) 1 u).1, ih]

private lemma fullMZ_eq_sum_ker_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ)
    {u : ℕ} (hu : u ∈ U3 L) :
    fullMZ γ L f u = ∑ w ∈ U3 L, fullMZKer γ L u w * f w := by
  have hf_decomp : ∀ x ∈ U3 L, perronZ γ L x * f x =
      ∑ w ∈ U3 L, f w * (perronZ γ L x * (if x = w then 1 else 0)) := by
    intro x hx
    rw [Finset.sum_eq_single x]
    · simp [mul_comm]
    · intro w _ hwx; simp [Ne.symm hwx]
    · intro hnx; exact absurd hx hnx
  unfold fullMZ fullMZKer
  rw [fullR0_congr_U3_b32 hL γ hf_decomp hu, fullR0_finset_sum_b32, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hlin := (fullR0_linear_b32 (L := L) γ (fun x => perronZ γ L x * (if x = w then 1 else 0)) (fun _ => 0) (f w) u).2
  change fullR0 γ L (fun x => f w * (perronZ γ L x * (if x = w then 1 else 0))) u / perronZ γ L u =
    fullR0 γ L (fun x => perronZ γ L x * (if x = w then 1 else 0)) u / perronZ γ L u * f w
  rw [hlin]; ring

private lemma fullMZKer_nonneg_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u w : ℕ} (hu : u ∈ U3 L) :
    0 ≤ fullMZKer γ L u w := by
  unfold fullMZKer fullMZ fullR0
  dsimp only
  have hP_pos : 0 < 2 * 3 ^ (L - 1) := by positivity
  have hp0_pos := p0_pos_b32 γ
  have hden_pos : 0 < 1 - ((2 : ℝ) ^ (-γ) / h3 γ) ^ (2 * 3 ^ (L - 1)) :=
    sub_pos.2 (pow_lt_one₀ (le_of_lt hp0_pos) (p0_lt_one_b32 γ) (ne_of_gt hP_pos))
  refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_))
    (le_of_lt (perronZ_pos_b32 (by omega) γ hu))
  refine mul_nonneg (pow_nonneg (le_of_lt hp0_pos) t) ?_
  refine fullA_nonneg_b32 hL γ (fun x hx => ?_) (dbl3_iterate_mem_U3_b32 (by omega) hu t)
  split_ifs
  · exact mul_nonneg (le_of_lt (perronZ_pos_b32 (by omega) γ hx)) (by norm_num)
  · simp

private lemma fullMZ_one_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    fullMZ γ L (fun _ => 1) u = 1 := by
  unfold fullMZ
  simp only [mul_one]
  rw [fullR0_perronZ_b32 hL γ hu, div_self (ne_of_gt (perronZ_pos_b32 (by omega) γ hu))]

private lemma fullMZKer_row_sum_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    ∑ w ∈ U3 L, fullMZKer γ L u w = 1 := by
  have h := fullMZ_eq_sum_ker_b32 hL γ (fun _ => 1) hu
  simp only [mul_one] at h
  rw [← h, fullMZ_one_b32 hL γ hu]

private lemma fullMZ_iter_eq_fullR0_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ) (j : ℕ) :
    ∀ u ∈ U3 L, ((fullMZ γ L)^[j] f) u =
      ((fullR0 γ L)^[j] (fun w => perronZ γ L w * f w)) u / perronZ γ L u := by
  induction j with
  | zero =>
    intro u hu
    simp only [Function.iterate_zero_apply]
    exact (mul_div_cancel_left₀ (f u) (ne_of_gt (perronZ_pos_b32 (by omega) γ hu))).symm
  | succ n ih =>
    intro u hu
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change fullR0 γ L (fun w => perronZ γ L w * ((fullMZ γ L)^[n] f) w) u / perronZ γ L u = _
    congr 1
    refine fullR0_congr_U3_b32 hL γ (fun w hw => ?_) hu
    rw [ih w hw, mul_div_cancel₀ _ (ne_of_gt (perronZ_pos_b32 (by omega) γ hw))]

private lemma fullMZ_iter_eq_markovPow_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ) (j : ℕ) :
    ∀ u ∈ U3 L, ((fullMZ γ L)^[j] f) u =
      ∑ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) j u w * f w := by
  induction j generalizing f with
  | zero =>
    intro u hu
    simp only [Function.iterate_zero_apply, markovPow]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hwu; simp [Ne.symm hwu]
    · intro hnu; exact absurd hu hnu
  | succ n ih =>
    intro u hu
    rw [Function.iterate_succ_apply, ih (fullMZ γ L f) u hu]
    have hstep : ∀ v ∈ U3 L,
        markovPow (U3 L) (fullMZKer γ L) n u v * fullMZ γ L f v =
          ∑ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) n u v * fullMZKer γ L v w * f w := by
      intro v hv
      rw [fullMZ_eq_sum_ker_b32 hL γ f hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [markovPow, Finset.sum_mul]

private lemma fullMZ_linf_contract_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ) (j : ℕ) :
    linfU3 L ((fullMZ γ L)^[j] f) ≤ linfU3 L f := by
  have hne := U3_nonempty_b32 (by omega : 1 ≤ L)
  have hstep : ∀ g : ℕ → ℝ, linfU3 L (fullMZ γ L g) ≤ linfU3 L g := by
    intro g
    unfold linfU3
    simp only [hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun u hu => ?_
    rw [fullMZ_eq_sum_ker_b32 hL γ g hu]
    calc |∑ w ∈ U3 L, fullMZKer γ L u w * g w|
        ≤ ∑ w ∈ U3 L, |fullMZKer γ L u w * g w| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w ∈ U3 L, fullMZKer γ L u w * |g w| := Finset.sum_congr rfl fun w _ => by
            rw [abs_mul, abs_of_nonneg (fullMZKer_nonneg_b32 hL γ hu)]
      _ ≤ ∑ w ∈ U3 L, fullMZKer γ L u w * ((U3 L).sup' hne fun x => |g x|) :=
            Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
              (Finset.le_sup' (f := fun x => |g x|) hw) (fullMZKer_nonneg_b32 hL γ hu)
      _ = (∑ w ∈ U3 L, fullMZKer γ L u w) * ((U3 L).sup' hne fun x => |g x|) :=
            (Finset.sum_mul _ _ _).symm
      _ = (U3 L).sup' hne fun x => |g x| := by rw [fullMZKer_row_sum_b32 hL γ hu, one_mul]
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (hstep _) ih

private lemma sum_cyl_dbl3_b32 {L m : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) {s : ℕ} (hs : s ∈ U3 m)
    (g : ℕ → ℝ) :
    ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = s), g (dbl3 L x) =
      ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m s), g y := by
  have hdvd : 3 ^ m ∣ 3 ^ L := Nat.pow_dvd_pow 3 hmL
  refine Finset.sum_bij (fun x _ => dbl3 L x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨mem_U3_dbl3_b32 (by omega) hx.1, ?_⟩
    unfold dbl3
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod, hx.2]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hs).1]
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    have h1 := congrArg (half3 L) hab
    rwa [half3_dbl3_b32 (mem_U3_iff_b32.1 ha.1).1, half3_dbl3_b32 (mem_U3_iff_b32.1 hb.1).1] at h1
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨half3 L y, ?_, dbl3_half3_b32 (mem_U3_iff_b32.1 hy.1).1⟩
    simp only [Finset.mem_filter]
    refine ⟨mem_U3_half3_b32 (by omega) hy.1, ?_⟩
    have hmod : (2 * half3 L y) % 3 ^ m = (2 * s) % 3 ^ m := by
      have h1 := dbl3_half3_b32 (mem_U3_iff_b32.1 hy.1).1
      unfold dbl3 at h1
      calc (2 * half3 L y) % 3 ^ m
          = ((2 * half3 L y) % 3 ^ L) % 3 ^ m := (Nat.mod_mod_of_dvd _ hdvd).symm
        _ = y % 3 ^ m := by rw [h1]
        _ = (2 * s) % 3 ^ m := hy.2
    have hlt1 : half3 L y % 3 ^ m < 3 ^ m := Nat.mod_lt _ (pow_three_pos_b32 m)
    have hlt2 : s < 3 ^ m := (mem_U3_iff_b32.1 hs).1
    have h1 : dbl3 m (half3 L y % 3 ^ m) = dbl3 m s := by
      unfold dbl3
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hmod]
    have h2 := congrArg (half3 m) h1
    rwa [half3_dbl3_b32 hlt1, half3_dbl3_b32 hlt2] at h2

private lemma sum_cyl_perronZ_b32 {L m : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) (γ : ℝ)
    {s : ℕ} (hs : s ∈ U3 m) :
    ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = s), perronZ γ L x =
      (3 ^ (L - m) : ℝ) * perronZ γ m s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmL
  induction d with
  | zero =>
    simp only [add_zero, Nat.sub_self, pow_zero, one_mul]
    have hsing : (U3 m).filter (fun x => x % 3 ^ m = s) = ({s} : Finset ℕ) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hmod⟩
        rwa [Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hx).1] at hmod
      · rintro rfl
        exact ⟨hs, Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hs).1⟩
    rw [hsing, Finset.sum_singleton]
  | succ k ih =>
    set n := m + k
    have hn1 : 1 ≤ n := by omega
    have hns2 : 2 ≤ n + 1 := by omega
    have hmaps : ∀ x ∈ (U3 (n + 1)).filter (fun x => x % 3 ^ m = s),
        x % 3 ^ n ∈ (U3 n).filter (fun v => v % 3 ^ m = s) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      have hdvd_mn : 3 ^ m ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
      have hdvd_3n : 3 ∣ 3 ^ n := ⟨3 ^ (n - 1), pow_three_succ_pred_b32 hn1⟩
      refine ⟨mem_U3_iff_b32.2 ⟨Nat.mod_lt _ (pow_three_pos_b32 n), ?_⟩, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ hdvd_3n]; exact (mem_U3_iff_b32.1 hx.1).2
      · rw [Nat.mod_mod_of_dvd _ hdvd_mn]; exact hx.2
    have hmk : m + (k + 1) = n + 1 := by omega
    rw [hmk, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ v ∈ (U3 n).filter (fun v => v % 3 ^ m = s),
        ∑ x ∈ ((U3 (n + 1)).filter (fun x => x % 3 ^ m = s)).filter (fun x => x % 3 ^ n = v),
          perronZ γ (n + 1) x = 3 * perronZ γ n v := by
      intro v hv
      simp only [Finset.mem_filter] at hv
      have hv' := mem_U3_iff_b32.1 hv.1
      have h3ns : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; ring
      have hdvd_mn : 3 ^ m ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
      have hset : ((U3 (n + 1)).filter (fun x => x % 3 ^ m = s)).filter (fun x => x % 3 ^ n = v) =
          ({v + 0 * 3 ^ n, v + 1 * 3 ^ n, v + 2 * 3 ^ n} : Finset ℕ) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx, _⟩, hxn⟩
          have hx' := mem_U3_iff_b32.1 hx
          have hq : x / 3 ^ n < 3 := by
            have h1 : 3 ^ n * (x / 3 ^ n) ≤ x := Nat.mul_div_le x _
            nlinarith
          have hd : x = v + (x / 3 ^ n) * 3 ^ n := by
            have := Nat.div_add_mod x (3 ^ n); rw [hxn] at this; linarith
          generalize x / 3 ^ n = q at hq hd
          have hc : q = 0 ∨ q = 1 ∨ q = 2 := by omega
          rcases hc with rfl | rfl | rfl
          · left; exact hd
          · right; left; exact hd
          · right; right; exact hd
        · have hmem_r : ∀ r < 3, (v + r * 3 ^ n ∈ U3 (n + 1) ∧ (v + r * 3 ^ n) % 3 ^ m = s) ∧
              (v + r * 3 ^ n) % 3 ^ n = v := by
            intro r hr
            have h3n : 3 ∣ 3 ^ n := ⟨3 ^ (n - 1), pow_three_succ_pred_b32 hn1⟩
            have hm3 : (v + r * 3 ^ n) % 3 = v % 3 := by
              obtain ⟨c, hc⟩ := h3n
              rw [hc, show v + r * (3 * c) = v + 3 * (r * c) by ring, Nat.add_mul_mod_self_left]
            have hmod_n : (v + r * 3 ^ n) % 3 ^ n = v := by
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv'.1]
            have hmod_m : (v + r * 3 ^ n) % 3 ^ m = s := by
              rw [← Nat.mod_mod_of_dvd _ hdvd_mn, hmod_n]; exact hv.2
            exact ⟨⟨mem_U3_iff_b32.2 ⟨by nlinarith, by rw [hm3]; exact hv'.2⟩, hmod_m⟩, hmod_n⟩
          rintro (rfl | rfl | rfl)
          · exact hmem_r 0 (by norm_num)
          · exact hmem_r 1 (by norm_num)
          · exact hmem_r 2 (by norm_num)
      rw [hset]
      have hpos := pow_three_pos_b32 n
      have h01 : v + 0 * 3 ^ n ∉ ({v + 1 * 3 ^ n, v + 2 * 3 ^ n} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have h12 : v + 1 * 3 ^ n ∉ ({v + 2 * 3 ^ n} : Finset ℕ) := by
        simp only [Finset.mem_singleton]; omega
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
      have hcp := perronZ_coarseProj_b32 hns2 γ (show v ∈ U3 ((n + 1) - 1) by simpa using hv.1)
      simp only [Nat.add_sub_cancel] at hcp
      linarith
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, ih (by omega)]
    have hexp : n + 1 - m = (n - m) + 1 := by omega
    rw [hexp, pow_succ]
    ring

private lemma parentAct3_mod_iff_b32 {L m : ℕ} (hm : 1 ≤ m) (hmL : m + 1 ≤ L)
    {s : ℕ} (hs : s ∈ Act3 (m + 1)) {w : ℕ} (hw : w ∈ U3 L) :
    parentAct3 L w % 3 ^ (m + 1) = s ↔ w % 3 ^ m = oddBase3 (m + 1) s := by
  have hdvd : 3 ^ (m + 1) ∣ 3 ^ L := Nat.pow_dvd_pow 3 hmL
  have h3m1 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  have hs' := mem_Act3_iff_b32.1 hs
  have hpa_U : parentAct3 L w ∈ U3 L := (Finset.mem_filter.1 (parentAct3_mem_Act3_b32 (by omega) hw)).1
  have hdbl_pa : dbl3 L (parentAct3 L w) = (3 * w + 1) % 3 ^ L :=
    dbl3_half3_b32 (Nat.mod_lt _ (pow_three_pos_b32 L))
  have h2pa_mod : (2 * parentAct3 L w) % 3 ^ (m + 1) = (3 * w + 1) % 3 ^ (m + 1) := by
    calc (2 * parentAct3 L w) % 3 ^ (m + 1)
        = (dbl3 L (parentAct3 L w)) % 3 ^ (m + 1) := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = ((3 * w + 1) % 3 ^ L) % 3 ^ (m + 1) := by rw [hdbl_pa]
      _ = (3 * w + 1) % 3 ^ (m + 1) := Nat.mod_mod_of_dvd _ hdvd
  have h2s_mod : (2 * s) % 3 ^ (m + 1) = (3 * oddBase3 (m + 1) s + 1) % 3 ^ (m + 1) := by
    unfold oddBase3
    simp only [Nat.add_sub_cancel]
    have h3div : 3 * ((2 * s - 1) / 3) = 2 * s - 1 := by omega
    have h1 : 3 * (((2 * s - 1) / 3) % 3 ^ m) = (2 * s - 1) % 3 ^ (m + 1) := by
      rw [h3m1, ← Nat.mul_mod_mul_left, h3div]
    rw [h1]
    have hpos : 1 ≤ 2 * s := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hpos]
  constructor
  · intro hpa_eq
    have heq : (3 * w + 1) % 3 ^ (m + 1) = (3 * oddBase3 (m + 1) s + 1) % 3 ^ (m + 1) := by
      rw [← h2pa_mod, ← h2s_mod, Nat.mul_mod, hpa_eq]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt hs'.1]
    have h3eq : (3 * w) % 3 ^ (m + 1) = (3 * oddBase3 (m + 1) s) % 3 ^ (m + 1) := by
      have hpos_m := pow_three_pos_b32 (m + 1)
      have h1 : (3 * w) % 3 ^ (m + 1) < 3 ^ (m + 1) := Nat.mod_lt _ hpos_m
      have h2 : (3 * oddBase3 (m + 1) s) % 3 ^ (m + 1) < 3 ^ (m + 1) := Nat.mod_lt _ hpos_m
      have h3 : ((3 * w) % 3 ^ (m + 1) + 1) % 3 ^ (m + 1) =
          ((3 * oddBase3 (m + 1) s) % 3 ^ (m + 1) + 1) % 3 ^ (m + 1) := by
        simpa [Nat.add_mod] using heq
      by_cases ha : (3 * w) % 3 ^ (m + 1) + 1 < 3 ^ (m + 1) <;>
        by_cases hb : (3 * oddBase3 (m + 1) s) % 3 ^ (m + 1) + 1 < 3 ^ (m + 1)
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3; omega
      · rw [Nat.mod_eq_of_lt ha] at h3
        have hb0 : (3 * oddBase3 (m + 1) s) % 3 ^ (m + 1) + 1 = 3 ^ (m + 1) := by omega
        rw [hb0, Nat.mod_self] at h3; omega
      · rw [Nat.mod_eq_of_lt hb] at h3
        have ha0 : (3 * w) % 3 ^ (m + 1) + 1 = 3 ^ (m + 1) := by omega
        rw [ha0, Nat.mod_self] at h3; omega
      · omega
    rw [h3m1, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3eq
    have hob_lt : oddBase3 (m + 1) s < 3 ^ m := by
      unfold oddBase3; simp only [Nat.add_sub_cancel]; exact Nat.mod_lt _ (pow_three_pos_b32 m)
    rw [Nat.mod_eq_of_lt hob_lt] at h3eq
    omega
  · intro hw_eq
    have h2eq : (2 * parentAct3 L w) % 3 ^ (m + 1) = (2 * s) % 3 ^ (m + 1) := by
      rw [h2pa_mod, h2s_mod]
      have h3w : (3 * w) % 3 ^ (m + 1) = (3 * oddBase3 (m + 1) s) % 3 ^ (m + 1) := by
        rw [h3m1, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hw_eq]
        have hob_lt : oddBase3 (m + 1) s < 3 ^ m := by
          unfold oddBase3; simp only [Nat.add_sub_cancel]; exact Nat.mod_lt _ (pow_three_pos_b32 m)
        rw [Nat.mod_eq_of_lt hob_lt]
      rw [Nat.add_mod, h3w, ← Nat.add_mod]
    have h1 : dbl3 (m + 1) (parentAct3 L w % 3 ^ (m + 1)) = dbl3 (m + 1) s := by
      unfold dbl3
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h2eq]
    have h2 := congrArg (half3 (m + 1)) h1
    rwa [half3_dbl3_b32 (Nat.mod_lt _ (pow_three_pos_b32 (m + 1))), half3_dbl3_b32 hs'.1] at h2

private lemma sum_cyl_fullA_b32 {L m : ℕ} (hm : 1 ≤ m) (hmL : m + 1 ≤ L) (γ : ℝ) (g : ℕ → ℝ)
    {s : ℕ} (hs : s ∈ U3 (m + 1)) :
    ∑ u ∈ (U3 L).filter (fun u => u % 3 ^ (m + 1) = s), fullA γ L g u =
      if s % 9 = 2 ∨ s % 9 = 8 then
        (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
          ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = oddBase3 (m + 1) s), g w
      else 0 := by
  have hdvd9 : 9 ∣ 3 ^ (m + 1) := by
    have h1 : m + 1 = 2 + (m - 1) := by omega
    rw [h1, pow_add]; norm_num
  split_ifs with hact
  · have hs_act : s ∈ Act3 (m + 1) := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hs).1, hact⟩
    have hlhs : ∑ u ∈ (U3 L).filter (fun u => u % 3 ^ (m + 1) = s), fullA γ L g u =
        (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
          ∑ u ∈ (U3 L).filter (fun u => u % 3 ^ (m + 1) = s),
            (g (oddLift3 L u 0) + g (oddLift3 L u 1) + g (oddLift3 L u 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_filter] at hu
      have hu9 : u % 9 = s % 9 := by rw [← Nat.mod_mod_of_dvd u hdvd9, hu.2]
      unfold fullA
      simp only [show u % 9 = 2 ∨ u % 9 = 8 by rw [hu9]; exact hact, ↓reduceIte]
    rw [hlhs]; congr 1
    -- Express RHS via `sum_U3_by_parentAct3_b32` with indicator!
    let ind : ℕ → ℝ := fun w => if w % 3 ^ m = oddBase3 (m + 1) s then g w else 0
    have hrhs_ind : ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = oddBase3 (m + 1) s), g w =
        ∑ w ∈ U3 L, ind w := by
      rw [Finset.sum_filter]
    rw [hrhs_ind, sum_U3_by_parentAct3_b32 (by omega : 2 ≤ L)]
    have hact_filt : (Act3 L).filter (fun u => u % 3 ^ (m + 1) = s) =
        (U3 L).filter (fun u => u % 3 ^ (m + 1) = s) := by
      ext u
      simp only [Finset.mem_filter, Act3]
      constructor
      · rintro ⟨⟨hu, _⟩, hmod⟩; exact ⟨hu, hmod⟩
      · rintro ⟨hu, hmod⟩
        have hu9 : u % 9 = s % 9 := by rw [← Nat.mod_mod_of_dvd u hdvd9, hmod]
        exact ⟨⟨hu, by rw [hu9]; exact hact⟩, hmod⟩
    rw [← hact_filt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hchild_iff : ∀ r < 3,
        oddLift3 L u r % 3 ^ m = oddBase3 (m + 1) s ↔ u % 3 ^ (m + 1) = s := by
      intro r hr
      have hmem := oddLift3_mem_U3_b32 (by omega : 2 ≤ L) hu hr
      have hiff := parentAct3_mod_iff_b32 hm hmL hs_act hmem
      rw [parentAct3_oddLift3_b32 (by omega : 2 ≤ L) hu hr] at hiff
      exact hiff.symm
    by_cases hmod : u % 3 ^ (m + 1) = s
    · simp only [hmod, ↓reduceIte, ind]
      simp only [(hchild_iff 0 (by norm_num)).2 hmod,
        (hchild_iff 1 (by norm_num)).2 hmod,
        (hchild_iff 2 (by norm_num)).2 hmod, ↓reduceIte]
    · simp only [hmod, ↓reduceIte, ind]
      simp only [show ¬ (oddLift3 L u 0 % 3 ^ m = oddBase3 (m + 1) s) from fun h => hmod ((hchild_iff 0 (by norm_num)).1 h),
        show ¬ (oddLift3 L u 1 % 3 ^ m = oddBase3 (m + 1) s) from fun h => hmod ((hchild_iff 1 (by norm_num)).1 h),
        show ¬ (oddLift3 L u 2 % 3 ^ m = oddBase3 (m + 1) s) from fun h => hmod ((hchild_iff 2 (by norm_num)).1 h),
        ↓reduceIte]
      ring
  · refine Finset.sum_eq_zero fun u hu => ?_
    simp only [Finset.mem_filter] at hu
    have hu9 : u % 9 = s % 9 := by rw [← Nat.mod_mod_of_dvd u hdvd9, hu.2]
    unfold fullA
    simp only [show ¬ (u % 9 = 2 ∨ u % 9 = 8) by rw [hu9]; exact hact, ↓reduceIte]

private lemma cylSum_fullR0_step_b32 {L m : ℕ} (hm : 1 ≤ m) (hmL : m + 1 ≤ L) (γ : ℝ)
    (g : ℕ → ℝ) {s : ℕ} (hs : s ∈ U3 (m + 1)) :
    ∑ u ∈ (U3 L).filter (fun u => u % 3 ^ (m + 1) = s), fullR0 γ L g u =
      (1 / 3 : ℝ) * liftOpR (m + 1) γ
        (fun r => ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r), g w) s := by
  let F : ℕ → ℝ := fun x => ∑ u ∈ (U3 L).filter (fun u => u % 3 ^ (m + 1) = x), fullR0 γ L g u
  let rhs : ℕ → ℝ := fun x =>
    if x % 9 = 2 ∨ x % 9 = 8 then
      (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
        ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = oddBase3 (m + 1) x), g w
    else 0
  have heq : ∀ x ∈ U3 (m + 1), F x - ((2 : ℝ) ^ (-γ) / h3 γ) * F (dbl3 (m + 1) x) = rhs x := by
    intro x hx
    dsimp only [F, rhs]
    rw [← sum_cyl_dbl3_b32 (by omega : 1 ≤ m + 1) hmL hx (fullR0 γ L g), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hpt : ∀ u ∈ (U3 L).filter (fun u => u % 3 ^ (m + 1) = x),
        fullR0 γ L g u - ((2 : ℝ) ^ (-γ) / h3 γ) * fullR0 γ L g (dbl3 L u) = fullA γ L g u := by
      intro u hu
      exact fullR0_func_eq_b32 (by omega) γ g (Finset.mem_filter.1 hu).1
    rw [Finset.sum_congr rfl hpt]
    exact sum_cyl_fullA_b32 hm hmL γ g hx
  have huniq := resolvent_eq_unique_b32 (by omega : 1 ≤ m + 1) γ F rhs heq s hs
  change F s = _
  rw [huniq]
  unfold liftOpR
  simp only [Nat.add_sub_cancel]
  set P := 2 * 3 ^ m
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hterm : ∀ t ∈ Finset.range P,
      p0 ^ t * rhs ((dbl3 (m + 1))^[t] s) =
        (1 - p0) * (p0 ^ t *
          let w := (2 ^ t * s) % 3 ^ (m + 1)
          if w % 9 = 2 ∨ w % 9 = 8 then
            ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = oddBase3 (m + 1) w), g x
          else 0) := by
    intro t _
    dsimp only [rhs]
    rw [dbl3_iterate_eq_b32 (mem_U3_iff_b32.1 hs).1 t]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, one_sub_p0_eq_b32]
  have hh := ne_of_gt (h3_pos_b32 γ)
  have hP_pos : 0 < P := by positivity
  have hden : 1 - p0 ^ P ≠ 0 :=
    ne_of_gt (sub_pos.2 (pow_lt_one₀ (le_of_lt (p0_pos_b32 γ)) (p0_lt_one_b32 γ) (ne_of_gt hP_pos)))
  field_simp [hh, hden]

private lemma cylSum_fullR0_base_and_total_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (g : ℕ → ℝ) :
    (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), fullR0 γ L g u =
      (perronZ γ 1 1 / 2) * ∑ w ∈ U3 L, g w) ∧
    (∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), fullR0 γ L g u =
      (perronZ γ 1 2 / 2) * ∑ w ∈ U3 L, g w) ∧
    (∑ u ∈ U3 L, fullR0 γ L g u = ∑ w ∈ U3 L, g w) := by
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  set C1 := ∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), fullR0 γ L g u
  set C2 := ∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), fullR0 γ L g u
  set S0 := ∑ w ∈ U3 L, g w
  have h1_mem : 1 ∈ U3 1 := by rw [mem_U3_iff_b32]; norm_num
  have h2_mem : 2 ∈ U3 1 := by rw [mem_U3_iff_b32]; norm_num
  have hdbl1 : dbl3 1 1 = 2 := by decide
  have hdbl2 : dbl3 1 2 = 1 := by decide
  have heq1 : C1 - p0 * C2 = 0 := by
    have hshift := sum_cyl_dbl3_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) h1_mem (fullR0 γ L g)
    simp only [pow_one, hdbl1] at hshift
    change (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), fullR0 γ L g u) -
        p0 * (∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), fullR0 γ L g u) = 0
    rw [← hshift, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun u hu => ?_
    simp only [Finset.mem_filter] at hu
    rw [fullR0_func_eq_b32 (by omega) γ g hu.1]
    unfold fullA
    simp only [show ¬ (u % 9 = 2 ∨ u % 9 = 8) by omega, ↓reduceIte]
  have heq2 : C2 - p0 * C1 = (1 - p0) * S0 := by
    have hshift := sum_cyl_dbl3_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) h2_mem (fullR0 γ L g)
    simp only [pow_one, hdbl2] at hshift
    change (∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), fullR0 γ L g u) -
        p0 * (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), fullR0 γ L g u) = (1 - p0) * S0
    rw [← hshift, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ u ∈ (U3 L).filter (fun u => u % 3 = 2),
        fullR0 γ L g u - p0 * fullR0 γ L g (dbl3 L u) = fullA γ L g u := fun u hu =>
      fullR0_func_eq_b32 (by omega) γ g (Finset.mem_filter.1 hu).1
    rw [Finset.sum_congr rfl hpt]
    have hsumA : ∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), fullA γ L g u =
        (1 - p0) * ∑ u ∈ Act3 L, (g (oddLift3 L u 0) + g (oddLift3 L u 1) + g (oddLift3 L u 2)) := by
      have hsub : Act3 L = ((U3 L).filter (fun u => u % 3 = 2)).filter
          (fun u => u % 9 = 2 ∨ u % 9 = 8) := by
        ext u; simp only [Act3, Finset.mem_filter]; constructor
        · rintro ⟨hu, h9⟩; exact ⟨⟨hu, by omega⟩, h9⟩
        · rintro ⟨⟨hu, _⟩, h9⟩; exact ⟨hu, h9⟩
      rw [hsub]
      conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold fullA
      split_ifs <;> ring
    rw [hsumA, ← sum_U3_by_parentAct3_b32 hL g]
  have hp1 : 1 - p0 ≠ 0 := ne_of_gt (one_sub_p0_pos_b32 γ)
  have hp2 : 1 + p0 ≠ 0 := ne_of_gt (by linarith [p0_pos_b32 γ])
  have hC2 : C2 = (1 / (1 + p0)) * S0 := by
    have h1 : (1 - p0) * ((1 + p0) * C2 - S0) = 0 := by
      have hid : (1 - p0) * ((1 + p0) * C2 - S0) = (C2 - p0 * C1 - (1 - p0) * S0) + p0 * (C1 - p0 * C2) := by ring
      rw [hid, heq1, heq2]; ring
    have h2 : (1 + p0) * C2 - S0 = 0 := (mul_eq_zero.1 h1).resolve_left hp1
    field_simp [hp2]; linarith
  have hC1 : C1 = (p0 / (1 + p0)) * S0 := by
    have h1 : C1 = p0 * C2 := by linarith
    rw [h1, hC2]; ring
  have hz11 : perronZ γ 1 1 / 2 = p0 / (1 + p0) := by
    simp only [perronZ, show (1 : ℕ) % 3 = 1 by decide, ↓reduceIte]
    have hh := ne_of_gt (h3_pos_b32 γ)
    have hden : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt (add_pos (by positivity) (h3_pos_b32 γ))
    have h1p_eq : 1 + (2 : ℝ) ^ (-γ) / h3 γ = ((2 : ℝ) ^ (-γ) + h3 γ) / h3 γ := by
      field_simp [hh]; ring
    change 2 * (2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) + h3 γ) / 2 =
      ((2 : ℝ) ^ (-γ) / h3 γ) / (1 + (2 : ℝ) ^ (-γ) / h3 γ)
    rw [h1p_eq]; field_simp [hh, hden]
  have hz12 : perronZ γ 1 2 / 2 = 1 / (1 + p0) := by
    simp only [perronZ, show ¬ ((2 : ℕ) % 3 = 1) by decide, ↓reduceIte]
    have hh := ne_of_gt (h3_pos_b32 γ)
    have hden : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt (add_pos (by positivity) (h3_pos_b32 γ))
    have h1p_eq : 1 + (2 : ℝ) ^ (-γ) / h3 γ = ((2 : ℝ) ^ (-γ) + h3 γ) / h3 γ := by
      field_simp [hh]; ring
    change 2 * h3 γ / ((2 : ℝ) ^ (-γ) + h3 γ) / 2 = 1 / (1 + (2 : ℝ) ^ (-γ) / h3 γ)
    rw [h1p_eq]; field_simp [hh, hden]
  have htot : ∑ u ∈ U3 L, fullR0 γ L g u = C1 + C2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (U3 L) (fun u => u % 3 = 1)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u; simp only [Finset.mem_filter, mem_U3_iff_b32]; omega
  refine ⟨by rw [hC1, hz11], by rw [hC2, hz12], ?_⟩
  rw [htot, hC1, hC2]
  field_simp [hp2]
  ring

private lemma fullR0_iter_annihilate_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    ∀ (m : ℕ), m ≤ L - 1 → ∀ (g : ℕ → ℝ),
      (if m = 0 then ∑ w ∈ U3 L, g w = 0
       else ∀ r ∈ U3 m, ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r), g w = 0) →
      ∀ u ∈ U3 L, ((fullR0 γ L)^[L - m] g) u = 0 := by
  intro m hmL g hg
  -- Prove by induction on `k` (`0 ≤ k ≤ L - m`) that `CylSum(L, m + k, R_0^k g) = 0`.
  have hstep_ind : ∀ k : ℕ, m + k ≤ L →
      ∀ (r : ℕ), 1 ≤ m + k → r ∈ U3 (m + k) →
        ∑ u ∈ (U3 L).filter (fun u => u % 3 ^ (m + k) = r), ((fullR0 γ L)^[k] g) u = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ r hm_ge hr
      simp only [add_zero, Function.iterate_zero_apply] at hm_ge hr ⊢
      have hm_ne : m ≠ 0 := by omega
      simp only [hm_ne, ↓reduceIte] at hg
      exact hg r hr
    | succ j ih =>
      intro hmj r _ hr
      rw [Function.iterate_succ_apply']
      cases hmj0 : m + j with
      | zero =>
        have hm0 : m = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hm0; subst hj0
        simp only [zero_add, Function.iterate_zero_apply, pow_one] at hr ⊢
        simp only [↓reduceIte] at hg
        have hbase := cylSum_fullR0_base_and_total_b32 hL γ g
        have hr12 : r = 1 ∨ r = 2 := by have := mem_U3_iff_b32.1 hr; omega
        rcases hr12 with rfl | rfl
        · rw [hbase.1, hg, mul_zero]
        · rw [hbase.2.1, hg, mul_zero]
      | succ t =>
        have h1 : m + (j + 1) = (m + j) + 1 := by omega
        rw [h1] at hr ⊢
        rw [cylSum_fullR0_step_b32 (by omega) (by omega) γ _ hr]
        unfold liftOpR
        dsimp only
        have hzero_sum : (∑ n ∈ Finset.range (2 * 3 ^ (m + j + 1 - 1)),
            ((2 : ℝ) ^ (-γ) / h3 γ) ^ n *
              (let w := (2 ^ n * r) % 3 ^ (m + j + 1)
               if w % 9 = 2 ∨ w % 9 = 8 then
                 ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ (m + j) = oddBase3 (m + j + 1) w),
                   ((fullR0 γ L)^[j] g) x
               else 0)) = 0 := by
          refine Finset.sum_eq_zero fun n _ => ?_
          dsimp only
          split_ifs with hact
          · have hw_U : (2 ^ n * r) % 3 ^ (m + j + 1) ∈ U3 (m + j + 1) := by
              rw [← dbl3_iterate_eq_b32 (mem_U3_iff_b32.1 hr).1 n]
              exact dbl3_iterate_mem_U3_b32 (by omega) hr n
            have hw_A : (2 ^ n * r) % 3 ^ (m + j + 1) ∈ Act3 (m + j + 1) :=
              mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hw_U).1, hact⟩
            have hob_U : oddBase3 (m + j + 1) ((2 ^ n * r) % 3 ^ (m + j + 1)) ∈ U3 (m + j) := by
              have h := oddBase3_mem_U3_b32 (by omega : 2 ≤ m + j + 1) hw_A
              simpa using h
            rw [ih (by omega) _ (by omega) hob_U, mul_zero]
          · simp
        rw [hzero_sum, mul_zero, mul_zero]
  intro u hu
  have hL_eq : m + (L - m) = L := by omega
  have h := hstep_ind (L - m) (by omega) u (by omega) (by rwa [hL_eq])
  rw [hL_eq] at h
  have hsing : (U3 L).filter (fun x => x % 3 ^ L = u) = ({u} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hmod⟩; rwa [Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hx).1] at hmod
    · rintro rfl; exact ⟨hu, Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hu).1⟩
  rw [hsing, Finset.sum_singleton] at h
  exact h

private lemma fullR0_pow_L_rank_one_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (g : ℕ → ℝ)
    {u : ℕ} (hu : u ∈ U3 L) :
    ((fullR0 γ L)^[L] g) u = (perronZ γ L u / ((U3 L).card : ℝ)) * ∑ w ∈ U3 L, g w := by
  set S0 := ∑ w ∈ U3 L, g w
  let h : ℕ → ℝ := fun w => g w - (S0 / ((U3 L).card : ℝ)) * perronZ γ L w
  have hsum_zero : ∑ w ∈ U3 L, h w = 0 := by
    dsimp only [h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, perronZ_sum_U3_b32 (by omega) γ,
      div_mul_cancel₀ _ (ne_of_gt (card_U3_pos_b32 (by omega)))]
    ring
  have hann := fullR0_iter_annihilate_b32 hL γ 0 (by omega) h (by simpa using hsum_zero) u hu
  simp only [Nat.sub_zero] at hann
  have hlin : ∀ k : ℕ, ∀ v ∈ U3 L,
      ((fullR0 γ L)^[k] h) v =
        ((fullR0 γ L)^[k] g) v - (S0 / ((U3 L).card : ℝ)) * perronZ γ L v := by
    intro k
    induction k with
    | zero => intro v _; simp [h]
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [fullR0_congr_U3_b32 hL γ ih hv]
      have h1 : fullR0 γ L (fun w => ((fullR0 γ L)^[n] g) w +
            (-(S0 / ((U3 L).card : ℝ))) * perronZ γ L w) v =
          fullR0 γ L ((fullR0 γ L)^[n] g) v +
            (-(S0 / ((U3 L).card : ℝ))) * fullR0 γ L (perronZ γ L) v := by
        rw [(fullR0_linear_b32 γ _ _ 1 v).1, (fullR0_linear_b32 γ _ (fun _ => 0) _ v).2]
      have hsub_eq : (fun w => ((fullR0 γ L)^[n] g) w - (S0 / ((U3 L).card : ℝ)) * perronZ γ L w) =
          (fun w => ((fullR0 γ L)^[n] g) w + (-(S0 / ((U3 L).card : ℝ))) * perronZ γ L w) := by
        funext w; ring
      rw [hsub_eq, h1, fullR0_perronZ_b32 hL γ hv]
      ring
  have hL_eq := hlin L u hu
  rw [hann] at hL_eq
  linarith [show S0 / ((U3 L).card : ℝ) * perronZ γ L u = perronZ γ L u / ((U3 L).card : ℝ) * S0 by ring]

private lemma cylProjZ_zero_cyl_sum_b32 {L m : ℕ} (hL : 2 ≤ L) (hmL : m ≤ L - 1) (γ : ℝ)
    (f : ℕ → ℝ) :
    if m = 0 then
      ∑ w ∈ U3 L, perronZ γ L w * (f w - cylProjZ γ L m f w) = 0
    else
      ∀ r ∈ U3 m, ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r),
        perronZ γ L w * (f w - cylProjZ γ L m f w) = 0 := by
  split_ifs with hm0
  · subst hm0
    unfold cylProjZ
    simp only [↓reduceIte]
    have h1 : ∑ w ∈ U3 L, perronZ γ L w * (f w - ∑ x ∈ U3 L, piZ γ L x * f x) =
        (∑ w ∈ U3 L, perronZ γ L w * f w) -
          (∑ w ∈ U3 L, perronZ γ L w) * (∑ x ∈ U3 L, piZ γ L x * f x) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h1, perronZ_sum_U3_b32 (by omega) γ]
    have h2 : ∑ x ∈ U3 L, piZ γ L x * f x =
        (∑ x ∈ U3 L, perronZ γ L x * f x) / ((U3 L).card : ℝ) := by
      unfold piZ; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h2, mul_div_cancel₀ _ (ne_of_gt (card_U3_pos_b32 (by omega))), sub_self]
  · intro r hr
    have hm1 : 1 ≤ m := by omega
    have hden_pos : 0 < ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), perronZ γ L x := by
      rw [sum_cyl_perronZ_b32 hm1 (by omega) γ hr]
      exact mul_pos (by positivity) (perronZ_pos_b32 hm1 γ hr)
    have hconst : ∀ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r),
        cylProjZ γ L m f w =
          (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), perronZ γ L x * f x) /
            (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), perronZ γ L x) := by
      intro w hw
      have hwr : w % 3 ^ m = r := (Finset.mem_filter.1 hw).2
      unfold cylProjZ
      simp only [hm0, ↓reduceIte, hwr]
      unfold piZ
      have hnum : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r),
          perronZ γ L x / ((U3 L).card : ℝ) * f x =
          (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), perronZ γ L x * f x) / ((U3 L).card : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
      have hden : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r),
          perronZ γ L x / ((U3 L).card : ℝ) =
          (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), perronZ γ L x) / ((U3 L).card : ℝ) :=
        (Finset.sum_div _ _ _).symm
      rw [hnum, hden, div_div_div_cancel_right₀ (ne_of_gt (card_U3_pos_b32 (by omega)))]
    have hrew : ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r),
        perronZ γ L w * (f w - cylProjZ γ L m f w) =
        ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r),
          (perronZ γ L w * f w - perronZ γ L w *
            ((∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), perronZ γ L x * f x) /
              (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), perronZ γ L x))) := by
      refine Finset.sum_congr rfl fun w hw => by rw [hconst w hw]; ring
    rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_cancel₀ _ (ne_of_gt hden_pos), sub_self]

private lemma cylProjZ_tower_zero_sum_b32 {L m : ℕ} (hL : 2 ≤ L) (hmL : m ≤ L - 1) (γ : ℝ)
    (f : ℕ → ℝ) :
    if m = 0 then
      ∑ w ∈ U3 L, perronZ γ L w * waveletZ γ L m f w = 0
    else
      ∀ r ∈ U3 m, ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r),
        perronZ γ L w * waveletZ γ L m f w = 0 := by
  have hproj_tower : ∀ (m : ℕ), m ≤ L - 1 →
      if m = 0 then
        ∑ w ∈ U3 L, perronZ γ L w * cylProjZ γ L 1 f w = ∑ w ∈ U3 L, perronZ γ L w * f w
      else
        ∀ r ∈ U3 m, ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r),
          perronZ γ L w * cylProjZ γ L (m + 1) f w =
            ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r), perronZ γ L w * f w := by
    intro k hkL
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      have hmaps : ∀ w ∈ U3 L, w % 3 ∈ U3 1 := fun w hw => by
        rw [mem_U3_iff_b32] at hw ⊢
        exact ⟨Nat.mod_lt _ (by norm_num), by rw [Nat.mod_mod]; exact hw.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps,
        ← Finset.sum_fiberwise_of_maps_to hmaps (f := fun w => perronZ γ L w * f w)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hden_pos : 0 < ∑ x ∈ (U3 L).filter (fun x => x % 3 = r), perronZ γ L x := by
        have h1 := sum_cyl_perronZ_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) γ hr
        simp only [pow_one] at h1
        rw [h1]
        exact mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ hr)
      have hconst : ∀ w ∈ (U3 L).filter (fun w => w % 3 = r),
          cylProjZ γ L 1 f w =
            (∑ x ∈ (U3 L).filter (fun x => x % 3 = r), perronZ γ L x * f x) /
              (∑ x ∈ (U3 L).filter (fun x => x % 3 = r), perronZ γ L x) := by
        intro w hw
        have hwr : w % 3 = r := (Finset.mem_filter.1 hw).2
        unfold cylProjZ
        simp only [one_ne_zero, ↓reduceIte, pow_one, hwr]
        unfold piZ
        have hnum : ∑ x ∈ (U3 L).filter (fun x => x % 3 = r),
            perronZ γ L x / ((U3 L).card : ℝ) * f x =
            (∑ x ∈ (U3 L).filter (fun x => x % 3 = r), perronZ γ L x * f x) / ((U3 L).card : ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hnum, ← Finset.sum_div, div_div_div_cancel_right₀ (ne_of_gt (card_U3_pos_b32 (by omega)))]
      calc ∑ w ∈ (U3 L).filter (fun w => w % 3 = r), perronZ γ L w * cylProjZ γ L 1 f w
          = ∑ w ∈ (U3 L).filter (fun w => w % 3 = r),
              perronZ γ L w * ((∑ x ∈ (U3 L).filter (fun x => x % 3 = r), perronZ γ L x * f x) /
                (∑ x ∈ (U3 L).filter (fun x => x % 3 = r), perronZ γ L x)) :=
              Finset.sum_congr rfl fun w hw => by rw [hconst w hw]
        _ = (∑ w ∈ (U3 L).filter (fun w => w % 3 = r), perronZ γ L w) *
              ((∑ x ∈ (U3 L).filter (fun x => x % 3 = r), perronZ γ L x * f x) /
                (∑ x ∈ (U3 L).filter (fun x => x % 3 = r), perronZ γ L x)) :=
              (Finset.sum_mul _ _ _).symm
        _ = ∑ x ∈ (U3 L).filter (fun x => x % 3 = r), perronZ γ L x * f x :=
              mul_div_cancel₀ _ (ne_of_gt hden_pos)
    · simp only [hk0, ↓reduceIte]
      intro r hr
      have hk1 : 1 ≤ k := by omega
      have hdvd : 3 ^ k ∣ 3 ^ (k + 1) := Nat.pow_dvd_pow 3 (by omega)
      have hmaps : ∀ w ∈ (U3 L).filter (fun w => w % 3 ^ k = r),
          w % 3 ^ (k + 1) ∈ (U3 (k + 1)).filter (fun s => s % 3 ^ k = r) := by
        intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        refine ⟨mem_U3_iff_b32.2 ⟨Nat.mod_lt _ (pow_three_pos_b32 (k + 1)), ?_⟩, ?_⟩
        · rw [Nat.mod_mod_of_dvd _ ⟨3 ^ k, pow_three_succ_pred_b32 (by omega)⟩]
          exact (mem_U3_iff_b32.1 hw.1).2
        · rw [Nat.mod_mod_of_dvd _ hdvd]; exact hw.2
      rw [← Finset.sum_fiberwise_of_maps_to hmaps,
        ← Finset.sum_fiberwise_of_maps_to hmaps (f := fun w => perronZ γ L w * f w)]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [Finset.mem_filter] at hs
      have hfilt_eq : ((U3 L).filter (fun w => w % 3 ^ k = r)).filter (fun w => w % 3 ^ (k + 1) = s) =
          (U3 L).filter (fun w => w % 3 ^ (k + 1) = s) := by
        ext w; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨hw, _⟩, hms⟩; exact ⟨hw, hms⟩
        · rintro ⟨hw, hms⟩; refine ⟨⟨hw, ?_⟩, hms⟩
          rw [← Nat.mod_mod_of_dvd w hdvd, hms]; exact hs.2
      rw [hfilt_eq]
      have hden_pos : 0 < ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ (k + 1) = s), perronZ γ L x := by
        rw [sum_cyl_perronZ_b32 (by omega) (by omega) γ hs.1]
        exact mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ hs.1)
      have hconst : ∀ w ∈ (U3 L).filter (fun w => w % 3 ^ (k + 1) = s),
          cylProjZ γ L (k + 1) f w =
            (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ (k + 1) = s), perronZ γ L x * f x) /
              (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ (k + 1) = s), perronZ γ L x) := by
        intro w hw
        have hws : w % 3 ^ (k + 1) = s := (Finset.mem_filter.1 hw).2
        unfold cylProjZ
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hws]
        unfold piZ
        have hnum : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ (k + 1) = s),
            perronZ γ L x / ((U3 L).card : ℝ) * f x =
            (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ (k + 1) = s), perronZ γ L x * f x) / ((U3 L).card : ℝ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hnum, ← Finset.sum_div, div_div_div_cancel_right₀ (ne_of_gt (card_U3_pos_b32 (by omega)))]
      calc ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ (k + 1) = s),
              perronZ γ L w * cylProjZ γ L (k + 1) f w
          = (∑ w ∈ (U3 L).filter (fun w => w % 3 ^ (k + 1) = s), perronZ γ L w) *
              ((∑ x ∈ (U3 L).filter (fun x => x % 3 ^ (k + 1) = s), perronZ γ L x * f x) /
                (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ (k + 1) = s), perronZ γ L x)) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w hw => by rw [hconst w hw]
        _ = ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ (k + 1) = s), perronZ γ L x * f x :=
              mul_div_cancel₀ _ (ne_of_gt hden_pos)
  have h1 := cylProjZ_zero_cyl_sum_b32 hL hmL γ f
  have h2 := hproj_tower m hmL
  split_ifs with hm0
  · subst hm0
    simp only [↓reduceIte] at h1 h2
    unfold waveletZ
    simp only [mul_sub, Finset.sum_sub_distrib] at h1 ⊢
    linarith
  · simp only [hm0, ↓reduceIte] at h1 h2
    intro r hr
    unfold waveletZ
    have h1r := h1 r hr
    have h2r := h2 r hr
    simp only [mul_sub, Finset.sum_sub_distrib] at h1r ⊢
    linarith

/-- **`§3` (`[MC3]` + `[MD3]` — Exact Cylinder-Shift Intertwining, `6`-Line Triangular `π_z`-Wavelet Annihilation, & `4`-Line Exact Rank-`1` Perfect Sampler `M_{z, L}^L = 1 · π_z^T`)**:
For EVERY `L ≥ 2`, EVERY `γ : ℝ`, and EVERY `f : ℕ → ℝ`:
1. **Markov Structure, Exact `π_z` Stationarity, & `L^∞` Contraction**:
   `fullR0 γ L (perronZ γ L) = perronZ γ L`, `fullMZKer γ L` is a nonnegative row-stochastic Markov
   kernel on `U3 L`, `∑ u ∈ U3 L, piZ γ L u * fullMZ γ L f u = ∑ w ∈ U3 L, piZ γ L w * f w`,
   `markovPush (U3 L) (fullMZKer γ L) (piZ γ L) w = piZ γ L w`, and `linfU3 L ((fullMZ γ L)^[j] f) ≤ linfU3 L f`.
2. **Exact Cylinder-Shift Intertwining (`∀ g : ℕ → ℝ`)**:
   - `m = 0 → 1`: `∑_{u ≡ s mod 3} fullR0 g = (perronZ γ 1 s / 2) ∑_{U3 L} g` (`s ∈ {1, 2}`) and
     `∑_{U3 L} fullR0 g = ∑_{U3 L} g`;
   - `1 ≤ m ≤ L - 1`: `∑_{u ≡ s mod 3^{m+1}} fullR0 g = (1 / 3) liftOpR (m + 1) γ (CylSum_m g) s`.
3. **`6`-Line Exact Triangular `π_z`-Wavelet Annihilation (`[MD3]`!)**:
   - `∀ 0 ≤ m ≤ L - 1, ∀ u ∈ U3 L, ((fullMZ γ L)^[L - m] (waveletZ γ L m f)) u = 0`;
   - `∀ 0 ≤ j ≤ L, ∀ u ∈ U3 L, ((fullMZ γ L)^[j] f) u = ((fullMZ γ L)^[j] (cylProjZ γ L (L - j) f)) u`.
4. **`4`-Line Exact Rank-`1` Perfect Sampler (`[MC3]`!)**:
   - `∀ u ∈ U3 L, ((fullMZ γ L)^[L] f) u = ∑ w ∈ U3 L, piZ γ L w * f w`;
   - `∀ u, w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) L u w = piZ γ L w`;
   - `dobrushinTV (U3 L) (markovPow (U3 L) (fullMZKer γ L) L) = 0`. -/
theorem exact_cylinder_intertwining_triangular_wavelet_annihilation_and_rank_one_perfect_sampler :
    (∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ L →
      (∀ u ∈ U3 L, fullR0 γ L (perronZ γ L) u = perronZ γ L u) ∧
      (∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 ≤ fullMZKer γ L u w) ∧
      (∀ u ∈ U3 L, ∑ w ∈ U3 L, fullMZKer γ L u w = 1) ∧
      (∑ u ∈ U3 L, piZ γ L u * fullMZ γ L f u = ∑ w ∈ U3 L, piZ γ L w * f w) ∧
      (∀ w ∈ U3 L, markovPush (U3 L) (fullMZKer γ L) (piZ γ L) w = piZ γ L w) ∧
      (∀ j : ℕ, linfU3 L ((fullMZ γ L)^[j] f) ≤ linfU3 L f)) ∧
    (∀ (L : ℕ) (γ : ℝ) (g : ℕ → ℝ), 2 ≤ L →
      (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), fullR0 γ L g u =
        (perronZ γ 1 1 / 2) * ∑ w ∈ U3 L, g w) ∧
      (∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), fullR0 γ L g u =
        (perronZ γ 1 2 / 2) * ∑ w ∈ U3 L, g w) ∧
      (∑ u ∈ U3 L, fullR0 γ L g u = ∑ w ∈ U3 L, g w) ∧
      (∀ m : ℕ, 1 ≤ m → m + 1 ≤ L → ∀ s ∈ U3 (m + 1),
        ∑ u ∈ (U3 L).filter (fun u => u % 3 ^ (m + 1) = s), fullR0 γ L g u =
          (1 / 3 : ℝ) * liftOpR (m + 1) γ
            (fun r => ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r), g w) s)) ∧
    (∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ L →
      (∀ m : ℕ, m ≤ L - 1 → ∀ u ∈ U3 L, ((fullMZ γ L)^[L - m] (waveletZ γ L m f)) u = 0) ∧
      (∀ j : ℕ, j ≤ L → ∀ u ∈ U3 L,
        ((fullMZ γ L)^[j] f) u = ((fullMZ γ L)^[j] (cylProjZ γ L (L - j) f)) u)) ∧
    (∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ L →
      (∀ u ∈ U3 L, ((fullMZ γ L)^[L] f) u = ∑ w ∈ U3 L, piZ γ L w * f w) ∧
      (∀ u ∈ U3 L, ∀ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) L u w = piZ γ L w) ∧
      dobrushinTV (U3 L) (markovPow (U3 L) (fullMZKer γ L) L) = 0) := by
  have hstat_fn : ∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ L →
      ∑ u ∈ U3 L, piZ γ L u * fullMZ γ L f u = ∑ w ∈ U3 L, piZ γ L w * f w := by
    intro L γ f hL
    have h1 : ∑ u ∈ U3 L, piZ γ L u * fullMZ γ L f u =
        (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, fullR0 γ L (fun w => perronZ γ L w * f w) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      unfold piZ fullMZ
      have hzu := ne_of_gt (perronZ_pos_b32 (by omega) γ hu)
      field_simp [hzu]
    rw [h1, (cylSum_fullR0_base_and_total_b32 hL γ _).2.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by unfold piZ; ring
  have hrank_fn : ∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ L → ∀ u ∈ U3 L,
      ((fullMZ γ L)^[L] f) u = ∑ w ∈ U3 L, piZ γ L w * f w := by
    intro L γ f hL u hu
    rw [fullMZ_iter_eq_fullR0_b32 hL γ f L u hu, fullR0_pow_L_rank_one_b32 hL γ _ hu]
    have hzu := ne_of_gt (perronZ_pos_b32 (by omega) γ hu)
    have hrew : perronZ γ L u / ((U3 L).card : ℝ) * (∑ w ∈ U3 L, perronZ γ L w * f w) /
        perronZ γ L u = (∑ w ∈ U3 L, perronZ γ L w * f w) / ((U3 L).card : ℝ) := by
      field_simp [hzu]
    rw [hrew, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => by unfold piZ; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L γ f hL
    refine ⟨fun u hu => fullR0_perronZ_b32 hL γ hu,
      fun u hu _ _ => fullMZKer_nonneg_b32 hL γ hu,
      fun u hu => fullMZKer_row_sum_b32 hL γ hu,
      hstat_fn L γ f hL, ?_, fun j => fullMZ_linf_contract_b32 hL γ f j⟩
    intro w hw
    have h := hstat_fn L γ (fun x => if x = w then 1 else 0) hL
    have hrhs : ∑ x ∈ U3 L, piZ γ L x * (if x = w then 1 else 0) = piZ γ L w := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro x _ hxw; simp [hxw]
      · intro hnw; exact absurd hw hnw
    rw [hrhs] at h
    rw [← h]
    unfold markovPush fullMZKer
    rfl
  · intro L γ g hL
    have hb := cylSum_fullR0_base_and_total_b32 hL γ g
    exact ⟨hb.1, hb.2.1, hb.2.2, fun m hm hmL s hs => cylSum_fullR0_step_b32 hm hmL γ g hs⟩
  · intro L γ f hL
    constructor
    · intro m hmL u hu
      rw [fullMZ_iter_eq_fullR0_b32 hL γ (waveletZ γ L m f) (L - m) u hu]
      have hann := fullR0_iter_annihilate_b32 hL γ m hmL
        (fun w => perronZ γ L w * waveletZ γ L m f w) (cylProjZ_tower_zero_sum_b32 hL hmL γ f) u hu
      rw [hann, zero_div]
    · intro j hj u hu
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Function.iterate_zero_apply, Nat.sub_zero]
        unfold cylProjZ
        have hL0 : L ≠ 0 := by omega
        simp only [hL0, ↓reduceIte]
        have hsing : (U3 L).filter (fun w => w % 3 ^ L = u % 3 ^ L) = ({u} : Finset ℕ) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
          rw [Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hu).1]
          constructor
          · rintro ⟨hw, hmod⟩; rwa [Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hw).1] at hmod
          · rintro rfl; exact ⟨hu, Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hu).1⟩
        rw [hsing, Finset.sum_singleton, Finset.sum_singleton,
          mul_div_cancel_left₀ _ (ne_of_gt (piZ_pos_b32 (by omega) γ hu))]
      · set m := L - j
        have hmL : m ≤ L - 1 := by omega
        have hj_eq : L - m = j := by omega
        have hzero := fullR0_iter_annihilate_b32 hL γ m hmL
          (fun w => perronZ γ L w * (f w - cylProjZ γ L m f w))
          (cylProjZ_zero_cyl_sum_b32 hL hmL γ f) u hu
        rw [hj_eq] at hzero
        have hdiff : ((fullMZ γ L)^[j] (fun w => f w - cylProjZ γ L m f w)) u = 0 := by
          rw [fullMZ_iter_eq_fullR0_b32 hL γ _ j u hu, hzero, zero_div]
        rw [fullMZ_iter_eq_markovPow_b32 hL γ f j u hu,
          fullMZ_iter_eq_markovPow_b32 hL γ (cylProjZ γ L m f) j u hu]
        rw [fullMZ_iter_eq_markovPow_b32 hL γ _ j u hu] at hdiff
        simp only [mul_sub, Finset.sum_sub_distrib] at hdiff
        linarith
  · intro L γ f hL
    have hpow : ∀ u ∈ U3 L, ∀ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) L u w = piZ γ L w := by
      intro u hu w hw
      have h1 := hrank_fn L γ (fun x => if x = w then 1 else 0) hL u hu
      rw [fullMZ_iter_eq_markovPow_b32 hL γ _ L u hu] at h1
      have hlhs : ∑ x ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) L u x * (if x = w then 1 else 0) =
          markovPow (U3 L) (fullMZKer γ L) L u w := by
        rw [Finset.sum_eq_single w]
        · simp
        · intro x _ hxw; simp [hxw]
        · intro hnw; exact absurd hw hnw
      have hrhs : ∑ x ∈ U3 L, piZ γ L x * (if x = w then 1 else 0) = piZ γ L w := by
        rw [Finset.sum_eq_single w]
        · simp
        · intro x _ hxw; simp [hxw]
        · intro hnw; exact absurd hw hnw
      rw [hlhs, hrhs] at h1
      exact h1
    refine ⟨hrank_fn L γ f hL, hpow, ?_⟩
    have hne := U3_nonempty_b32 (by omega : 1 ≤ L)
    obtain ⟨u0, hu0⟩ := hne
    have hpne : (U3 L ×ˢ U3 L).Nonempty := ⟨(u0, u0), Finset.mem_product.2 ⟨hu0, hu0⟩⟩
    unfold dobrushinTV
    simp only [hpne, ↓reduceDIte]
    apply le_antisymm
    · refine Finset.sup'_le hpne _ fun p hp => ?_
      have hp' := Finset.mem_product.1 hp
      unfold finTV
      have hz : ∑ w ∈ U3 L, |markovPow (U3 L) (fullMZKer γ L) L p.1 w -
          markovPow (U3 L) (fullMZKer γ L) L p.2 w| = 0 :=
        Finset.sum_eq_zero fun w hw => by rw [hpow p.1 hp'.1 w hw, hpow p.2 hp'.2 w hw, sub_self, abs_zero]
      rw [hz, mul_zero]
    · have hmem : (u0, u0) ∈ U3 L ×ˢ U3 L := Finset.mem_product.2 ⟨hu0, hu0⟩
      have hle := Finset.le_sup' (f := fun p : ℕ × ℕ =>
        finTV (U3 L) (markovPow (U3 L) (fullMZKer γ L) L p.1)
          (markovPow (U3 L) (fullMZKer γ L) L p.2)) hmem
      have hnn : 0 ≤ finTV (U3 L) (markovPow (U3 L) (fullMZKer γ L) L u0)
          (markovPow (U3 L) (fullMZKer γ L) L u0) := by
        unfold finTV; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      exact le_trans hnn hle

/-! ### §4: Exact Stationary Path-KL, `Δ_0^{(z)}(kl_path) = 0`, `kl_path ≤ log (11 / 2)`, `10`-Line Unconditional Log-Sum Proof (`[MF3]`), Bretagnolle–Huber Overlap on `M_{B, L}^L`, & Pure-Entropy Global Descent Knockout Bridge -/

private lemma klPathFull_func_eq_b32 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    perronZ γ L u * klPathFull γ L u -
        ((2 : ℝ) ^ (-γ) / h3 γ) * (perronZ γ L (dbl3 L u) * klPathFull γ L (dbl3 L u)) =
      perronZ γ L u * klStepTB γ L u := by
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hP_pos : 0 < P := by positivity
  have hden : 1 - p0 ^ P ≠ 0 := ne_of_gt (sub_pos.2
    (pow_lt_one₀ (le_of_lt (p0_pos_b32 γ)) (p0_lt_one_b32 γ) (ne_of_gt hP_pos)))
  have hzu := ne_of_gt (perronZ_pos_b32 hL γ hu)
  have hz2u := ne_of_gt (perronZ_pos_b32 hL γ (mem_U3_dbl3_b32 hL hu))
  have hrew : ∀ v ∈ U3 L, perronZ γ L v * klPathFull γ L v =
      (1 / (1 - p0 ^ P)) * ∑ t ∈ Finset.range P,
        p0 ^ t * (perronZ γ L ((dbl3 L)^[t] v) * klStepTB γ L ((dbl3 L)^[t] v)) := by
    intro v hv
    have hzv := ne_of_gt (perronZ_pos_b32 hL γ hv)
    unfold klPathFull
    change perronZ γ L v * ((1 / ((1 - p0 ^ P) * perronZ γ L v)) *
        ∑ t ∈ Finset.range P, p0 ^ t * perronZ γ L ((dbl3 L)^[t] v) * klStepTB γ L ((dbl3 L)^[t] v)) = _
    have hsum_eq : ∑ t ∈ Finset.range P,
        p0 ^ t * perronZ γ L ((dbl3 L)^[t] v) * klStepTB γ L ((dbl3 L)^[t] v) =
        ∑ t ∈ Finset.range P,
          p0 ^ t * (perronZ γ L ((dbl3 L)^[t] v) * klStepTB γ L ((dbl3 L)^[t] v)) :=
      Finset.sum_congr rfl fun t _ => by ring
    rw [hsum_eq]
    field_simp [hden, hzv]
  rw [hrew u hu, hrew (dbl3 L u) (mem_U3_dbl3_b32 hL hu)]
  have hshift : p0 * ∑ t ∈ Finset.range P,
        p0 ^ t * (perronZ γ L ((dbl3 L)^[t] (dbl3 L u)) * klStepTB γ L ((dbl3 L)^[t] (dbl3 L u))) =
      ∑ t ∈ Finset.range P,
        p0 ^ (t + 1) * (perronZ γ L ((dbl3 L)^[t + 1] u) * klStepTB γ L ((dbl3 L)^[t + 1] u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Function.iterate_succ_apply, pow_succ]; ring
  have htele : (∑ t ∈ Finset.range P,
        p0 ^ t * (perronZ γ L ((dbl3 L)^[t] u) * klStepTB γ L ((dbl3 L)^[t] u))) -
      (∑ t ∈ Finset.range P,
        p0 ^ (t + 1) * (perronZ γ L ((dbl3 L)^[t + 1] u) * klStepTB γ L ((dbl3 L)^[t + 1] u))) =
      (1 - p0 ^ P) * (perronZ γ L u * klStepTB γ L u) := by
    rw [← Finset.sum_sub_distrib]
    have hsum : ∀ n : ℕ, ∑ t ∈ Finset.range n,
        (p0 ^ t * (perronZ γ L ((dbl3 L)^[t] u) * klStepTB γ L ((dbl3 L)^[t] u)) -
          p0 ^ (t + 1) * (perronZ γ L ((dbl3 L)^[t + 1] u) * klStepTB γ L ((dbl3 L)^[t + 1] u))) =
        perronZ γ L u * klStepTB γ L u -
          p0 ^ n * (perronZ γ L ((dbl3 L)^[n] u) * klStepTB γ L ((dbl3 L)^[n] u)) := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    rw [hsum P, dbl3_iterate_period_b32 hL hu]
    ring
  have hcomb : (1 / (1 - p0 ^ P)) * (∑ t ∈ Finset.range P,
        p0 ^ t * (perronZ γ L ((dbl3 L)^[t] u) * klStepTB γ L ((dbl3 L)^[t] u))) -
      p0 * ((1 / (1 - p0 ^ P)) * ∑ t ∈ Finset.range P,
        p0 ^ t * (perronZ γ L ((dbl3 L)^[t] (dbl3 L u)) * klStepTB γ L ((dbl3 L)^[t] (dbl3 L u)))) =
      (1 / (1 - p0 ^ P)) * ((1 - p0 ^ P) * (perronZ γ L u * klStepTB γ L u)) := by
    calc _ = (1 / (1 - p0 ^ P)) * ((∑ t ∈ Finset.range P,
            p0 ^ t * (perronZ γ L ((dbl3 L)^[t] u) * klStepTB γ L ((dbl3 L)^[t] u))) -
          p0 * ∑ t ∈ Finset.range P,
            p0 ^ t * (perronZ γ L ((dbl3 L)^[t] (dbl3 L u)) * klStepTB γ L ((dbl3 L)^[t] (dbl3 L u)))) := by ring
      _ = (1 / (1 - p0 ^ P)) * ((1 - p0 ^ P) * (perronZ γ L u * klStepTB γ L u)) := by
            rw [hshift, htele]
  rw [hcomb]
  field_simp [hden]

private lemma klStepTB_inact_zero_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L)
    (hinact : ¬ (u % 9 = 2 ∨ u % 9 = 8)) :
    klStepTB γ L u = 0 := by
  have hpt := pDblT_add_pActT_b32 hL γ hu
  have hactT : pActT γ L u = 0 := by unfold pActT; simp only [hinact, ↓reduceIte]
  have hdblT : pDblT γ L u = 1 := by linarith
  have hdblB : pDblB γ L u = 1 := by
    unfold pDblB pbDoubleWeight bellmanOp
    simp only [hinact, ↓reduceIte, add_zero]
    exact div_self (ne_of_gt (mul_pos (by positivity)
      (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hu))))
  unfold klStepTB
  simp only [hinact, ↓reduceIte, hdblT, hdblB, div_one, Real.log_one, mul_zero, add_zero]

private lemma klPathFull_nonneg_b32 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {u : ℕ} (hu : u ∈ U3 L) :
    0 ≤ klPathFull γ L u := by
  have hkl_nn := (exact_jump_chains_MZ_ML_one_step_KL_identity_unconditional_jensen_dobrushin_bridge_and_zero_table_knockout.1
    L γ hL hγ1).1
  unfold klPathFull
  have hP_pos : 0 < 2 * 3 ^ (L - 1) := by positivity
  have hp0_pos := p0_pos_b32 γ
  have hden_pos : 0 < 1 - ((2 : ℝ) ^ (-γ) / h3 γ) ^ (2 * 3 ^ (L - 1)) :=
    sub_pos.2 (pow_lt_one₀ (le_of_lt hp0_pos) (p0_lt_one_b32 γ) (ne_of_gt hP_pos))
  have hzu_pos := perronZ_pos_b32 (by omega) γ hu
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
  have hm := dbl3_iterate_mem_U3_b32 (by omega) hu t
  exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hp0_pos) t)
    (le_of_lt (perronZ_pos_b32 (by omega) γ hm))) (hkl_nn _ hm)

private lemma klPathFull_stat_and_delta0_b32 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1) :
    let p : ℝ := 1 - (2 : ℝ) ^ (-γ) / h3 γ
    let E : ℝ := ∑ w ∈ U3 L, piZ γ L w * klPathFull γ L w
    E = (1 / p) * (∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w) ∧
    E ≤ (9 / 2 : ℝ) * fwdKL γ L ∧
    (∀ u ∈ U3 L, cylProjZ γ L 1 (klPathFull γ L) u = E) ∧
    (∀ u ∈ U3 L, waveletZ γ L 0 (klPathFull γ L) u = 0) ∧
    (∀ u ∈ U3 L, ((fullMZ γ L)^[L - 1] (fun w => klPathFull γ L w - E)) u = 0) := by
  dsimp only
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  set p : ℝ := 1 - p0
  set E : ℝ := ∑ w ∈ U3 L, piZ γ L w * klPathFull γ L w
  have hp_pos : 0 < p := one_sub_p0_pos_b32 γ
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hcard_pos := card_U3_pos_b32 (by omega : 1 ≤ L)
  have hcard_ne := ne_of_gt hcard_pos
  -- Step 1: Sum `z(u) kl_p(u) - p0 z(2u) kl_p(2u) = z(u) kl_s(u)` over `U3 L`.
  have hsum_dbl : ∑ u ∈ U3 L, perronZ γ L (dbl3 L u) * klPathFull γ L (dbl3 L u) =
      ∑ u ∈ U3 L, perronZ γ L u * klPathFull γ L u := by
    refine Finset.sum_bij (fun u _ => dbl3 L u) (fun u hu => mem_U3_dbl3_b32 (by omega) hu) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      have h1 := congrArg (half3 L) hab
      rwa [half3_dbl3_b32 (mem_U3_iff_b32.1 ha).1, half3_dbl3_b32 (mem_U3_iff_b32.1 hb).1] at h1
    · intro v hv
      exact ⟨half3 L v, mem_U3_half3_b32 (by omega) hv, dbl3_half3_b32 (mem_U3_iff_b32.1 hv).1⟩
  have hE_eq : E = (1 / p) * (∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w) := by
    have hsum : ∑ u ∈ U3 L, perronZ γ L u * klStepTB γ L u =
        p * ∑ u ∈ U3 L, perronZ γ L u * klPathFull γ L u := by
      have h1 : ∑ u ∈ U3 L, perronZ γ L u * klStepTB γ L u =
          ∑ u ∈ U3 L, (perronZ γ L u * klPathFull γ L u -
            p0 * (perronZ γ L (dbl3 L u) * klPathFull γ L (dbl3 L u))) :=
        Finset.sum_congr rfl fun u hu => (klPathFull_func_eq_b32 (by omega) γ hu).symm
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_dbl]
      ring
    have hpi_p : E = (∑ u ∈ U3 L, perronZ γ L u * klPathFull γ L u) / ((U3 L).card : ℝ) := by
      unfold E piZ; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u _ => by ring
    have hpi_s : ∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w =
        (∑ u ∈ U3 L, perronZ γ L u * klStepTB γ L u) / ((U3 L).card : ℝ) := by
      unfold piZ; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [hpi_p, hpi_s, hsum]
    field_simp [hp_ne, hcard_ne]
  have hE_le : E ≤ (9 / 2 : ℝ) * fwdKL γ L := by
    have hstep := (exact_jump_chains_MZ_ML_one_step_KL_identity_unconditional_jensen_dobrushin_bridge_and_zero_table_knockout.1
      L γ hL hγ1).2.2
    rw [hE_eq]
    have h1 := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 1 / p by positivity)
    have h2 : (1 / p) * (p * ((9 / 2 : ℝ) * fwdKL γ L)) = (9 / 2 : ℝ) * fwdKL γ L := by
      field_simp [hp_ne]
    linarith
  -- Step 2: Sum over `u ≡ 1 (mod 3)` (all inactive!) ⇒ `P_1^{(z)}(kl_p)(1) = P_1^{(z)}(kl_p)(2) = E`.
  have h1_mem : 1 ∈ U3 1 := by rw [mem_U3_iff_b32]; norm_num
  have h2_mem : 2 ∈ U3 1 := by rw [mem_U3_iff_b32]; norm_num
  have hdbl1 : dbl3 1 1 = 2 := by decide
  have hS1_eq : ∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), perronZ γ L u * klPathFull γ L u =
      p0 * ∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), perronZ γ L u * klPathFull γ L u := by
    have hshift := sum_cyl_dbl3_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) h1_mem
      (fun x => perronZ γ L x * klPathFull γ L x)
    simp only [pow_one, hdbl1] at hshift
    rw [← hshift, Finset.mul_sum]
    have hdiff : (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), perronZ γ L u * klPathFull γ L u) -
        (∑ u ∈ (U3 L).filter (fun u => u % 3 = 1),
          p0 * (perronZ γ L (dbl3 L u) * klPathFull γ L (dbl3 L u))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun u hu => ?_
      simp only [Finset.mem_filter] at hu
      rw [klPathFull_func_eq_b32 (by omega) γ hu.1, klStepTB_inact_zero_b32 hL γ hu.1 (by omega),
        mul_zero]
    linarith
  have hZ1_eq : ∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), perronZ γ L u =
      p0 * ∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), perronZ γ L u := by
    have h1 := sum_cyl_perronZ_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) γ h1_mem
    have h2 := sum_cyl_perronZ_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) γ h2_mem
    simp only [pow_one] at h1 h2
    rw [h1, h2]
    have hz12 : perronZ γ 1 1 = p0 * perronZ γ 1 2 := by
      simp only [perronZ, show (1 : ℕ) % 3 = 1 by decide, show ¬ ((2 : ℕ) % 3 = 1) by decide, ↓reduceIte]
      have hh := ne_of_gt (h3_pos_b32 γ)
      have hden : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt (add_pos (by positivity) (h3_pos_b32 γ))
      change 2 * (2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) + h3 γ) =
        ((2 : ℝ) ^ (-γ) / h3 γ) * (2 * h3 γ / ((2 : ℝ) ^ (-γ) + h3 γ))
      field_simp [hh, hden]
    rw [hz12]; ring
  have hZ2_pos : 0 < ∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), perronZ γ L u := by
    have h2 := sum_cyl_perronZ_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) γ h2_mem
    simp only [pow_one] at h2; rw [h2]
    exact mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ h2_mem)
  have hZ1_pos : 0 < ∑ u ∈ (U3 L).filter (fun u => u % 3 = 1), perronZ γ L u := by
    rw [hZ1_eq]; exact mul_pos (p0_pos_b32 γ) hZ2_pos
  have hpart_num : ∑ u ∈ U3 L, perronZ γ L u * klPathFull γ L u =
      (1 + p0) * ∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), perronZ γ L u * klPathFull γ L u := by
    rw [← Finset.sum_filter_add_sum_filter_not (U3 L) (fun u => u % 3 = 1)]
    have hnot : (U3 L).filter (fun u => ¬ u % 3 = 1) = (U3 L).filter (fun u => u % 3 = 2) := by
      ext u; simp only [Finset.mem_filter, mem_U3_iff_b32]; omega
    rw [hnot, hS1_eq]; ring
  have hpart_den : ((U3 L).card : ℝ) =
      (1 + p0) * ∑ u ∈ (U3 L).filter (fun u => u % 3 = 2), perronZ γ L u := by
    rw [← perronZ_sum_U3_b32 (by omega) γ,
      ← Finset.sum_filter_add_sum_filter_not (U3 L) (fun u => u % 3 = 1)]
    have hnot : (U3 L).filter (fun u => ¬ u % 3 = 1) = (U3 L).filter (fun u => u % 3 = 2) := by
      ext u; simp only [Finset.mem_filter, mem_U3_iff_b32]; omega
    rw [hnot, hZ1_eq]; ring
  have hP1 : ∀ u ∈ U3 L, cylProjZ γ L 1 (klPathFull γ L) u = E := by
    intro u hu
    unfold cylProjZ
    simp only [one_ne_zero, ↓reduceIte, pow_one]
    have hcancel : ∀ r : ℕ,
        (∑ w ∈ (U3 L).filter (fun w => w % 3 = r), piZ γ L w * klPathFull γ L w) /
          (∑ w ∈ (U3 L).filter (fun w => w % 3 = r), piZ γ L w) =
        (∑ w ∈ (U3 L).filter (fun w => w % 3 = r), perronZ γ L w * klPathFull γ L w) /
          (∑ w ∈ (U3 L).filter (fun w => w % 3 = r), perronZ γ L w) := by
      intro r
      unfold piZ
      have h1 : ∑ w ∈ (U3 L).filter (fun w => w % 3 = r),
          perronZ γ L w / ((U3 L).card : ℝ) * klPathFull γ L w =
          (∑ w ∈ (U3 L).filter (fun w => w % 3 = r), perronZ γ L w * klPathFull γ L w) / ((U3 L).card : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun w _ => by ring
      rw [h1, ← Finset.sum_div, div_div_div_cancel_right₀ hcard_ne]
    rw [hcancel]
    have hE_div : E = (∑ w ∈ U3 L, perronZ γ L w * klPathFull γ L w) / ((U3 L).card : ℝ) := by
      unfold E piZ; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun w _ => by ring
    rw [hE_div, hpart_num, hpart_den]
    have h1p0 : 1 + p0 ≠ 0 := ne_of_gt (by linarith [p0_pos_b32 γ])
    have hp0_ne : p0 ≠ 0 := ne_of_gt (p0_pos_b32 γ)
    have hu12 : u % 3 = 1 ∨ u % 3 = 2 := by have := (mem_U3_iff_b32.1 hu).2; omega
    rcases hu12 with h1 | h2
    · rw [h1, hS1_eq, hZ1_eq, mul_div_mul_left _ _ hp0_ne, mul_div_mul_left _ _ h1p0]
    · rw [h2, mul_div_mul_left _ _ h1p0]
  have hD0 : ∀ u ∈ U3 L, waveletZ γ L 0 (klPathFull γ L) u = 0 := by
    intro u hu
    unfold waveletZ
    rw [hP1 u hu]
    unfold cylProjZ
    simp only [↓reduceIte]
    exact sub_self E
  have hLm1 : ∀ u ∈ U3 L, ((fullMZ γ L)^[L - 1] (fun w => klPathFull γ L w - E)) u = 0 := by
    intro u hu
    have hth3 := (exact_cylinder_intertwining_triangular_wavelet_annihilation_and_rank_one_perfect_sampler.2.2.1
      L γ (klPathFull γ L) hL).2 (L - 1) (by omega) u hu
    have hsub1 : L - (L - 1) = 1 := by omega
    rw [hsub1] at hth3
    have hconst : ((fullMZ γ L)^[L - 1] (fun _ => E)) u = E := by
      have h1 := fullMZ_iter_eq_markovPow_b32 hL γ (fun _ => E) (L - 1) u hu
      rw [h1, ← Finset.sum_mul]
      have hrow : ∀ k : ℕ, ∀ v ∈ U3 L, ∑ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) k v w = 1 := by
        intro k
        induction k with
        | zero =>
          intro v hv; simp only [markovPow]
          rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hwv; simp [Ne.symm hwv]
          · intro hnv; exact absurd hv hnv
        | succ n ih =>
          intro v hv; simp only [markovPow]
          rw [Finset.sum_comm]
          have h2 : ∀ x ∈ U3 L, ∑ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) n v x * fullMZKer γ L x w =
              markovPow (U3 L) (fullMZKer γ L) n v x := fun x hx => by
            rw [← Finset.mul_sum, fullMZKer_row_sum_b32 hL γ hx, mul_one]
          rw [Finset.sum_congr rfl h2, ih v hv]
      rw [hrow (L - 1) u hu, one_mul]
    have hproj_eq : ((fullMZ γ L)^[L - 1] (cylProjZ γ L 1 (klPathFull γ L))) u =
        ((fullMZ γ L)^[L - 1] (fun _ => E)) u := by
      rw [fullMZ_iter_eq_markovPow_b32 hL γ _ (L - 1) u hu,
        fullMZ_iter_eq_markovPow_b32 hL γ _ (L - 1) u hu]
      exact Finset.sum_congr rfl fun w hw => by rw [hP1 w hw]
    rw [fullMZ_iter_eq_markovPow_b32 hL γ _ (L - 1) u hu]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← fullMZ_iter_eq_markovPow_b32 hL γ (klPathFull γ L) (L - 1) u hu,
      ← fullMZ_iter_eq_markovPow_b32 hL γ (fun _ => E) (L - 1) u hu, hth3, hproj_eq, sub_self]
  exact ⟨hE_eq, hE_le, hP1, hD0, hLm1⟩

private lemma klPathFull_le_log_eleven_halves_b32 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {u : ℕ} (hu : u ∈ U3 L) :
    klPathFull γ L u ≤ Real.log (11 / 2) := by
  have hharn := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.2.2.1
    γ L hγ1 hL
  -- Step 1: Pointwise `klStepTB γ L x ≤ pActT γ L x * Real.log (11 / 2)` for ALL `x ∈ U3 L`.
  have hstep : ∀ x ∈ U3 L, klStepTB γ L x ≤ pActT γ L x * Real.log (11 / 2) := by
    intro x hx
    by_cases hact : x % 9 = 2 ∨ x % 9 = 8
    · have hxA : x ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hx).1, hact⟩
      set z0 := perronZ γ L (oddLift3 L x 0)
      set z1 := perronZ γ L (oddLift3 L x 1)
      set z2 := perronZ γ L (oddLift3 L x 2)
      set A := arithMean3 z0 z1 z2
      set G := geomMean3 z0 z1 z2
      have hz0 : 0 < z0 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxA (r := 0) (by norm_num))
      have hz1 : 0 < z1 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxA (r := 1) (by norm_num))
      have hz2 : 0 < z2 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxA (r := 2) (by norm_num))
      have hA_eq : A = perronZ γ (L - 1) (oddBase3 L x) := by
        unfold A arithMean3; rw [perronZ_sum_oddLift3_b32 hL γ hxA]; ring
      have hA_pos : 0 < A := by unfold A arithMean3; positivity
      have hG_pos : 0 < G := by unfold G geomMean3; positivity
      have hG_le_A : G ≤ A := by
        unfold G A geomMean3 arithMean3
        have ham := Real.geom_mean_le_arith_mean3_weighted (by norm_num) (by norm_num)
          (by norm_num) (le_of_lt hz0) (le_of_lt hz1) (le_of_lt hz2) (by norm_num : (1/3:ℝ) + 1/3 + 1/3 = 1)
        have hpow := pow_le_pow_left₀ (by positivity) ham 3
        have hl : (z0 ^ (1 / 3 : ℝ) * z1 ^ (1 / 3 : ℝ) * z2 ^ (1 / 3 : ℝ)) ^ 3 = z0 * z1 * z2 := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (le_of_lt hz0), ← Real.rpow_mul (le_of_lt hz1), ← Real.rpow_mul (le_of_lt hz2)]
          norm_num
        have hr : (1 / 3 * z0 + 1 / 3 * z1 + 1 / 3 * z2) ^ 3 = ((z0 + z1 + z2) / 3) ^ 3 := by ring
        have hcube : z0 * z1 * z2 ≤ ((z0 + z1 + z2) / 3) ^ 3 := by linarith
        have h1 := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      -- Harnack ratio bounds on `z0/A, z1/A, z2/A`
      have hrat_r : ∀ r < 3, (2 / 7 : ℝ) ≤ perronZ γ L (oddLift3 L x r) / A ∧
          perronZ γ L (oddLift3 L x r) / A ≤ 11 / 7 := by
        intro r hr
        have hm := oddLift3_mem_U3_b32 hL hxA hr
        have hfr := hharn _ hm
        unfold fiberRatio at hfr
        have hmod : oddLift3 L x r % 3 ^ (L - 1) = oddBase3 L x := by
          unfold oddLift3
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_U3_iff_b32.1 (oddBase3_mem_U3_b32 hL hxA)).1]
        rw [hmod, ← hA_eq] at hfr
        exact hfr
      have hAG_le : A / G ≤ 7 / 2 := by
        have h0 := (hrat_r 0 (by norm_num)).1
        have h1 := (hrat_r 1 (by norm_num)).1
        have h2 := (hrat_r 2 (by norm_num)).1
        have h27A : (2 / 7 : ℝ) * A ≤ G := by
          have hz0' : (2 / 7 : ℝ) * A ≤ z0 := (le_div_iff₀ hA_pos).1 h0
          have hz1' : (2 / 7 : ℝ) * A ≤ z1 := (le_div_iff₀ hA_pos).1 h1
          have hz2' : (2 / 7 : ℝ) * A ≤ z2 := (le_div_iff₀ hA_pos).1 h2
          unfold G geomMean3
          have hprod : ((2 / 7 : ℝ) * A) ^ 3 ≤ z0 * z1 * z2 := by
            have h12 : ((2 / 7 : ℝ) * A) * ((2 / 7 : ℝ) * A) ≤ z0 * z1 :=
              mul_le_mul hz0' hz1' (by positivity) (le_of_lt hz0)
            have h123 : ((2 / 7 : ℝ) * A) * ((2 / 7 : ℝ) * A) * ((2 / 7 : ℝ) * A) ≤ z0 * z1 * z2 :=
              mul_le_mul h12 hz2' (by positivity) (by positivity)
            linarith [show ((2 / 7 : ℝ) * A) ^ 3 = ((2 / 7 : ℝ) * A) * ((2 / 7 : ℝ) * A) * ((2 / 7 : ℝ) * A) by ring]
          have hpow := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
          norm_num at hpow
          exact hpow
        rw [div_le_iff₀ hG_pos]; linarith
      set a := pbDoubleWeight L γ (perronZ γ L) x
      set bT := ((3 : ℝ) / 2) ^ γ * A
      set bB := ((3 : ℝ) / 2) ^ γ * G
      have ha_pos : 0 < a := mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hx))
      have hbT_pos : 0 < bT := mul_pos (by positivity) hA_pos
      have hbB_pos : 0 < bB := mul_pos (by positivity) hG_pos
      have hbB_le_bT : bB ≤ bT := mul_le_mul_of_nonneg_left hG_le_A (by positivity)
      have hhz_eq : h3 γ * perronZ γ L x = a + bT := by
        have h1 := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).1 x hx
        unfold Aunif3 at h1
        simp only [hact, ↓reduceIte] at h1
        have hsum3 : (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, perronZ γ L (oddLift3 L x j) = A := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_zero, zero_add]
          unfold A arithMean3; ring
        rw [hsum3] at h1
        unfold a bT pbDoubleWeight
        linarith
      have hbel_eq : bellmanOp L γ geomMean3 (perronZ γ L) x = a + bB := by
        unfold bellmanOp a bB pbDoubleWeight G; simp only [hact, ↓reduceIte]; rfl
      have hpDblT_eq : pDblT γ L x = a / (a + bT) := by
        unfold pDblT; rw [hhz_eq]; rfl
      have hpDblB_eq : pDblB γ L x = a / (a + bB) := by
        unfold pDblB; rw [hbel_eq]
      have hpActT_eq : pActT γ L x = bT / (a + bT) := by
        unfold pActT; simp only [hact, ↓reduceIte]; rw [hhz_eq]
      have hpActB_eq : pActB γ L x = bB / (a + bB) := by
        unfold pActB pbActWeight; simp only [hact, ↓reduceIte]; rw [hbel_eq]
      have hterm1_le : pDblT γ L x * Real.log (pDblT γ L x / pDblB γ L x) ≤ 0 := by
        have hrat : pDblT γ L x / pDblB γ L x = (a + bB) / (a + bT) := by
          rw [hpDblT_eq, hpDblB_eq]
          field_simp [ne_of_gt ha_pos, ne_of_gt (add_pos ha_pos hbT_pos), ne_of_gt (add_pos ha_pos hbB_pos)]
        have hle1 : (a + bB) / (a + bT) ≤ 1 := (div_le_one (add_pos ha_pos hbT_pos)).2 (by linarith)
        rw [hrat]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (pDblT_pos_b32 (by omega) γ hx))
          (Real.log_nonpos (by positivity) hle1)
      have hactRat : pActT γ L x / pActB γ L x ≤ A / G := by
        rw [hpActT_eq, hpActB_eq]
        have h1 : bT / (a + bT) / (bB / (a + bB)) = (bT / bB) * ((a + bB) / (a + bT)) := by
          field_simp [ne_of_gt hbB_pos, ne_of_gt (add_pos ha_pos hbT_pos), ne_of_gt (add_pos ha_pos hbB_pos)]
        have h2 : bT / bB = A / G := by
          unfold bT bB; field_simp [ne_of_gt (show (0 : ℝ) < ((3 : ℝ) / 2) ^ γ by positivity), ne_of_gt hG_pos]
        rw [h1, h2]
        have hle1 : (a + bB) / (a + bT) ≤ 1 := (div_le_one (add_pos ha_pos hbT_pos)).2 (by linarith)
        nlinarith [div_pos hA_pos hG_pos]
      have hlog_r : ∀ r < 3,
          Real.log ((pActT γ L x * (perronZ γ L (oddLift3 L x r) / (3 * A))) / (pActB γ L x / 3)) ≤
            Real.log (11 / 2) := by
        intro r hr
        have hzr := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxA hr)
        have hpB_pos : 0 < pActB γ L x := by rw [hpActB_eq]; positivity
        have hpT_pos : 0 < pActT γ L x := by rw [hpActT_eq]; positivity
        have hsimp : (pActT γ L x * (perronZ γ L (oddLift3 L x r) / (3 * A))) / (pActB γ L x / 3) =
            (pActT γ L x / pActB γ L x) * (perronZ γ L (oddLift3 L x r) / A) := by
          field_simp [ne_of_gt hpB_pos, ne_of_gt hA_pos]
        rw [hsimp]
        refine Real.log_le_log (mul_pos (div_pos hpT_pos hpB_pos) (div_pos hzr hA_pos)) ?_
        have h1 := le_trans hactRat hAG_le
        have h2 := (hrat_r r hr).2
        have h3 := mul_le_mul h1 h2 (le_of_lt (div_pos hzr hA_pos)) (by norm_num)
        linarith
      unfold klStepTB
      simp only [hact, ↓reduceIte]
      have hsum_w : z0 / (3 * A) + z1 / (3 * A) + z2 / (3 * A) = 1 := by
        unfold A arithMean3; field_simp [ne_of_gt (by positivity : 0 < z0 + z1 + z2)]
      have hle_in :
          (z0 / (3 * A)) * Real.log ((pActT γ L x * (z0 / (3 * A))) / (pActB γ L x / 3)) +
          (z1 / (3 * A)) * Real.log ((pActT γ L x * (z1 / (3 * A))) / (pActB γ L x / 3)) +
          (z2 / (3 * A)) * Real.log ((pActT γ L x * (z2 / (3 * A))) / (pActB γ L x / 3)) ≤
            Real.log (11 / 2) := by
        have h0 := mul_le_mul_of_nonneg_left (hlog_r 0 (by norm_num)) (show 0 ≤ z0 / (3 * A) by positivity)
        have h1 := mul_le_mul_of_nonneg_left (hlog_r 1 (by norm_num)) (show 0 ≤ z1 / (3 * A) by positivity)
        have h2 := mul_le_mul_of_nonneg_left (hlog_r 2 (by norm_num)) (show 0 ≤ z2 / (3 * A) by positivity)
        have hsum_le : (z0 / (3 * A) + z1 / (3 * A) + z2 / (3 * A)) * Real.log (11 / 2) = Real.log (11 / 2) := by
          rw [hsum_w, one_mul]
        linarith
      have hpT_nn : 0 ≤ pActT γ L x := by rw [hpActT_eq]; positivity
      have h2 := mul_le_mul_of_nonneg_left hle_in hpT_nn
      linarith
    · rw [klStepTB_inact_zero_b32 hL γ hx hact]
      have hact0 : pActT γ L x = 0 := by unfold pActT; simp only [hact, ↓reduceIte]
      rw [hact0, zero_mul]
  -- Step 2: Apply `(I - D_z)^{-1}` and telescope `∑ p0^t z(2^t u) pActT(2^t u) = (1 - p0^P) z(u)`!
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hP_pos : 0 < P := by positivity
  have hp0_pos := p0_pos_b32 γ
  have hden_pos : 0 < 1 - p0 ^ P :=
    sub_pos.2 (pow_lt_one₀ (le_of_lt hp0_pos) (p0_lt_one_b32 γ) (ne_of_gt hP_pos))
  have hzu_pos := perronZ_pos_b32 (by omega) γ hu
  unfold klPathFull
  have hsum_le : ∑ t ∈ Finset.range P,
        p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) * klStepTB γ L ((dbl3 L)^[t] u) ≤
      ((1 - p0 ^ P) * perronZ γ L u) * Real.log (11 / 2) := by
    have h1 : ∑ t ∈ Finset.range P,
          p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) * klStepTB γ L ((dbl3 L)^[t] u) ≤
        ∑ t ∈ Finset.range P,
          (p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) * pActT γ L ((dbl3 L)^[t] u)) * Real.log (11 / 2) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hm := dbl3_iterate_mem_U3_b32 (by omega) hu t
      have hnn : 0 ≤ p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) :=
        mul_nonneg (pow_nonneg (le_of_lt hp0_pos) t) (le_of_lt (perronZ_pos_b32 (by omega) γ hm))
      have h2 := mul_le_mul_of_nonneg_left (hstep _ hm) hnn
      linarith
    rw [← Finset.sum_mul] at h1
    have htele : ∑ t ∈ Finset.range P,
          p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) * pActT γ L ((dbl3 L)^[t] u) =
        (1 - p0 ^ P) * perronZ γ L u := by
      have hpt : ∀ t ∈ Finset.range P,
          p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) * pActT γ L ((dbl3 L)^[t] u) =
            p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) -
              p0 ^ (t + 1) * perronZ γ L ((dbl3 L)^[t + 1] u) := by
        intro t _
        have hm := dbl3_iterate_mem_U3_b32 (by omega) hu t
        have hpa : pActT γ L ((dbl3 L)^[t] u) = 1 - pDblT γ L ((dbl3 L)^[t] u) := by
          linarith [pDblT_add_pActT_b32 hL γ hm]
        rw [hpa]
        unfold pDblT
        rw [Function.iterate_succ_apply', pow_succ]
        have hzm := ne_of_gt (perronZ_pos_b32 (by omega) γ hm)
        have hh := ne_of_gt (h3_pos_b32 γ)
        change p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) *
            (1 - (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L ((dbl3 L)^[t] u)) /
              (h3 γ * perronZ γ L ((dbl3 L)^[t] u))) =
          p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) -
            p0 ^ t * ((2 : ℝ) ^ (-γ) / h3 γ) * perronZ γ L (dbl3 L ((dbl3 L)^[t] u))
        field_simp [hzm, hh]
      rw [Finset.sum_congr rfl hpt]
      have hsum : ∀ n : ℕ, ∑ t ∈ Finset.range n,
          (p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) - p0 ^ (t + 1) * perronZ γ L ((dbl3 L)^[t + 1] u)) =
          perronZ γ L u - p0 ^ n * perronZ γ L ((dbl3 L)^[n] u) := by
        intro n; induction n with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
      rw [hsum P, dbl3_iterate_period_b32 (by omega) hu]; ring
    rw [htele] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 / ((1 - p0 ^ P) * perronZ γ L u) by positivity)
  have hcancel : (1 / ((1 - p0 ^ P) * perronZ γ L u)) * (((1 - p0 ^ P) * perronZ γ L u) * Real.log (11 / 2)) =
      Real.log (11 / 2) := by
    field_simp [ne_of_gt hden_pos, ne_of_gt hzu_pos]
  linarith

/-! #### `[MF3]` 10-Line Unconditional Log-Sum Cylinder Entropy Monotonicity Proof -/

private lemma two_term_log_sum_b32 {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : 0 < a') (hb' : 0 < b') :
    (a + b) * Real.log ((a + b) / (a' + b')) ≤ a * Real.log (a / a') + b * Real.log (b / b') := by
  have hab : 0 < a + b := add_pos ha hb
  have hab' : 0 < a' + b' := add_pos ha' hb'
  have h1 : Real.log ((a' / (a' + b')) / (a / (a + b))) ≤ (a' / (a' + b')) / (a / (a + b)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (div_pos ha' hab') (div_pos ha hab))
  have h2 : Real.log ((b' / (a' + b')) / (b / (a + b))) ≤ (b' / (a' + b')) / (b / (a + b)) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (div_pos hb' hab') (div_pos hb hab))
  have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt ha)
  have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hb)
  have hrhs1 : a * ((a' / (a' + b')) / (a / (a + b)) - 1) = a' * ((a + b) / (a' + b')) - a := by
    field_simp [ne_of_gt ha, ne_of_gt hab, ne_of_gt hab']
  have hrhs2 : b * ((b' / (a' + b')) / (b / (a + b)) - 1) = b' * ((a + b) / (a' + b')) - b := by
    field_simp [ne_of_gt hb, ne_of_gt hab, ne_of_gt hab']
  have hsum_rhs : (a' * ((a + b) / (a' + b')) - a) + (b' * ((a + b) / (a' + b')) - b) = 0 := by
    field_simp [ne_of_gt hab']; ring
  have hl1 : Real.log ((a' / (a' + b')) / (a / (a + b))) =
      Real.log ((a + b) / (a' + b')) - Real.log (a / a') := by
    rw [Real.log_div (ne_of_gt (div_pos ha' hab')) (ne_of_gt (div_pos ha hab)),
      Real.log_div (ne_of_gt ha') (ne_of_gt hab'), Real.log_div (ne_of_gt ha) (ne_of_gt hab),
      Real.log_div (ne_of_gt hab) (ne_of_gt hab'), Real.log_div (ne_of_gt ha) (ne_of_gt ha')]
    ring
  have hl2 : Real.log ((b' / (a' + b')) / (b / (a + b))) =
      Real.log ((a + b) / (a' + b')) - Real.log (b / b') := by
    rw [Real.log_div (ne_of_gt (div_pos hb' hab')) (ne_of_gt (div_pos hb hab)),
      Real.log_div (ne_of_gt hb') (ne_of_gt hab'), Real.log_div (ne_of_gt hb) (ne_of_gt hab),
      Real.log_div (ne_of_gt hab) (ne_of_gt hab'), Real.log_div (ne_of_gt hb) (ne_of_gt hb')]
    ring
  rw [hl1, hrhs1] at hm1
  rw [hl2, hrhs2] at hm2
  linarith

private lemma scalar_rev_le_fwd_b32 {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (ht : c ≤ t) :
    c * (t - 1 - Real.log t) ≤ t * Real.log t - t + 1 := by
  let g : ℝ → ℝ := fun x => (x * Real.log x - x + 1) - c * (x - 1 - Real.log x)
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt g (Real.log x - c * (1 - 1 / x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx))
    have h2 : HasDerivAt (fun y : ℝ => y * Real.log y - y + 1) (Real.log x) x := by
      have h2' := (h1.sub (hasDerivAt_id x)).add (hasDerivAt_const x (1 : ℝ))
      have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hx)
      have hval : 1 * Real.log x + x * x⁻¹ - 1 + 0 = Real.log x := by linarith
      rw [hval] at h2'
      exact h2'
    have h3 : HasDerivAt (fun y : ℝ => c * (y - 1 - Real.log y)) (c * (1 - 1 / x)) x := by
      have h3' := (((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))).sub
        (Real.hasDerivAt_log (ne_of_gt hx))).const_mul c
      have hval : c * (1 - 0 - x⁻¹) = c * (1 - 1 / x) := by rw [one_div]; ring
      rw [hval] at h3'
      exact h3'
    exact h2.sub h3
  have hg_nn : 0 ≤ g t := by
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have hcont : ContinuousOn g (Set.Icc t 1) := fun x hx =>
        (hderiv x (lt_of_lt_of_le (lt_of_lt_of_le hc0 ht) hx.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun x => Real.log x - c * (1 - 1 / x)) hlt hcont
        (fun x hx => hderiv x (lt_of_lt_of_le (lt_of_lt_of_le hc0 ht) (le_of_lt hx.1)))
      have hξ_pos : 0 < ξ := lt_of_lt_of_le (lt_of_lt_of_le hc0 ht) (le_of_lt hξ.1)
      have hξ_ge_c : c ≤ ξ := le_trans ht (le_of_lt hξ.1)
      have hd_le : Real.log ξ - c * (1 - 1 / ξ) ≤ 0 := by
        have hlog_le : Real.log ξ ≤ ξ - 1 := Real.log_le_sub_one_of_pos hξ_pos
        have hfrac : c / ξ ≤ 1 := (div_le_one hξ_pos).2 hξ_ge_c
        have h1mξ : 0 ≤ 1 - ξ := by linarith [hξ.2]
        have hmul : (c / ξ) * (1 - ξ) ≤ 1 * (1 - ξ) := mul_le_mul_of_nonneg_right hfrac h1mξ
        have hrew : -c * (1 - 1 / ξ) = (c / ξ) * (1 - ξ) := by field_simp [ne_of_gt hξ_pos]; ring
        linarith
      rw [hg1, eq_div_iff (by linarith)] at hslope
      have hprod : (Real.log ξ - c * (1 - 1 / ξ)) * (1 - t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hd_le (by linarith)
      linarith
    · rw [hg1]
    · have hcont : ContinuousOn g (Set.Icc 1 t) := fun x hx =>
        (hderiv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun x => Real.log x - c * (1 - 1 / x)) hgt hcont
        (fun x hx => hderiv x (lt_trans zero_lt_one hx.1))
      have hξ_pos : 0 < ξ := lt_trans zero_lt_one hξ.1
      have hd_ge : 0 ≤ Real.log ξ - c * (1 - 1 / ξ) := by
        have hlog_ge : 1 - 1 / ξ ≤ Real.log ξ := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hξ_pos)
          rw [Real.log_inv, ← one_div] at h1
          linarith
        have h1m_nn : 0 ≤ 1 - 1 / ξ := by
          have : 1 / ξ ≤ 1 := (div_le_one hξ_pos).2 (le_of_lt hξ.1)
          linarith
        have : c * (1 - 1 / ξ) ≤ 1 * (1 - 1 / ξ) := mul_le_mul_of_nonneg_right hc1 h1m_nn
        linarith
      rw [hg1, eq_div_iff (by linarith)] at hslope
      have hprod : 0 ≤ (Real.log ξ - c * (1 - 1 / ξ)) * (t - 1) :=
        mul_nonneg hd_ge (by linarith)
      linarith
  dsimp only [g] at hg_nn
  linarith

private lemma klStepTB_le_nine_halves_fiber_b32 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {x : ℕ} (hx : x ∈ Act3 L) :
    perronZ γ L x * klStepTB γ L x ≤
      (9 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
        (perronZ γ L (oddLift3 L x 0) * Real.log (fiberRatio γ L (oddLift3 L x 0)) +
         perronZ γ L (oddLift3 L x 1) * Real.log (fiberRatio γ L (oddLift3 L x 1)) +
         perronZ γ L (oddLift3 L x 2) * Real.log (fiberRatio γ L (oddLift3 L x 2))) := by
  have hxU : x ∈ U3 L := (Finset.mem_filter.1 hx).1
  have hact : x % 9 = 2 ∨ x % 9 = 8 := (mem_Act3_iff_b32.1 hx).2
  have hharn := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.2.2.1
    γ L hγ1 hL
  set z0 := perronZ γ L (oddLift3 L x 0)
  set z1 := perronZ γ L (oddLift3 L x 1)
  set z2 := perronZ γ L (oddLift3 L x 2)
  set A := arithMean3 z0 z1 z2
  set G := geomMean3 z0 z1 z2
  have hz0 : 0 < z0 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hx (r := 0) (by norm_num))
  have hz1 : 0 < z1 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hx (r := 1) (by norm_num))
  have hz2 : 0 < z2 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hx (r := 2) (by norm_num))
  have hA_eq : A = perronZ γ (L - 1) (oddBase3 L x) := by
    unfold A arithMean3; rw [perronZ_sum_oddLift3_b32 hL γ hx]; ring
  have hA_pos : 0 < A := by unfold A arithMean3; positivity
  have hG_pos : 0 < G := by unfold G geomMean3; positivity
  have hfr_eq : ∀ r < 3, fiberRatio γ L (oddLift3 L x r) = perronZ γ L (oddLift3 L x r) / A := by
    intro r _
    unfold fiberRatio
    have hmod : oddLift3 L x r % 3 ^ (L - 1) = oddBase3 L x := by
      unfold oddLift3
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_U3_iff_b32.1 (oddBase3_mem_U3_b32 hL hx)).1]
    rw [hmod, hA_eq]
  have ht0_ge : (2 / 7 : ℝ) ≤ z0 / A := by rw [← hfr_eq 0 (by norm_num)]; exact (hharn _ (oddLift3_mem_U3_b32 hL hx (r := 0) (by norm_num))).1
  have ht1_ge : (2 / 7 : ℝ) ≤ z1 / A := by rw [← hfr_eq 1 (by norm_num)]; exact (hharn _ (oddLift3_mem_U3_b32 hL hx (r := 1) (by norm_num))).1
  have ht2_ge : (2 / 7 : ℝ) ≤ z2 / A := by rw [← hfr_eq 2 (by norm_num)]; exact (hharn _ (oddLift3_mem_U3_b32 hL hx (r := 2) (by norm_num))).1
  -- Step 1: `klStepTB γ L x ≤ pActT γ L x * (log(A / G) + (1 / (3 * A)) * ∑ z_r log(z_r / A))`!
  set a := pbDoubleWeight L γ (perronZ γ L) x
  set bT := ((3 : ℝ) / 2) ^ γ * A
  set bB := ((3 : ℝ) / 2) ^ γ * G
  have ha_pos : 0 < a := mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hxU))
  have hbT_pos : 0 < bT := mul_pos (by positivity) hA_pos
  have hbB_pos : 0 < bB := mul_pos (by positivity) hG_pos
  have hG_le_A : G ≤ A := by
    unfold G A geomMean3 arithMean3
    have ham := Real.geom_mean_le_arith_mean3_weighted (by norm_num) (by norm_num)
      (by norm_num) (le_of_lt hz0) (le_of_lt hz1) (le_of_lt hz2) (by norm_num : (1/3:ℝ) + 1/3 + 1/3 = 1)
    have hpow := pow_le_pow_left₀ (by positivity) ham 3
    have hl : (z0 ^ (1 / 3 : ℝ) * z1 ^ (1 / 3 : ℝ) * z2 ^ (1 / 3 : ℝ)) ^ 3 = z0 * z1 * z2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hz0), ← Real.rpow_mul (le_of_lt hz1), ← Real.rpow_mul (le_of_lt hz2)]
      norm_num
    have hr : (1 / 3 * z0 + 1 / 3 * z1 + 1 / 3 * z2) ^ 3 = ((z0 + z1 + z2) / 3) ^ 3 := by ring
    have hcube : z0 * z1 * z2 ≤ ((z0 + z1 + z2) / 3) ^ 3 := by linarith
    have h1 := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have hbB_le_bT : bB ≤ bT := mul_le_mul_of_nonneg_left hG_le_A (by positivity)
  have hhz_eq : h3 γ * perronZ γ L x = a + bT := by
    have h1 := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).1 x hxU
    unfold Aunif3 at h1; simp only [hact, ↓reduceIte] at h1
    have hsum3 : (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, perronZ γ L (oddLift3 L x j) = A := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]; unfold A arithMean3; ring
    rw [hsum3] at h1; unfold a bT pbDoubleWeight; linarith
  have hbel_eq : bellmanOp L γ geomMean3 (perronZ γ L) x = a + bB := by
    unfold bellmanOp a bB pbDoubleWeight G; simp only [hact, ↓reduceIte]; rfl
  have hpDblT_eq : pDblT γ L x = a / (a + bT) := by unfold pDblT; rw [hhz_eq]; rfl
  have hpDblB_eq : pDblB γ L x = a / (a + bB) := by unfold pDblB; rw [hbel_eq]
  have hpActT_eq : pActT γ L x = bT / (a + bT) := by unfold pActT; simp only [hact, ↓reduceIte]; rw [hhz_eq]
  have hpActB_eq : pActB γ L x = bB / (a + bB) := by unfold pActB pbActWeight; simp only [hact, ↓reduceIte]; rw [hbel_eq]
  have hterm1 : pDblT γ L x * Real.log (pDblT γ L x / pDblB γ L x) ≤ 0 := by
    have hrat : pDblT γ L x / pDblB γ L x = (a + bB) / (a + bT) := by
      rw [hpDblT_eq, hpDblB_eq]
      field_simp [ne_of_gt ha_pos, ne_of_gt (add_pos ha_pos hbT_pos), ne_of_gt (add_pos ha_pos hbB_pos)]
    rw [hrat]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (pDblT_pos_b32 (by omega) γ hxU))
      (Real.log_nonpos (by positivity) ((div_le_one (add_pos ha_pos hbT_pos)).2 (by linarith)))
  have hactRat : pActT γ L x / pActB γ L x ≤ A / G := by
    rw [hpActT_eq, hpActB_eq]
    have h1 : bT / (a + bT) / (bB / (a + bB)) = (bT / bB) * ((a + bB) / (a + bT)) := by
      field_simp [ne_of_gt hbB_pos, ne_of_gt (add_pos ha_pos hbT_pos), ne_of_gt (add_pos ha_pos hbB_pos)]
    have h2 : bT / bB = A / G := by
      unfold bT bB; field_simp [ne_of_gt (show (0 : ℝ) < ((3 : ℝ) / 2) ^ γ by positivity), ne_of_gt hG_pos]
    rw [h1, h2]
    nlinarith [div_pos hA_pos hG_pos, (div_le_one (add_pos ha_pos hbT_pos)).2 (by linarith : a + bB ≤ a + bT)]
  have hlog_split : ∀ r < 3,
      Real.log ((pActT γ L x * (perronZ γ L (oddLift3 L x r) / (3 * A))) / (pActB γ L x / 3)) ≤
        Real.log (A / G) + Real.log (perronZ γ L (oddLift3 L x r) / A) := by
    intro r hr
    have hzr := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hx hr)
    have hpB_pos : 0 < pActB γ L x := by rw [hpActB_eq]; positivity
    have hpT_pos : 0 < pActT γ L x := by rw [hpActT_eq]; positivity
    have hsimp : (pActT γ L x * (perronZ γ L (oddLift3 L x r) / (3 * A))) / (pActB γ L x / 3) =
        (pActT γ L x / pActB γ L x) * (perronZ γ L (oddLift3 L x r) / A) := by
      field_simp [ne_of_gt hpB_pos, ne_of_gt hA_pos]
    rw [hsimp, Real.log_mul (ne_of_gt (div_pos hpT_pos hpB_pos)) (ne_of_gt (div_pos hzr hA_pos))]
    have hle := Real.log_le_log (div_pos hpT_pos hpB_pos) hactRat
    linarith
  have hsum_w : z0 / (3 * A) + z1 / (3 * A) + z2 / (3 * A) = 1 := by
    unfold A arithMean3; field_simp [ne_of_gt (by positivity : 0 < z0 + z1 + z2)]
  have hkl_step_le : klStepTB γ L x ≤
      pActT γ L x * (Real.log (A / G) +
        (1 / (3 * A)) * (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A))) := by
    unfold klStepTB; simp only [hact, ↓reduceIte]
    have h0 := mul_le_mul_of_nonneg_left (hlog_split 0 (by norm_num)) (show 0 ≤ z0 / (3 * A) by positivity)
    have h1 := mul_le_mul_of_nonneg_left (hlog_split 1 (by norm_num)) (show 0 ≤ z1 / (3 * A) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hlog_split 2 (by norm_num)) (show 0 ≤ z2 / (3 * A) by positivity)
    have hcomb :
        (z0 / (3 * A)) * (Real.log (A / G) + Real.log (z0 / A)) +
        (z1 / (3 * A)) * (Real.log (A / G) + Real.log (z1 / A)) +
        (z2 / (3 * A)) * (Real.log (A / G) + Real.log (z2 / A)) =
        Real.log (A / G) +
          (1 / (3 * A)) * (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A)) := by
      have hrew : (z0 / (3 * A) + z1 / (3 * A) + z2 / (3 * A)) * Real.log (A / G) = Real.log (A / G) := by
        rw [hsum_w, one_mul]
      linarith [show (z0 / (3 * A)) * (Real.log (A / G) + Real.log (z0 / A)) +
          (z1 / (3 * A)) * (Real.log (A / G) + Real.log (z1 / A)) +
          (z2 / (3 * A)) * (Real.log (A / G) + Real.log (z2 / A)) =
          (z0 / (3 * A) + z1 / (3 * A) + z2 / (3 * A)) * Real.log (A / G) +
            (1 / (3 * A)) * (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A)) by ring]
    have hpT_nn : 0 ≤ pActT γ L x := by rw [hpActT_eq]; positivity
    have hsum_in :
        (z0 / (3 * A)) * Real.log ((pActT γ L x * (z0 / (3 * A))) / (pActB γ L x / 3)) +
        (z1 / (3 * A)) * Real.log ((pActT γ L x * (z1 / (3 * A))) / (pActB γ L x / 3)) +
        (z2 / (3 * A)) * Real.log ((pActT γ L x * (z2 / (3 * A))) / (pActB γ L x / 3)) ≤
        Real.log (A / G) +
          (1 / (3 * A)) * (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A)) := by
      linarith [h0, h1, h2, hcomb]
    have hmul := mul_le_mul_of_nonneg_left hsum_in hpT_nn
    change pDblT γ L x * Real.log (pDblT γ L x / pDblB γ L x) +
        pActT γ L x *
          ((z0 / (3 * A)) * Real.log ((pActT γ L x * (z0 / (3 * A))) / (pActB γ L x / 3)) +
           (z1 / (3 * A)) * Real.log ((pActT γ L x * (z1 / (3 * A))) / (pActB γ L x / 3)) +
           (z2 / (3 * A)) * Real.log ((pActT γ L x * (z2 / (3 * A))) / (pActB γ L x / 3))) ≤ _
    linarith [hterm1, hmul]
  -- Step 2: `log(A / G) ≤ (7 / 2) * (1 / (3 * A)) * ∑ z_r log(z_r / A)` via `scalar_rev_le_fwd_b32`!
  have hlogAG_le : Real.log (A / G) ≤
      (7 / 2 : ℝ) * ((1 / (3 * A)) * (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A))) := by
    have hAG_eq : Real.log (A / G) =
        -(1 / 3 : ℝ) * (Real.log (z0 / A) + Real.log (z1 / A) + Real.log (z2 / A)) := by
      unfold G geomMean3
      rw [Real.log_div (ne_of_gt hA_pos) (by positivity),
        Real.log_rpow (by positivity),
        Real.log_mul (ne_of_gt (mul_pos hz0 hz1)) (ne_of_gt hz2),
        Real.log_mul (ne_of_gt hz0) (ne_of_gt hz1),
        Real.log_div (ne_of_gt hz0) (ne_of_gt hA_pos),
        Real.log_div (ne_of_gt hz1) (ne_of_gt hA_pos),
        Real.log_div (ne_of_gt hz2) (ne_of_gt hA_pos)]
      ring
    have hs0 := scalar_rev_le_fwd_b32 (by norm_num : (0 : ℝ) < 2 / 7) (by norm_num) ht0_ge
    have hs1 := scalar_rev_le_fwd_b32 (by norm_num : (0 : ℝ) < 2 / 7) (by norm_num) ht1_ge
    have hs2 := scalar_rev_le_fwd_b32 (by norm_num : (0 : ℝ) < 2 / 7) (by norm_num) ht2_ge
    have htsum : z0 / A + z1 / A + z2 / A = 3 := by
      unfold A arithMean3; field_simp [ne_of_gt (by positivity : 0 < z0 + z1 + z2)]
    have hsum_s : (2 / 7 : ℝ) * (-(Real.log (z0 / A) + Real.log (z1 / A) + Real.log (z2 / A))) ≤
        (z0 / A) * Real.log (z0 / A) + (z1 / A) * Real.log (z1 / A) + (z2 / A) * Real.log (z2 / A) := by
      linarith
    rw [hAG_eq]
    have hrew : (1 / (3 * A)) * (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A)) =
        (1 / 3 : ℝ) * ((z0 / A) * Real.log (z0 / A) + (z1 / A) * Real.log (z1 / A) + (z2 / A) * Real.log (z2 / A)) := by
      ring
    rw [hrew]; linarith
  -- Step 3: Multiply by `perronZ γ L x` and simplify `perronZ γ L x * pActT γ L x / (3 * A) = 1 - p0`!
  have hzx_pActT : perronZ γ L x * pActT γ L x * (1 / (3 * A)) = 1 - (2 : ℝ) ^ (-γ) / h3 γ := by
    unfold pActT
    simp only [hact, ↓reduceIte]
    rw [one_sub_p0_eq_b32]
    have hzx := ne_of_gt (perronZ_pos_b32 (by omega) γ hxU)
    have hh := ne_of_gt (h3_pos_b32 γ)
    change perronZ γ L x * (((3 : ℝ) / 2) ^ γ * A / (h3 γ * perronZ γ L x)) * (1 / (3 * A)) =
      ((3 : ℝ) / 2) ^ γ / (3 * h3 γ)
    field_simp [hzx, hh, ne_of_gt hA_pos]
  have hzx_nn : 0 ≤ perronZ γ L x := le_of_lt (perronZ_pos_b32 (by omega) γ hxU)
  have hpT_nn : 0 ≤ pActT γ L x := by rw [hpActT_eq]; positivity
  have hcomb := le_trans (mul_le_mul_of_nonneg_left hkl_step_le hzx_nn)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show Real.log (A / G) + (1 / (3 * A)) * (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A)) ≤
          (9 / 2 : ℝ) * ((1 / (3 * A)) * (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A))) by linarith)
      hpT_nn) hzx_nn)
  rw [hfr_eq 0 (by norm_num), hfr_eq 1 (by norm_num), hfr_eq 2 (by norm_num)]
  have hfac : perronZ γ L x * (pActT γ L x * ((9 / 2 : ℝ) *
        ((1 / (3 * A)) * (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A))))) =
      (9 / 2 : ℝ) * (perronZ γ L x * pActT γ L x * (1 / (3 * A))) *
        (z0 * Real.log (z0 / A) + z1 * Real.log (z1 / A) + z2 * Real.log (z2 / A)) := by ring
  rw [hfac, hzx_pActT] at hcomb
  exact hcomb

private lemma dbl3_hits_Act3_b32 {m : ℕ} (hm : 2 ≤ m) {w : ℕ} (hw : w ∈ U3 m) :
    ∃ t ≤ 3, (dbl3 m)^[t] w ∈ Act3 m := by
  have hdvd9 : 9 ∣ 3 ^ m := by
    have h1 : m = 2 + (m - 2) := by omega
    rw [h1, pow_add]; norm_num
  have hmod9 : ∀ t : ℕ, ((dbl3 m)^[t] w) % 9 = (2 ^ t * w) % 9 := by
    intro t
    rw [dbl3_iterate_eq_b32 (mem_U3_iff_b32.1 hw).1 t, Nat.mod_mod_of_dvd _ hdvd9]
  have hw3 := (mem_U3_iff_b32.1 hw).2
  have hcases : w % 9 = 1 ∨ w % 9 = 2 ∨ w % 9 = 4 ∨ w % 9 = 5 ∨ w % 9 = 7 ∨ w % 9 = 8 := by omega
  rcases hcases with h1 | h2 | h4 | h5 | h7 | h8
  · refine ⟨1, by omega, mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 (dbl3_iterate_mem_U3_b32 (by omega) hw 1)).1, ?_⟩⟩
    left; rw [hmod9 1]; omega
  · refine ⟨0, by omega, mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hw).1, Or.inl h2⟩⟩
  · refine ⟨1, by omega, mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 (dbl3_iterate_mem_U3_b32 (by omega) hw 1)).1, ?_⟩⟩
    right; rw [hmod9 1]; omega
  · refine ⟨2, by omega, mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 (dbl3_iterate_mem_U3_b32 (by omega) hw 2)).1, ?_⟩⟩
    left; rw [hmod9 2]; omega
  · refine ⟨3, by omega, mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 (dbl3_iterate_mem_U3_b32 (by omega) hw 3)).1, ?_⟩⟩
    left; rw [hmod9 3]; omega
  · refine ⟨0, by omega, mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hw).1, Or.inr h8⟩⟩

private lemma dbl3_cycle_max_principle_b32 {m : ℕ} (hm : 2 ≤ m) (γ : ℝ) (F : ℕ → ℝ) (B : ℝ)
    (hinact : ∀ w ∈ U3 m, ¬ (w % 9 = 2 ∨ w % 9 = 8) → F w ≤ F (dbl3 m w))
    (hact : ∀ w ∈ Act3 m, F w ≤ pDblT γ m w * F (dbl3 m w) + pActT γ m w * B) :
    ∀ w ∈ U3 m, F w ≤ B := by
  have hne := U3_nonempty_b32 (by omega : 1 ≤ m)
  obtain ⟨w0, hw0, hmax⟩ := Finset.exists_max_image (U3 m) F hne
  set X := F w0
  -- Walk forward along `dbl3 m` from `w0` until hitting `Act3 m` (at most 3 steps!).
  have hex_act : ∃ u ∈ Act3 m, X ≤ F u := by
    obtain ⟨t, _, htA⟩ := dbl3_hits_Act3_b32 hm hw0
    have hstep : ∀ k : ℕ, (∀ r < k, ¬ (((dbl3 m)^[r] w0) % 9 = 2 ∨ ((dbl3 m)^[r] w0) % 9 = 8)) →
        X ≤ F ((dbl3 m)^[k] w0) := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ n ih =>
        intro hn
        have hle := ih (fun r hr => hn r (by omega))
        have hnm := dbl3_iterate_mem_U3_b32 (by omega) hw0 n
        have h1 := hinact _ hnm (hn n (by omega))
        rw [Function.iterate_succ_apply']
        exact le_trans hle h1
    -- Take the least `k ≤ t` with `(dbl3 m)^[k] w0 ∈ Act3 m`!
    by_cases h0 : ((dbl3 m)^[0] w0) % 9 = 2 ∨ ((dbl3 m)^[0] w0) % 9 = 8
    · exact ⟨w0, mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hw0).1, h0⟩, le_rfl⟩
    · by_cases h1 : ((dbl3 m)^[1] w0) % 9 = 2 ∨ ((dbl3 m)^[1] w0) % 9 = 8
      · refine ⟨(dbl3 m)^[1] w0, mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 (dbl3_iterate_mem_U3_b32 (by omega) hw0 1)).1, h1⟩, ?_⟩
        exact hstep 1 (fun r hr => by
          have hr0 : r = 0 := by omega
          rw [hr0]; exact h0)
      · by_cases h2 : ((dbl3 m)^[2] w0) % 9 = 2 ∨ ((dbl3 m)^[2] w0) % 9 = 8
        · refine ⟨(dbl3 m)^[2] w0, mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 (dbl3_iterate_mem_U3_b32 (by omega) hw0 2)).1, h2⟩, ?_⟩
          exact hstep 2 (fun r hr => by
            have hr01 : r = 0 ∨ r = 1 := by omega
            rcases hr01 with rfl | rfl <;> assumption)
        · refine ⟨(dbl3 m)^[3] w0, ?_, ?_⟩
          · have ht3 : t = 3 := by
              have hta := (mem_Act3_iff_b32.1 htA).2
              by_contra hne3
              have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
              rcases this with rfl | rfl | rfl
              · exact h0 hta
              · exact h1 hta
              · exact h2 hta
            rwa [← ht3]
          · exact hstep 3 (fun r hr => by
              have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
              rcases hr012 with rfl | rfl | rfl <;> assumption)
  obtain ⟨u, huA, hXle⟩ := hex_act
  have huU : u ∈ U3 m := (Finset.mem_filter.1 huA).1
  have h1 := hact u huA
  have h2 : F (dbl3 m u) ≤ X := hmax _ (mem_U3_dbl3_b32 (by omega) huU)
  have hpd_nn : 0 ≤ pDblT γ m u := le_of_lt (pDblT_pos_b32 (by omega) γ huU)
  have hpA_pos : 0 < pActT γ m u := by
    unfold pActT
    simp only [(mem_Act3_iff_b32.1 huA).2, ↓reduceIte]
    have hz0 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hm huA (r := 0) (by norm_num))
    have hz1 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hm huA (r := 1) (by norm_num))
    have hz2 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hm huA (r := 2) (by norm_num))
    have ham : 0 < arithMean3 (perronZ γ m (oddLift3 m u 0)) (perronZ γ m (oddLift3 m u 1))
        (perronZ γ m (oddLift3 m u 2)) := by unfold arithMean3; positivity
    exact div_pos (mul_pos (by positivity) ham) (mul_pos (h3_pos_b32 γ) (perronZ_pos_b32 (by omega) γ huU))
  have hsum1 := pDblT_add_pActT_b32 hm γ huU
  have hXleB : X ≤ B := by
    have h3 : X ≤ pDblT γ m u * X + pActT γ m u * B := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hpd_nn]
    have hX_eq : X = pDblT γ m u * X + pActT γ m u * X := by
      linear_combination -X * hsum1
    have h4 : pActT γ m u * X ≤ pActT γ m u * B := by linarith
    exact le_of_mul_le_mul_left h4 hpA_pos
  intro w hw
  exact le_trans (hmax w hw) hXleB

private lemma cylFwdKL_base_one_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {w : ℕ} (hw : w ∈ U3 1) :
    cylFwdKL γ L 1 w = fwdKL γ L := by
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have h1_mem : 1 ∈ U3 1 := by rw [mem_U3_iff_b32]; norm_num
  have h2_mem : 2 ∈ U3 1 := by rw [mem_U3_iff_b32]; norm_num
  have hdbl1 : dbl3 1 1 = 2 := by decide
  have hfr_inact : ∀ x ∈ U3 L, x % 3 = 1 →
      perronZ γ L x = p0 * perronZ γ L (dbl3 L x) ∧
      fiberRatio γ L x = fiberRatio γ L (dbl3 L x) := by
    intro x hx hx1
    have hnot : ¬ (x % 9 = 2 ∨ x % 9 = 8) := by omega
    have heig := perronZ_eigen_b32 hL γ hx
    simp only [hnot, ↓reduceIte] at heig
    have hz_eq : perronZ γ L x = p0 * perronZ γ L (dbl3 L x) := sub_eq_zero.1 heig
    have hxm : x % 3 ^ (L - 1) ∈ U3 (L - 1) := by
      rw [mem_U3_iff_b32]
      refine ⟨Nat.mod_lt _ (pow_three_pos_b32 _), ?_⟩
      have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b32 (by omega)⟩
      rw [Nat.mod_mod_of_dvd x h3d]; omega
    have hdbl_mod : (dbl3 L x) % 3 ^ (L - 1) = dbl3 (L - 1) (x % 3 ^ (L - 1)) := by
      unfold dbl3
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : L - 1 ≤ L))]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hzp_eq : perronZ γ (L - 1) (x % 3 ^ (L - 1)) = p0 * perronZ γ (L - 1) ((dbl3 L x) % 3 ^ (L - 1)) := by
      rw [hdbl_mod]
      by_cases hL2 : L = 2
      · subst hL2
        simp only [show 2 - 1 = 1 by omega, pow_one, hx1, hdbl1]
        simp only [perronZ, show (1 : ℕ) % 3 = 1 by decide, show ¬ ((2 : ℕ) % 3 = 1) by decide, ↓reduceIte]
        have hh := ne_of_gt (h3_pos_b32 γ)
        have hden : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt (add_pos (by positivity) (h3_pos_b32 γ))
        change 2 * (2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) + h3 γ) =
          ((2 : ℝ) ^ (-γ) / h3 γ) * (2 * h3 γ / ((2 : ℝ) ^ (-γ) + h3 γ))
        field_simp [hh, hden]
      · have hLm1 : 2 ≤ L - 1 := by omega
        have hdvd9 : 9 ∣ 3 ^ (L - 1) := by
          have h1 : L - 1 = 2 + (L - 3) := by omega
          rw [h1, pow_add]; norm_num
        have hxm9 : (x % 3 ^ (L - 1)) % 9 = x % 9 := Nat.mod_mod_of_dvd x hdvd9
        have heigp := perronZ_eigen_b32 hLm1 γ hxm
        simp only [show ¬ ((x % 3 ^ (L - 1)) % 9 = 2 ∨ (x % 3 ^ (L - 1)) % 9 = 8) by omega, ↓reduceIte] at heigp
        exact sub_eq_zero.1 heigp
    refine ⟨hz_eq, ?_⟩
    unfold fiberRatio
    rw [hz_eq, hzp_eq]
    have hp0_ne : p0 ≠ 0 := ne_of_gt (p0_pos_b32 γ)
    exact mul_div_mul_left _ _ hp0_ne
  have hN1_eq : ∑ x ∈ (U3 L).filter (fun x => x % 3 = 1), perronZ γ L x * Real.log (fiberRatio γ L x) =
      p0 * ∑ x ∈ (U3 L).filter (fun x => x % 3 = 2), perronZ γ L x * Real.log (fiberRatio γ L x) := by
    have hshift := sum_cyl_dbl3_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) h1_mem
      (fun x => perronZ γ L x * Real.log (fiberRatio γ L x))
    simp only [pow_one, hdbl1] at hshift
    rw [← hshift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    have h := hfr_inact x hx.1 hx.2
    rw [h.1, h.2]; ring
  have hZ1_eq : ∑ x ∈ (U3 L).filter (fun x => x % 3 = 1), perronZ γ L x =
      p0 * ∑ x ∈ (U3 L).filter (fun x => x % 3 = 2), perronZ γ L x := by
    have h1 := sum_cyl_perronZ_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) γ h1_mem
    have h2 := sum_cyl_perronZ_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) γ h2_mem
    simp only [pow_one] at h1 h2; rw [h1, h2]
    have hz12 : perronZ γ 1 1 = p0 * perronZ γ 1 2 := by
      simp only [perronZ, show (1 : ℕ) % 3 = 1 by decide, show ¬ ((2 : ℕ) % 3 = 1) by decide, ↓reduceIte]
      have hh := ne_of_gt (h3_pos_b32 γ)
      have hden : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt (add_pos (by positivity) (h3_pos_b32 γ))
      change 2 * (2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) + h3 γ) =
        ((2 : ℝ) ^ (-γ) / h3 γ) * (2 * h3 γ / ((2 : ℝ) ^ (-γ) + h3 γ))
      field_simp [hh, hden]
    rw [hz12]; ring
  have hZ2_pos : 0 < ∑ x ∈ (U3 L).filter (fun x => x % 3 = 2), perronZ γ L x := by
    have h2 := sum_cyl_perronZ_b32 (show 1 ≤ 1 by omega) (by omega : 1 ≤ L) γ h2_mem
    simp only [pow_one] at h2; rw [h2]
    exact mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ h2_mem)
  have hnot : (U3 L).filter (fun x => ¬ x % 3 = 1) = (U3 L).filter (fun x => x % 3 = 2) := by
    ext x; simp only [Finset.mem_filter, mem_U3_iff_b32]; omega
  have hpart_num : ∑ x ∈ U3 L, perronZ γ L x * Real.log (fiberRatio γ L x) =
      (1 + p0) * ∑ x ∈ (U3 L).filter (fun x => x % 3 = 2), perronZ γ L x * Real.log (fiberRatio γ L x) := by
    rw [← Finset.sum_filter_add_sum_filter_not (U3 L) (fun x => x % 3 = 1), hnot, hN1_eq]; ring
  have hpart_den : ((U3 L).card : ℝ) =
      (1 + p0) * ∑ x ∈ (U3 L).filter (fun x => x % 3 = 2), perronZ γ L x := by
    rw [← perronZ_sum_U3_b32 (by omega) γ,
      ← Finset.sum_filter_add_sum_filter_not (U3 L) (fun x => x % 3 = 1), hnot, hZ1_eq]; ring
  unfold cylFwdKL fwdKL
  dsimp only
  simp only [pow_one]
  rw [hpart_num, one_div, ← div_eq_inv_mul, hpart_den]
  have h1p0 : 1 + p0 ≠ 0 := ne_of_gt (by linarith [p0_pos_b32 γ])
  have hp0_ne : p0 ≠ 0 := ne_of_gt (p0_pos_b32 γ)
  have hw12 : w % 3 = 1 ∨ w % 3 = 2 := by have := (mem_U3_iff_b32.1 hw).2; omega
  rcases hw12 with h1 | h2
  · rw [h1, hN1_eq, hZ1_eq, mul_div_mul_left _ _ hp0_ne, mul_div_mul_left _ _ h1p0]
  · rw [h2, mul_div_mul_left _ _ h1p0]

private lemma oddBase3_mod_compat_b32 {L : ℕ} (hL : 3 ≤ L) {x : ℕ} (hx : x ∈ Act3 L) :
    oddBase3 (L - 1) (x % 3 ^ (L - 1)) = (oddBase3 L x) % 3 ^ (L - 2) := by
  have hx' := mem_Act3_iff_b32.1 hx
  have h3Lm1 : 3 ^ (L - 1) = 3 * 3 ^ (L - 2) := pow_three_succ_pred_b32 (by omega)
  have hdvd9 : 9 ∣ 3 ^ (L - 1) := by
    have h1 : L - 1 = 2 + (L - 3) := by omega
    rw [h1, pow_add]; norm_num
  have hxm9 : (x % 3 ^ (L - 1)) % 9 = x % 9 := Nat.mod_mod_of_dvd x hdvd9
  unfold oddBase3
  have hsub : L - 1 - 1 = L - 2 := by omega
  rw [hsub, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : L - 2 ≤ L - 1))]
  have hq : x = 3 ^ (L - 1) * (x / 3 ^ (L - 1)) + x % 3 ^ (L - 1) := (Nat.div_add_mod x _).symm
  have h2x_pos : 1 ≤ 2 * (x % 3 ^ (L - 1)) := by omega
  have hdiv_eq : (2 * x - 1) / 3 = 2 * (x / 3 ^ (L - 1)) * 3 ^ (L - 2) + (2 * (x % 3 ^ (L - 1)) - 1) / 3 := by
    have h2x : 2 * x = 3 * (2 * (x / 3 ^ (L - 1)) * 3 ^ (L - 2)) + 2 * (x % 3 ^ (L - 1)) := by
      calc 2 * x = 2 * (3 ^ (L - 1) * (x / 3 ^ (L - 1)) + x % 3 ^ (L - 1)) := by rw [← hq]
        _ = 2 * (3 * 3 ^ (L - 2) * (x / 3 ^ (L - 1)) + x % 3 ^ (L - 1)) := by rw [h3Lm1]
        _ = 3 * (2 * (x / 3 ^ (L - 1)) * 3 ^ (L - 2)) + 2 * (x % 3 ^ (L - 1)) := by ring
    have hnum : 2 * x - 1 = 3 * (2 * (x / 3 ^ (L - 1)) * 3 ^ (L - 2)) + (2 * (x % 3 ^ (L - 1)) - 1) := by omega
    rw [hnum, Nat.mul_add_div (by norm_num)]
  rw [hdiv_eq, Nat.mul_add_mod_self_right]

private lemma cylFwdKL_log_sum_step_b32 {L m : ℕ} (hm : 2 ≤ m) (hmL : m + 1 ≤ L) (γ : ℝ)
    {w : ℕ} (hw : w ∈ U3 m) :
    cylFwdKL γ L m w ≤
      pDblT γ m w * cylFwdKL γ L m (dbl3 m w) +
        pActT γ m w * cylFwdKL γ (L - 1) (m - 1) (oddBase3 m w) := by
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hdvd9m : 9 ∣ 3 ^ m := by
    have h1 : m = 2 + (m - 2) := by omega
    rw [h1, pow_add]; norm_num
  have hw_mod : w % 3 ^ m = w := Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hw).1
  have hdw_mod : dbl3 m w % 3 ^ m = dbl3 m w := Nat.mod_eq_of_lt (mem_U3_iff_b32.1 (mem_U3_dbl3_b32 (by omega) hw)).1
  have hCw_den : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x =
      (3 ^ (L - m) : ℝ) * perronZ γ m w := sum_cyl_perronZ_b32 (by omega) (by omega) γ hw
  have hCdw_den : ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m w), perronZ γ L y =
      (3 ^ (L - m) : ℝ) * perronZ γ m (dbl3 m w) :=
    sum_cyl_perronZ_b32 (by omega) (by omega) γ (mem_U3_dbl3_b32 (by omega) hw)
  have hCw_pos : 0 < (3 ^ (L - m) : ℝ) * perronZ γ m w :=
    mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ hw)
  have hCdw_pos : 0 < (3 ^ (L - m) : ℝ) * perronZ γ m (dbl3 m w) :=
    mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hw))
  by_cases hact : w % 9 = 2 ∨ w % 9 = 8
  · -- Active case: apply 2-term log-sum pointwise on `C_w`, then sum via `dbl3 L` & `oddBase3 L` bijections!
    have hwA : w ∈ Act3 m := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hw).1, hact⟩
    have hob_U : oddBase3 m w ∈ U3 (m - 1) := oddBase3_mem_U3_b32 hm hwA
    have hob_mod : oddBase3 m w % 3 ^ (m - 1) = oddBase3 m w := Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hob_U).1
    have hD_den : ∑ v ∈ (U3 (L - 1)).filter (fun v => v % 3 ^ (m - 1) = oddBase3 m w), perronZ γ (L - 1) v =
        (3 ^ (L - 1 - (m - 1)) : ℝ) * perronZ γ (m - 1) (oddBase3 m w) :=
      sum_cyl_perronZ_b32 (by omega) (by omega) γ hob_U
    have hexp_eq : L - 1 - (m - 1) = L - m := by omega
    rw [hexp_eq] at hD_den
    have hD_pos : 0 < (3 ^ (L - m) : ℝ) * perronZ γ (m - 1) (oddBase3 m w) :=
      mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ hob_U)
    have hpt : ∀ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w),
        perronZ γ L x * Real.log (fiberRatio γ L x) ≤
          p0 * (perronZ γ L (dbl3 L x) * Real.log (fiberRatio γ L (dbl3 L x))) +
            (((3 : ℝ) / 2) ^ γ / h3 γ) *
              (perronZ γ (L - 1) (oddBase3 L x) * Real.log (fiberRatio γ (L - 1) (oddBase3 L x))) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hx9 : x % 9 = w % 9 := by rw [← Nat.mod_mod_of_dvd x hdvd9m, hx.2]
      have hxA : x ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hx.1).1, by rw [hx9]; exact hact⟩
      have hxm_U : x % 3 ^ (L - 1) ∈ U3 (L - 1) := by
        rw [mem_U3_iff_b32]
        refine ⟨Nat.mod_lt _ (pow_three_pos_b32 _), ?_⟩
        have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b32 (by omega)⟩
        rw [Nat.mod_mod_of_dvd x h3d]
        exact (mem_U3_iff_b32.1 hx.1).2
      have hxm9 : (x % 3 ^ (L - 1)) % 9 = w % 9 := by
        have hdvd : 9 ∣ 3 ^ (L - 1) := by
          have h1 : L - 1 = 2 + (L - 3) := by omega
          rw [h1, pow_add]; norm_num
        rw [Nat.mod_mod_of_dvd x hdvd, hx9]
      have heigL := perronZ_eigen_b32 (by omega : 2 ≤ L) γ hx.1
      simp only [show x % 9 = 2 ∨ x % 9 = 8 by rw [hx9]; exact hact, ↓reduceIte] at heigL
      have heigLm1 := perronZ_eigen_b32 (by omega : 2 ≤ L - 1) γ hxm_U
      simp only [show (x % 3 ^ (L - 1)) % 9 = 2 ∨ (x % 3 ^ (L - 1)) % 9 = 8 by rw [hxm9]; exact hact, ↓reduceIte] at heigLm1
      have hdbl_mod : dbl3 (L - 1) (x % 3 ^ (L - 1)) = (dbl3 L x) % 3 ^ (L - 1) := by
        unfold dbl3
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : L - 1 ≤ L)),
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hob_mod_x : oddBase3 (L - 1) (x % 3 ^ (L - 1)) = (oddBase3 L x) % 3 ^ (L - 2) :=
        oddBase3_mod_compat_b32 (by omega) hxA
      set a := p0 * perronZ γ L (dbl3 L x)
      set b := (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (L - 1) (oddBase3 L x)
      set a' := p0 * perronZ γ (L - 1) ((dbl3 L x) % 3 ^ (L - 1))
      set b' := (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (L - 2) ((oddBase3 L x) % 3 ^ (L - 2))
      have ha : 0 < a := mul_pos (p0_pos_b32 γ) (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hx.1))
      have hb : 0 < b := mul_pos (div_pos (by positivity) (h3_pos_b32 γ)) (perronZ_pos_b32 (by omega) γ (oddBase3_mem_U3_b32 (by omega) hxA))
      have ha' : 0 < a' := mul_pos (p0_pos_b32 γ)
        (perronZ_pos_b32 (by omega) γ (by rw [← hdbl_mod]; exact mem_U3_dbl3_b32 (by omega) hxm_U))
      have hb' : 0 < b' := mul_pos (div_pos (by positivity) (h3_pos_b32 γ))
        (perronZ_pos_b32 (by omega) γ (by
          rw [← hob_mod_x]
          have hxmA : x % 3 ^ (L - 1) ∈ Act3 (L - 1) :=
            mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hxm_U).1, by rw [hxm9]; exact hact⟩
          have h := oddBase3_mem_U3_b32 (by omega : 2 ≤ L - 1) hxmA
          simpa [show L - 1 - 1 = L - 2 by omega] using h))
      have hab_eq : a + b = perronZ γ L x := by linarith
      have hab'_eq : a' + b' = perronZ γ (L - 1) (x % 3 ^ (L - 1)) := by
        rw [hdbl_mod, hob_mod_x] at heigLm1
        have hsub : L - 1 - 1 = L - 2 := by omega
        rw [hsub] at heigLm1
        linarith
      have hls := two_term_log_sum_b32 ha hb ha' hb'
      rw [hab_eq, hab'_eq] at hls
      have hra : a / a' = fiberRatio γ L (dbl3 L x) := by
        unfold a a' fiberRatio
        exact mul_div_mul_left _ _ (ne_of_gt (p0_pos_b32 γ))
      have hrb : b / b' = fiberRatio γ (L - 1) (oddBase3 L x) := by
        unfold b b' fiberRatio
        have hsub : L - 1 - 1 = L - 2 := by omega
        rw [hsub]
        exact mul_div_mul_left _ _ (ne_of_gt (div_pos (by positivity) (h3_pos_b32 γ)))
      rw [hra, hrb] at hls
      have hfrx : fiberRatio γ L x = perronZ γ L x / perronZ γ (L - 1) (x % 3 ^ (L - 1)) := rfl
      rw [hfrx]
      calc perronZ γ L x * Real.log (perronZ γ L x / perronZ γ (L - 1) (x % 3 ^ (L - 1)))
          ≤ a * Real.log (fiberRatio γ L (dbl3 L x)) + b * Real.log (fiberRatio γ (L - 1) (oddBase3 L x)) := hls
        _ = _ := by unfold a b; ring
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_cyl_dbl3_b32 (m := m) (L := L) (by omega) (by omega) hw
        (fun x => perronZ γ L x * Real.log (fiberRatio γ L x))] at hsum_le
    -- Bijection `oddBase3 L : C_w → D`!
    have hbij_ob : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w),
          perronZ γ (L - 1) (oddBase3 L x) * Real.log (fiberRatio γ (L - 1) (oddBase3 L x)) =
        ∑ v ∈ (U3 (L - 1)).filter (fun v => v % 3 ^ (m - 1) = oddBase3 m w),
          perronZ γ (L - 1) v * Real.log (fiberRatio γ (L - 1) v) := by
      refine Finset.sum_bij (fun x _ => oddBase3 L x) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        have hx9 : x % 9 = w % 9 := by rw [← Nat.mod_mod_of_dvd x hdvd9m, hx.2]
        have hxA : x ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hx.1).1, by rw [hx9]; exact hact⟩
        have hobU := oddBase3_mem_U3_b32 (by omega : 2 ≤ L) hxA
        refine ⟨hobU, ?_⟩
        have hob_L : oddBase3 L x ∈ U3 L := by
          rw [mem_U3_iff_b32] at hobU ⊢
          have : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b32 (by omega)
          exact ⟨by omega, hobU.2⟩
        have hm_eq : m - 1 + 1 = m := by omega
        have hiff := parentAct3_mod_iff_b32 (m := m - 1) (by omega) (by omega)
          (by rwa [hm_eq]) hob_L
        rw [hm_eq, parentAct3_oddBase3_b32 (by omega) hxA] at hiff
        exact hiff.1 hx.2
      · intro a ha b hb hab
        simp only [Finset.mem_filter] at ha hb
        have ha9 : a % 9 = w % 9 := by rw [← Nat.mod_mod_of_dvd a hdvd9m, ha.2]
        have hb9 : b % 9 = w % 9 := by rw [← Nat.mod_mod_of_dvd b hdvd9m, hb.2]
        have haA : a ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 ha.1).1, by rw [ha9]; exact hact⟩
        have hbA : b ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hb.1).1, by rw [hb9]; exact hact⟩
        have h1 := congrArg (parentAct3 L) hab
        rwa [parentAct3_oddBase3_b32 (by omega) haA, parentAct3_oddBase3_b32 (by omega) hbA] at h1
      · intro v hv
        simp only [Finset.mem_filter] at hv
        have hv_L : v ∈ U3 L := by
          rw [mem_U3_iff_b32] at hv ⊢
          have : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b32 (by omega)
          exact ⟨by omega, hv.1.2⟩
        have hpaA := parentAct3_mem_Act3_b32 (by omega : 2 ≤ L) hv_L
        have hm_eq : m - 1 + 1 = m := by omega
        have hiff := parentAct3_mod_iff_b32 (m := m - 1) (by omega) (by omega)
          (by rwa [hm_eq]) hv_L
        rw [hm_eq] at hiff
        refine ⟨parentAct3 L v, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hpaA).1, hiff.2 hv.2⟩,
          oddBase3_parentAct3_b32 (by omega) hv.1⟩
    rw [hbij_ob] at hsum_le
    -- Divide by `∑_{C_w} z_L = 3^{L - m} z_m(w)`!
    unfold cylFwdKL
    dsimp only
    rw [hw_mod, hdw_mod, hob_mod, hCw_den, hCdw_den, hD_den]
    have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hCw_pos)
    have hrhs_eq : (p0 * ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m w),
          perronZ γ L y * Real.log (fiberRatio γ L y) +
        (((3 : ℝ) / 2) ^ γ / h3 γ) * ∑ v ∈ (U3 (L - 1)).filter (fun v => v % 3 ^ (m - 1) = oddBase3 m w),
          perronZ γ (L - 1) v * Real.log (fiberRatio γ (L - 1) v)) /
        ((3 ^ (L - m) : ℝ) * perronZ γ m w) =
      pDblT γ m w * ((∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m w),
          perronZ γ L y * Real.log (fiberRatio γ L y)) / ((3 ^ (L - m) : ℝ) * perronZ γ m (dbl3 m w))) +
        pActT γ m w * ((∑ v ∈ (U3 (L - 1)).filter (fun v => v % 3 ^ (m - 1) = oddBase3 m w),
          perronZ γ (L - 1) v * Real.log (fiberRatio γ (L - 1) v)) / ((3 ^ (L - m) : ℝ) * perronZ γ (m - 1) (oddBase3 m w))) := by
      have hpD : pDblT γ m w = p0 * perronZ γ m (dbl3 m w) / perronZ γ m w := by
        unfold pDblT p0; ring
      have hpA : pActT γ m w = (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (m - 1) (oddBase3 m w) / perronZ γ m w := by
        unfold pActT; simp only [hact, ↓reduceIte]
        have ham : arithMean3 (perronZ γ m (oddLift3 m w 0)) (perronZ γ m (oddLift3 m w 1))
            (perronZ γ m (oddLift3 m w 2)) = perronZ γ (m - 1) (oddBase3 m w) := by
          unfold arithMean3; rw [perronZ_sum_oddLift3_b32 hm γ hwA]; ring
        rw [ham]; ring
      rw [hpD, hpA]
      have h3ne : (3 ^ (L - m) : ℝ) ≠ 0 := by positivity
      have hzw := ne_of_gt (perronZ_pos_b32 (by omega) γ hw)
      have hzdw := ne_of_gt (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hw))
      have hzob := ne_of_gt (perronZ_pos_b32 (by omega) γ hob_U)
      field_simp [h3ne, hzw, hzdw, hzob]
    rw [← hrhs_eq]
    exact hdiv
  · -- Inactive case: exact equality `cylFwdKL γ L m w = cylFwdKL γ L m (dbl3 m w)` and `pDblT = 1, pActT = 0`!
    have hpA : pActT γ m w = 0 := by unfold pActT; simp only [hact, ↓reduceIte]
    have hpD : pDblT γ m w = 1 := by linarith [pDblT_add_pActT_b32 hm γ hw]
    rw [hpD, hpA, one_mul, zero_mul, add_zero]
    have hpt : ∀ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w),
        perronZ γ L x * Real.log (fiberRatio γ L x) =
          p0 * (perronZ γ L (dbl3 L x) * Real.log (fiberRatio γ L (dbl3 L x))) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hx9 : x % 9 = w % 9 := by rw [← Nat.mod_mod_of_dvd x hdvd9m, hx.2]
      have hxm_U : x % 3 ^ (L - 1) ∈ U3 (L - 1) := by
        rw [mem_U3_iff_b32]
        refine ⟨Nat.mod_lt _ (pow_three_pos_b32 _), ?_⟩
        have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b32 (by omega)⟩
        rw [Nat.mod_mod_of_dvd x h3d]
        exact (mem_U3_iff_b32.1 hx.1).2
      have hxm9 : (x % 3 ^ (L - 1)) % 9 = w % 9 := by
        have hdvd : 9 ∣ 3 ^ (L - 1) := by
          have h1 : L - 1 = 2 + (L - 3) := by omega
          rw [h1, pow_add]; norm_num
        rw [Nat.mod_mod_of_dvd x hdvd, hx9]
      have heigL := perronZ_eigen_b32 (by omega : 2 ≤ L) γ hx.1
      simp only [show ¬ (x % 9 = 2 ∨ x % 9 = 8) by rw [hx9]; exact hact, ↓reduceIte] at heigL
      have heigLm1 := perronZ_eigen_b32 (by omega : 2 ≤ L - 1) γ hxm_U
      simp only [show ¬ ((x % 3 ^ (L - 1)) % 9 = 2 ∨ (x % 3 ^ (L - 1)) % 9 = 8) by rw [hxm9]; exact hact, ↓reduceIte] at heigLm1
      have hdbl_mod : dbl3 (L - 1) (x % 3 ^ (L - 1)) = (dbl3 L x) % 3 ^ (L - 1) := by
        unfold dbl3
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : L - 1 ≤ L)),
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hzL : perronZ γ L x = p0 * perronZ γ L (dbl3 L x) := sub_eq_zero.1 heigL
      have hzLm1 : perronZ γ (L - 1) (x % 3 ^ (L - 1)) = p0 * perronZ γ (L - 1) ((dbl3 L x) % 3 ^ (L - 1)) := by
        rw [← hdbl_mod]; exact sub_eq_zero.1 heigLm1
      have hfr : fiberRatio γ L x = fiberRatio γ L (dbl3 L x) := by
        unfold fiberRatio
        rw [hzL, hzLm1]
        exact mul_div_mul_left _ _ (ne_of_gt (p0_pos_b32 γ))
      rw [hzL, hfr]; ring
    have hzm : perronZ γ m w = p0 * perronZ γ m (dbl3 m w) := by
      have heigm := perronZ_eigen_b32 hm γ hw
      simp only [hact, ↓reduceIte] at heigm
      exact sub_eq_zero.1 heigm
    unfold cylFwdKL
    dsimp only
    rw [hw_mod, hdw_mod, hCw_den, hCdw_den, Finset.sum_congr rfl hpt, ← Finset.mul_sum,
      sum_cyl_dbl3_b32 (m := m) (L := L) (by omega) (by omega) hw
        (fun x => perronZ γ L x * Real.log (fiberRatio γ L x)), hzm]
    have h1 : (3 ^ (L - m) : ℝ) * (p0 * perronZ γ m (dbl3 m w)) =
        p0 * ((3 ^ (L - m) : ℝ) * perronZ γ m (dbl3 m w)) := by ring
    rw [h1, mul_div_mul_left _ _ (ne_of_gt (p0_pos_b32 γ))]

private lemma cylFwdKL_le_fwdKL_b32 (m : ℕ) (hm : 1 ≤ m) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (γ : ℝ), ∀ w ∈ U3 m, cylFwdKL γ (m + k) m w ≤ fwdKL γ (k + 1) := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      intro k hk γ w hw
      have heq : 1 + k = k + 1 := by omega
      rw [heq, cylFwdKL_base_one_b32 (by omega) γ hw]
    | succ s =>
      intro k hk γ w hw
      have hm2 : 2 ≤ s + 2 := by omega
      have hih := ih (by omega : 1 ≤ s + 1) k hk γ
      refine dbl3_cycle_max_principle_b32 hm2 γ (cylFwdKL γ (s + 2 + k) (s + 2)) (fwdKL γ (k + 1)) ?_ ?_ w hw
      · intro v hv hinact
        have h1 := cylFwdKL_log_sum_step_b32 hm2 (by omega : s + 2 + 1 ≤ s + 2 + k) γ hv
        have hpA : pActT γ (s + 2) v = 0 := by unfold pActT; simp only [hinact, ↓reduceIte]
        have hpD : pDblT γ (s + 2) v = 1 := by linarith [pDblT_add_pActT_b32 hm2 γ hv]
        rw [hpD, hpA, one_mul, zero_mul, add_zero] at h1
        exact h1
      · intro v hvA
        have hvU : v ∈ U3 (s + 2) := (Finset.mem_filter.1 hvA).1
        have h1 := cylFwdKL_log_sum_step_b32 hm2 (by omega : s + 2 + 1 ≤ s + 2 + k) γ hvU
        have hobU : oddBase3 (s + 2) v ∈ U3 (s + 1) := oddBase3_mem_U3_b32 hm2 hvA
        have hsub1 : s + 2 + k - 1 = s + 1 + k := by omega
        have hsub2 : s + 2 - 1 = s + 1 := by omega
        rw [hsub1, hsub2] at h1
        have h2 := hih _ hobU
        have hpA_nn : 0 ≤ pActT γ (s + 2) v := by
          unfold pActT; simp only [(mem_Act3_iff_b32.1 hvA).2, ↓reduceIte]
          have hz0 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hm2 hvA (r := 0) (by norm_num))
          have hz1 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hm2 hvA (r := 1) (by norm_num))
          have hz2 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hm2 hvA (r := 2) (by norm_num))
          have ham : 0 ≤ arithMean3 (perronZ γ (s + 2) (oddLift3 (s + 2) v 0))
              (perronZ γ (s + 2) (oddLift3 (s + 2) v 1)) (perronZ γ (s + 2) (oddLift3 (s + 2) v 2)) := by
            unfold arithMean3; positivity
          exact div_nonneg (mul_nonneg (by positivity) ham)
            (mul_nonneg (le_of_lt (h3_pos_b32 γ)) (le_of_lt (perronZ_pos_b32 (by omega) γ hvU)))
        have hmul := mul_le_mul_of_nonneg_left h2 hpA_nn
        linarith

private lemma cylProjZ_klPathFull_le_b32 {L m : ℕ} (hm : 2 ≤ m) (hmL : m ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {u : ℕ} (hu : u ∈ U3 L) :
    0 ≤ cylProjZ γ L m (klPathFull γ L) u ∧
    cylProjZ γ L m (klPathFull γ L) u ≤ (9 / 2 : ℝ) * fwdKL γ (L - m + 2) := by
  have hm_ne : m ≠ 0 := by omega
  have hum_U : u % 3 ^ m ∈ U3 m := by
    rw [mem_U3_iff_b32]
    refine ⟨Nat.mod_lt _ (pow_three_pos_b32 m), ?_⟩
    rw [Nat.mod_mod_of_dvd _ ⟨3 ^ (m - 1), pow_three_succ_pred_b32 (by omega)⟩]
    exact (mem_U3_iff_b32.1 hu).2
  have hrew_w : ∀ w ∈ U3 m, cylProjZ γ L m (klPathFull γ L) w =
      (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x * klPathFull γ L x) /
        ((3 ^ (L - m) : ℝ) * perronZ γ m w) := by
    intro w hw
    unfold cylProjZ
    simp only [hm_ne, ↓reduceIte, Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hw).1]
    unfold piZ
    have hnum : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w),
        perronZ γ L x / ((U3 L).card : ℝ) * klPathFull γ L x =
        (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x * klPathFull γ L x) / ((U3 L).card : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hnum, ← Finset.sum_div, div_div_div_cancel_right₀ (ne_of_gt (card_U3_pos_b32 (by omega))),
      sum_cyl_perronZ_b32 (by omega) hmL γ hw]
  have hcyl_eq_mod : cylProjZ γ L m (klPathFull γ L) u = cylProjZ γ L m (klPathFull γ L) (u % 3 ^ m) := by
    unfold cylProjZ; simp only [hm_ne, ↓reduceIte, Nat.mod_mod]
  rw [hcyl_eq_mod]
  constructor
  · rw [hrew_w _ hum_U]
    exact div_nonneg (Finset.sum_nonneg fun x hx => mul_nonneg
      (le_of_lt (perronZ_pos_b32 (by omega) γ (Finset.mem_filter.1 hx).1))
      (klPathFull_nonneg_b32 (by omega) hγ1 (Finset.mem_filter.1 hx).1))
      (mul_nonneg (by positivity) (le_of_lt (perronZ_pos_b32 (by omega) γ hum_U)))
  · -- Apply `dbl3_cycle_max_principle_b32` to `w ↦ cylProjZ γ L m (klPathFull γ L) w` on `U3 m`!
    set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
    have hdvd9m : 9 ∣ 3 ^ m := by
      have h1 : m = 2 + (m - 2) := by omega
      rw [h1, pow_add]; norm_num
    refine dbl3_cycle_max_principle_b32 hm γ (cylProjZ γ L m (klPathFull γ L))
      ((9 / 2 : ℝ) * fwdKL γ (L - m + 2)) ?_ ?_ (u % 3 ^ m) hum_U
    · intro w hw hinact
      have hrec : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x * klPathFull γ L x =
          p0 * ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m w), perronZ γ L y * klPathFull γ L y := by
        rw [← sum_cyl_dbl3_b32 (by omega) hmL hw (fun x => perronZ γ L x * klPathFull γ L x), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        have hx9 : x % 9 = w % 9 := by rw [← Nat.mod_mod_of_dvd x hdvd9m, hx.2]
        have heq := klPathFull_func_eq_b32 (by omega) γ hx.1
        rw [klStepTB_inact_zero_b32 (by omega) γ hx.1 (by rw [hx9]; exact hinact), mul_zero] at heq
        linarith
      have hzm : perronZ γ m w = p0 * perronZ γ m (dbl3 m w) := by
        have heigm := perronZ_eigen_b32 hm γ hw
        simp only [hinact, ↓reduceIte] at heigm
        exact sub_eq_zero.1 heigm
      rw [hrew_w w hw, hrew_w (dbl3 m w) (mem_U3_dbl3_b32 (by omega) hw), hrec, hzm]
      have h1 : (3 ^ (L - m) : ℝ) * (p0 * perronZ γ m (dbl3 m w)) =
          p0 * ((3 ^ (L - m) : ℝ) * perronZ γ m (dbl3 m w)) := by ring
      rw [h1, mul_div_mul_left _ _ (ne_of_gt (p0_pos_b32 γ))]
    · intro w hwA
      have hwU : w ∈ U3 m := (Finset.mem_filter.1 hwA).1
      have hact := (mem_Act3_iff_b32.1 hwA).2
      have hobU : oddBase3 m w ∈ U3 (m - 1) := oddBase3_mem_U3_b32 hm hwA
      have hrec : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x * klPathFull γ L x =
          p0 * ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m w), perronZ γ L y * klPathFull γ L y +
            ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x * klStepTB γ L x := by
        rw [← sum_cyl_dbl3_b32 (by omega) hmL hwU (fun x => perronZ γ L x * klPathFull γ L x),
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have heq := klPathFull_func_eq_b32 (by omega) γ (Finset.mem_filter.1 hx).1
        linarith
      -- Bound `∑_{C_w} z_L klStepTB` via `klStepTB_le_nine_halves_fiber_b32` + `sum_cyl_fullA_b32`!
      have hstep_sum : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x * klStepTB γ L x ≤
          (9 / 2 : ℝ) * (1 - p0) *
            ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ (m - 1) = oddBase3 m w),
              perronZ γ L y * Real.log (fiberRatio γ L y) := by
        have h1 : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x * klStepTB γ L x ≤
            (9 / 2 : ℝ) * ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w),
              fullA γ L (fun y => perronZ γ L y * Real.log (fiberRatio γ L y)) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x hx => ?_
          simp only [Finset.mem_filter] at hx
          have hx9 : x % 9 = w % 9 := by rw [← Nat.mod_mod_of_dvd x hdvd9m, hx.2]
          have hxA : x ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hx.1).1, by rw [hx9]; exact hact⟩
          have hle := klStepTB_le_nine_halves_fiber_b32 (by omega) hγ1 hxA
          unfold fullA
          simp only [show x % 9 = 2 ∨ x % 9 = 8 by rw [hx9]; exact hact, ↓reduceIte]
          linarith
        have hA_sum := sum_cyl_fullA_b32 (L := L) (m := m - 1) (by omega) (by omega) γ
          (fun y => perronZ γ L y * Real.log (fiberRatio γ L y)) (by simpa [show m - 1 + 1 = m by omega] using hwU)
        simp only [show m - 1 + 1 = m by omega, hact, ↓reduceIte] at hA_sum
        rw [hA_sum] at h1
        linarith
      -- Bound `∑_{D} z_L log(fiberRatio) = (3^{L-(m-1)} z_{m-1}(ob)) * cylFwdKL γ L (m-1) ob ≤ ... * fwdKL γ (L - m + 2)`!
      have hD_den : ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ (m - 1) = oddBase3 m w), perronZ γ L y =
          (3 ^ (L - (m - 1)) : ℝ) * perronZ γ (m - 1) (oddBase3 m w) :=
        sum_cyl_perronZ_b32 (by omega) (by omega) γ hobU
      have hD_pos : 0 < (3 ^ (L - (m - 1)) : ℝ) * perronZ γ (m - 1) (oddBase3 m w) :=
        mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ hobU)
      have hcyl_le : cylFwdKL γ L (m - 1) (oddBase3 m w) ≤ fwdKL γ (L - m + 2) := by
        have hk : 1 ≤ L - (m - 1) := by omega
        have hsum_L : (m - 1) + (L - (m - 1)) = L := by omega
        have hsub_k : (L - (m - 1)) + 1 = L - m + 2 := by omega
        have h := cylFwdKL_le_fwdKL_b32 (m - 1) (by omega) (L - (m - 1)) hk γ (oddBase3 m w) hobU
        rwa [hsum_L, hsub_k] at h
      have hD_le : ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ (m - 1) = oddBase3 m w),
            perronZ γ L y * Real.log (fiberRatio γ L y) ≤
          ((3 ^ (L - (m - 1)) : ℝ) * perronZ γ (m - 1) (oddBase3 m w)) * fwdKL γ (L - m + 2) := by
        unfold cylFwdKL at hcyl_le
        dsimp only at hcyl_le
        rw [Nat.mod_eq_of_lt (mem_U3_iff_b32.1 hobU).1, hD_den, div_le_iff₀ hD_pos] at hcyl_le
        linarith
      have hstep_final : ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x * klStepTB γ L x ≤
          ((3 ^ (L - m) : ℝ) * perronZ γ m w) * (pActT γ m w * ((9 / 2 : ℝ) * fwdKL γ (L - m + 2))) := by
        have h1 := le_trans hstep_sum
          (mul_le_mul_of_nonneg_left hD_le (show 0 ≤ (9 / 2 : ℝ) * (1 - p0) by linarith [one_sub_p0_pos_b32 γ]))
        have hpow3 : (3 ^ (L - (m - 1)) : ℝ) = 3 * (3 ^ (L - m) : ℝ) := by
          have hex : L - (m - 1) = (L - m) + 1 := by omega
          rw [hex, pow_succ]; ring
        have hpA_eq : pActT γ m w = (3 * (1 - p0)) * perronZ γ (m - 1) (oddBase3 m w) / perronZ γ m w := by
          unfold pActT; simp only [hact, ↓reduceIte]
          have ham : arithMean3 (perronZ γ m (oddLift3 m w 0)) (perronZ γ m (oddLift3 m w 1))
              (perronZ γ m (oddLift3 m w 2)) = perronZ γ (m - 1) (oddBase3 m w) := by
            unfold arithMean3; rw [perronZ_sum_oddLift3_b32 hm γ hwA]; ring
          rw [ham, one_sub_p0_eq_b32]
          have hh := ne_of_gt (h3_pos_b32 γ)
          have hzw := ne_of_gt (perronZ_pos_b32 (by omega) γ hwU)
          field_simp [hh, hzw]
        have hrew : (9 / 2 : ℝ) * (1 - p0) * (((3 ^ (L - (m - 1)) : ℝ) * perronZ γ (m - 1) (oddBase3 m w)) *
              fwdKL γ (L - m + 2)) =
            ((3 ^ (L - m) : ℝ) * perronZ γ m w) * (pActT γ m w * ((9 / 2 : ℝ) * fwdKL γ (L - m + 2))) := by
          rw [hpow3, hpA_eq]
          field_simp [ne_of_gt (perronZ_pos_b32 (by omega) γ hwU)]
        linarith
      rw [hrew_w w hwU, hrew_w (dbl3 m w) (mem_U3_dbl3_b32 (by omega) hwU), hrec]
      have hden_pos : 0 < (3 ^ (L - m) : ℝ) * perronZ γ m w :=
        mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ hwU)
      have hnum_le : p0 * ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m w), perronZ γ L y * klPathFull γ L y +
            ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = w), perronZ γ L x * klStepTB γ L x ≤
          p0 * ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m w), perronZ γ L y * klPathFull γ L y +
            ((3 ^ (L - m) : ℝ) * perronZ γ m w) * (pActT γ m w * ((9 / 2 : ℝ) * fwdKL γ (L - m + 2))) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      have hrhs : (p0 * ∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m w), perronZ γ L y * klPathFull γ L y +
            ((3 ^ (L - m) : ℝ) * perronZ γ m w) * (pActT γ m w * ((9 / 2 : ℝ) * fwdKL γ (L - m + 2)))) /
          ((3 ^ (L - m) : ℝ) * perronZ γ m w) =
          pDblT γ m w * ((∑ y ∈ (U3 L).filter (fun y => y % 3 ^ m = dbl3 m w),
              perronZ γ L y * klPathFull γ L y) / ((3 ^ (L - m) : ℝ) * perronZ γ m (dbl3 m w))) +
            pActT γ m w * ((9 / 2 : ℝ) * fwdKL γ (L - m + 2)) := by
        have hpD : pDblT γ m w = p0 * perronZ γ m (dbl3 m w) / perronZ γ m w := by
          unfold pDblT p0; ring
        rw [hpD]
        have h3ne : (3 ^ (L - m) : ℝ) ≠ 0 := by positivity
        have hzw := ne_of_gt (perronZ_pos_b32 (by omega) γ hwU)
        have hzdw := ne_of_gt (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hwU))
        field_simp [h3ne, hzw, hzdw]
      linarith

private lemma shannonH_one_nonneg_b32 (γ : ℝ) : 0 ≤ shannonH γ 1 := by
  unfold shannonH
  have hU1 : U3 1 = ({1, 2} : Finset ℕ) := by decide
  rw [hU1, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hz1 : 0 < perronZ γ 1 1 := perronZ_pos_b32 (by omega) γ (by rw [mem_U3_iff_b32]; norm_num)
  have hz2 : 0 < perronZ γ 1 2 := perronZ_pos_b32 (by omega) γ (by rw [mem_U3_iff_b32]; norm_num)
  have hsum : perronZ γ 1 1 + perronZ γ 1 2 = 2 := by
    have h := perronZ_sum_U3_b32 (show 1 ≤ 1 by omega) γ
    rw [hU1, Finset.sum_insert (by decide), Finset.sum_singleton] at h
    have hc : ({1, 2} : Finset ℕ).card = 2 := by decide
    rw [hc] at h; simpa using h
  have htl : ∀ t : ℝ, 0 < t → t - 1 ≤ t * Real.log t := by
    intro t ht
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt ht)
    have h3 : t * (t⁻¹ - 1) = 1 - t := by field_simp [ne_of_gt ht]
    linarith
  have h1 := htl _ hz1
  have h2 := htl _ hz2
  exact mul_nonneg (by positivity) (by linarith)

private lemma sPathFull_zero_lyapunov_wavelet_and_entropy_bounds_b32 {L : ℕ} (hL : 2 ≤ L)
    {γ : ℝ} (hγ1 : γ ≤ 1) {u : ℕ} (hu : u ∈ U3 L) :
    let E : ℝ := ∑ w ∈ U3 L, piZ γ L w * klPathFull γ L w
    sPathFull γ L u ≤ (L : ℝ) * E +
        ∑ j ∈ Finset.range (L - 1), linfU3 L ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) ∧
    (L : ℝ) * E +
        ∑ j ∈ Finset.range (L - 1), linfU3 L ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) ≤
      (L : ℝ) * E +
        ∑ m ∈ Finset.Icc 2 L, linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) ∧
    (L : ℝ) * E +
        ∑ m ∈ Finset.Icc 2 L, linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) ≤
      (L : ℝ) * E +
        ∑ k ∈ Finset.Icc 1 (L - 1), (k : ℝ) * linfU3 L (waveletZ γ L (L - k) (klPathFull γ L)) ∧
    (L : ℝ) * E +
        ∑ m ∈ Finset.Icc 2 L, linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) ≤
      ((L : ℝ) / (1 - (2 : ℝ) ^ (-γ) / h3 γ)) * (∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w) +
        (9 / 2 : ℝ) * (shannonH γ L - shannonH γ 1) ∧
    ((L : ℝ) / (1 - (2 : ℝ) ^ (-γ) / h3 γ)) * (∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w) +
        (9 / 2 : ℝ) * (shannonH γ L - shannonH γ 1) ≤
      (9 / 2 : ℝ) * ((L : ℝ) * fwdKL γ L + shannonH γ L) := by
  dsimp only
  set E : ℝ := ∑ w ∈ U3 L, piZ γ L w * klPathFull γ L w
  have hne := U3_nonempty_b32 (by omega : 1 ≤ L)
  have hstat := klPathFull_stat_and_delta0_b32 hL hγ1
  have hrow_pow : ∀ k : ℕ, ∀ v ∈ U3 L, ∑ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) k v w = 1 := by
    intro k; induction k with
    | zero =>
      intro v hv; simp only [markovPow]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [Ne.symm hwv]
      · intro hnv; exact absurd hv hnv
    | succ n ih =>
      intro v hv; simp only [markovPow]; rw [Finset.sum_comm]
      have h2 : ∀ x ∈ U3 L, ∑ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) n v x * fullMZKer γ L x w =
          markovPow (U3 L) (fullMZKer γ L) n v x := fun x hx => by
        rw [← Finset.mul_sum, fullMZKer_row_sum_b32 hL γ hx, mul_one]
      rw [Finset.sum_congr rfl h2, ih v hv]
  have hcenter : ∀ j : ℕ, ((fullMZ γ L)^[j] (klPathFull γ L)) u =
      E + ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) u := by
    intro j
    rw [fullMZ_iter_eq_markovPow_b32 hL γ (klPathFull γ L) j u hu,
      fullMZ_iter_eq_markovPow_b32 hL γ (fun w => klPathFull γ L w - E) j u hu]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow_pow j u hu, one_mul]
    ring
  -- Inequality 1: `sPathFull ≤ L * E + ∑_{j < L - 1} ‖M_z^j (kl_p - E)‖_∞` (using `M_z^{L-1}(kl_p - E) = 0`!).
  have hineq1 : sPathFull γ L u ≤ (L : ℝ) * E +
      ∑ j ∈ Finset.range (L - 1), linfU3 L ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) := by
    unfold sPathFull
    rw [Finset.sum_congr rfl fun j _ => hcenter j, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hsplit : Finset.range L = insert (L - 1) (Finset.range (L - 1)) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, Finset.range_add_one]
    rw [hsplit, Finset.sum_insert Finset.notMem_range_self, hstat.2.2.2.2 u hu, zero_add]
    have hsum_bd : ∑ j ∈ Finset.range (L - 1), ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) u ≤
        ∑ j ∈ Finset.range (L - 1), linfU3 L ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold linfU3; simp only [hne, ↓reduceDIte]
      exact le_trans (le_abs_self _) (Finset.le_sup' (f := fun x => |((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) x|) hu)
    linarith
  -- Inequality 2: `∑_{j < L - 1} ‖M_z^j (kl_p - E)‖_∞ ≤ ∑_{m ∈ Icc 2 L} ‖P_m - E‖_∞` via `[MD3]` + Markov contraction!
  have hineq2 : ∑ j ∈ Finset.range (L - 1), linfU3 L ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) ≤
      ∑ m ∈ Finset.Icc 2 L, linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) := by
    have hterm : ∀ j ∈ Finset.range (L - 1),
        linfU3 L ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) ≤
          linfU3 L (fun w => cylProjZ γ L (L - j) (klPathFull γ L) w - E) := by
      intro j hj
      have hjL : j < L - 1 := Finset.mem_range.1 hj
      have hth3 := (exact_cylinder_intertwining_triangular_wavelet_annihilation_and_rank_one_perfect_sampler.2.2.1
        L γ (klPathFull γ L) hL).2 j (by omega)
      have hsame : ∀ v ∈ U3 L, ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) v =
          ((fullMZ γ L)^[j] (fun w => cylProjZ γ L (L - j) (klPathFull γ L) w - E)) v := by
        intro v hv
        rw [fullMZ_iter_eq_markovPow_b32 hL γ _ j v hv,
          fullMZ_iter_eq_markovPow_b32 hL γ _ j v hv]
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← fullMZ_iter_eq_markovPow_b32 hL γ (klPathFull γ L) j v hv,
          ← fullMZ_iter_eq_markovPow_b32 hL γ (cylProjZ γ L (L - j) (klPathFull γ L)) j v hv, hth3 v hv]
      have hlinf_eq : linfU3 L ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) =
          linfU3 L ((fullMZ γ L)^[j] (fun w => cylProjZ γ L (L - j) (klPathFull γ L) w - E)) := by
        unfold linfU3; simp only [hne, ↓reduceDIte]
        exact Finset.sup'_congr hne rfl fun v hv => by rw [hsame v hv]
      rw [hlinf_eq]
      exact fullMZ_linf_contract_b32 hL γ _ j
    have hsum1 := Finset.sum_le_sum hterm
    have hreindex : ∑ j ∈ Finset.range (L - 1),
          linfU3 L (fun w => cylProjZ γ L (L - j) (klPathFull γ L) w - E) =
        ∑ m ∈ Finset.Icc 2 L, linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) := by
      refine Finset.sum_bij (fun j _ => L - j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro m hm; simp only [Finset.mem_Icc] at hm
        exact ⟨L - m, Finset.mem_range.2 (by omega), by omega⟩
    linarith
  -- Inequality 3: Telescope `P_m - E = ∑_{r=1}^{m-1} Δ_r` and swap sums!
  have hineq3 : ∑ m ∈ Finset.Icc 2 L, linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) ≤
      ∑ k ∈ Finset.Icc 1 (L - 1), (k : ℝ) * linfU3 L (waveletZ γ L (L - k) (klPathFull γ L)) := by
    have htele_m : ∀ m ∈ Finset.Icc 2 L,
        linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) ≤
          ∑ r ∈ Finset.Icc 1 (m - 1), linfU3 L (waveletZ γ L r (klPathFull γ L)) := by
      intro m hm
      have hm' := Finset.mem_Icc.1 hm
      unfold linfU3; simp only [hne, ↓reduceDIte]
      refine Finset.sup'_le hne _ fun w hw => ?_
      have hdecomp : cylProjZ γ L m (klPathFull γ L) w - E =
          ∑ r ∈ Finset.Icc 1 (m - 1), waveletZ γ L r (klPathFull γ L) w := by
        have hP1w : cylProjZ γ L 1 (klPathFull γ L) w = E := hstat.2.2.1 w hw
        rw [← hP1w]
        have hsum_r : ∀ n : ℕ, 1 ≤ n →
            ∑ r ∈ Finset.Icc 1 n, waveletZ γ L r (klPathFull γ L) w =
              cylProjZ γ L (n + 1) (klPathFull γ L) w - cylProjZ γ L 1 (klPathFull γ L) w := by
          intro n hn
          induction n with
          | zero => omega
          | succ s ihs =>
            cases s with
            | zero => simp [waveletZ]
            | succ t =>
              have hsplit : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit, Finset.sum_insert (by simp), ihs (by omega)]
              unfold waveletZ; ring
        rw [hsum_r (m - 1) (by omega), show m - 1 + 1 = m by omega]
      rw [hdecomp]
      calc |∑ r ∈ Finset.Icc 1 (m - 1), waveletZ γ L r (klPathFull γ L) w|
          ≤ ∑ r ∈ Finset.Icc 1 (m - 1), |waveletZ γ L r (klPathFull γ L) w| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Icc 1 (m - 1), (U3 L).sup' hne (fun x => |waveletZ γ L r (klPathFull γ L) x|) :=
              Finset.sum_le_sum fun r _ => Finset.le_sup' (f := fun x => |waveletZ γ L r (klPathFull γ L) x|) hw
    have hsum_t := Finset.sum_le_sum htele_m
    have hswap : ∑ m ∈ Finset.Icc 2 L, ∑ r ∈ Finset.Icc 1 (m - 1), linfU3 L (waveletZ γ L r (klPathFull γ L)) =
        ∑ r ∈ Finset.Icc 1 (L - 1), ((L - r : ℕ) : ℝ) * linfU3 L (waveletZ γ L r (klPathFull γ L)) := by
      have h1 : ∀ m ∈ Finset.Icc 2 L,
          ∑ r ∈ Finset.Icc 1 (m - 1), linfU3 L (waveletZ γ L r (klPathFull γ L)) =
            ∑ r ∈ Finset.Icc 1 (L - 1), if r ≤ m - 1 then linfU3 L (waveletZ γ L r (klPathFull γ L)) else 0 := by
        intro m hm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.Icc 2 L).filter (fun m => r ≤ m - 1) = Finset.Icc (r + 1) L := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢; omega
      rw [hfilt, Nat.card_Icc]
      congr 1
      have hr' := Finset.mem_Icc.1 hr
      exact_mod_cast (by omega : L + 1 - (r + 1) = L - r)
    have hreindex : ∑ r ∈ Finset.Icc 1 (L - 1), ((L - r : ℕ) : ℝ) * linfU3 L (waveletZ γ L r (klPathFull γ L)) =
        ∑ k ∈ Finset.Icc 1 (L - 1), (k : ℝ) * linfU3 L (waveletZ γ L (L - k) (klPathFull γ L)) := by
      refine Finset.sum_bij (fun r _ => L - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨L - k, Finset.mem_Icc.2 (by omega), by omega⟩
      · intro r hr; simp only [Finset.mem_Icc] at hr
        rw [show L - (L - r) = r by omega]
    linarith
  -- Inequality 4 (`[MF3]`!): `∑_{m=2}^L ‖P_m - E‖_∞ ≤ (9 / 2) * (H(z_L) - H(z_1))`!
  have hineq4 : ∑ m ∈ Finset.Icc 2 L, linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) ≤
      (9 / 2 : ℝ) * (shannonH γ L - shannonH γ 1) := by
    have hE_nn : 0 ≤ E := Finset.sum_nonneg fun w hw =>
      mul_nonneg (le_of_lt (piZ_pos_b32 (by omega) γ hw)) (klPathFull_nonneg_b32 hL hγ1 hw)
    have hE_le_max : ∀ m ∈ Finset.Icc 2 L, E ≤ (9 / 2 : ℝ) * fwdKL γ (L - m + 2) := by
      intro m hm
      have hm' := Finset.mem_Icc.1 hm
      -- Since `E = ∑_{w ∈ U3 L} piZ w * P_m(w)` (by tower property!) and `P_m(w) ≤ (9/2) fwdKL(L-m+2)`:
      have hmaps : ∀ w ∈ U3 L, w % 3 ^ m ∈ U3 m := fun w hw => by
        rw [mem_U3_iff_b32]
        refine ⟨Nat.mod_lt _ (pow_three_pos_b32 m), ?_⟩
        rw [Nat.mod_mod_of_dvd _ ⟨3 ^ (m - 1), pow_three_succ_pred_b32 (by omega)⟩]
        exact (mem_U3_iff_b32.1 hw).2
      have hE_eq_Pm : E = ∑ w ∈ U3 L, piZ γ L w * cylProjZ γ L m (klPathFull γ L) w := by
        unfold E
        rw [← Finset.sum_fiberwise_of_maps_to hmaps,
          ← Finset.sum_fiberwise_of_maps_to hmaps (f := fun w => piZ γ L w * cylProjZ γ L m (klPathFull γ L) w)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hden_pos : 0 < ∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), piZ γ L x := by
          unfold piZ
          rw [← Finset.sum_div, sum_cyl_perronZ_b32 (by omega) hm'.2 γ hr]
          exact div_pos (mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ hr)) (card_U3_pos_b32 (by omega))
        have hconst : ∀ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r),
            cylProjZ γ L m (klPathFull γ L) w =
              (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), piZ γ L x * klPathFull γ L x) /
                (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), piZ γ L x) := by
          intro w hw
          unfold cylProjZ
          simp only [show m ≠ 0 by omega, ↓reduceIte, (Finset.mem_filter.1 hw).2]
        calc ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r), piZ γ L w * klPathFull γ L w
            = (∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r), piZ γ L w) *
                ((∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), piZ γ L x * klPathFull γ L x) /
                  (∑ x ∈ (U3 L).filter (fun x => x % 3 ^ m = r), piZ γ L x)) :=
                (mul_div_cancel₀ _ (ne_of_gt hden_pos)).symm
          _ = ∑ w ∈ (U3 L).filter (fun w => w % 3 ^ m = r), piZ γ L w * cylProjZ γ L m (klPathFull γ L) w := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w hw => by rw [hconst w hw]
      rw [hE_eq_Pm]
      calc ∑ w ∈ U3 L, piZ γ L w * cylProjZ γ L m (klPathFull γ L) w
          ≤ ∑ w ∈ U3 L, piZ γ L w * ((9 / 2 : ℝ) * fwdKL γ (L - m + 2)) :=
              Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
                (cylProjZ_klPathFull_le_b32 hm'.1 hm'.2 hγ1 hw).2 (le_of_lt (piZ_pos_b32 (by omega) γ hw))
        _ = (∑ w ∈ U3 L, piZ γ L w) * ((9 / 2 : ℝ) * fwdKL γ (L - m + 2)) := (Finset.sum_mul _ _ _).symm
        _ = (9 / 2 : ℝ) * fwdKL γ (L - m + 2) := by rw [sum_U3_piZ_eq_one_b32 (by omega) γ, one_mul]
    have hterm_le : ∀ m ∈ Finset.Icc 2 L,
        linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) ≤ (9 / 2 : ℝ) * fwdKL γ (L - m + 2) := by
      intro m hm
      have hm' := Finset.mem_Icc.1 hm
      unfold linfU3; simp only [hne, ↓reduceDIte]
      refine Finset.sup'_le hne _ fun w hw => ?_
      have hPm := cylProjZ_klPathFull_le_b32 hm'.1 hm'.2 hγ1 hw
      have hEm := hE_le_max m hm
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hsum_le := Finset.sum_le_sum hterm_le
    have hreindex : ∑ m ∈ Finset.Icc 2 L, (9 / 2 : ℝ) * fwdKL γ (L - m + 2) =
        (9 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 L, fwdKL γ k := by
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_bij (fun m _ => L - m + 2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨L + 2 - k, Finset.mem_Icc.2 (by omega), by omega⟩
    have htele_H : ∑ k ∈ Finset.Icc 2 L, fwdKL γ k = shannonH γ L - shannonH γ 1 := by
      have hind : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 2 n, fwdKL γ k = shannonH γ n - shannonH γ 1 := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ih =>
          cases r with
          | zero => omega
          | succ s =>
            cases s with
            | zero =>
              have h1 : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
              rw [h1, Finset.sum_singleton]
              exact (exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge.2.1 2 γ (by omega)).2.1
            | succ t =>
              have hsplit : Finset.Icc 2 (t + 3) = insert (t + 3) (Finset.Icc 2 (t + 2)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
              have hf := (exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge.2.1
                (t + 3) γ (by omega)).2.1
              simp only [show t + 3 - 1 = t + 2 by omega] at hf
              linarith
      exact hind L hL
    linarith
  have hLE_eq : (L : ℝ) * E =
      ((L : ℝ) / (1 - (2 : ℝ) ^ (-γ) / h3 γ)) * (∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w) := by
    have hE1 : E = (1 / (1 - (2 : ℝ) ^ (-γ) / h3 γ)) * (∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w) := hstat.1
    rw [hE1]; ring
  have hLE_le : (L : ℝ) * E ≤ (9 / 2 : ℝ) * ((L : ℝ) * fwdKL γ L) := by
    have h1 := mul_le_mul_of_nonneg_left hstat.2.1 (show (0 : ℝ) ≤ (L : ℝ) by positivity)
    linarith
  refine ⟨hineq1, by linarith, by linarith, ?_, ?_⟩
  · rw [← hLE_eq]; linarith
  · rw [← hLE_eq]; linarith [shannonH_one_nonneg_b32 γ]

/-! #### Full-Space `M_{B, L}` Excursion KL, Bretagnolle–Huber Overlap, `π̃_B` Stationarity, & Pure-Entropy Global Descent Knockout -/

private lemma pDblB_bounds_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < pDblB γ L u ∧ pDblB γ L u ≤ 1 ∧ pDblB γ L u + pActB γ L u = 1 ∧
    (u ∈ Act3 L → 0 < pActB γ L u ∧ pDblB γ L u < 1) ∧
    (¬ (u % 9 = 2 ∨ u % 9 = 8) → pActB γ L u = 0 ∧ pDblB γ L u = 1) := by
  have ha_pos : 0 < pbDoubleWeight L γ (perronZ γ L) u :=
    mul_pos (by positivity) (perronZ_pos_b32 (by omega) γ (mem_U3_dbl3_b32 (by omega) hu))
  have hb_nn : 0 ≤ pbActWeight L γ (perronZ γ L) u := by
    unfold pbActWeight
    split_ifs with hact
    · have huA : u ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hu).1, hact⟩
      have hz0 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL huA (r := 0) (by norm_num))
      have hz1 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL huA (r := 1) (by norm_num))
      have hz2 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL huA (r := 2) (by norm_num))
      have hgm : 0 < geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
          (perronZ γ L (oddLift3 L u 2)) := by unfold geomMean3; positivity
      exact le_of_lt (mul_pos (by positivity) hgm)
    · exact le_rfl
  have hbel_eq : bellmanOp L γ geomMean3 (perronZ γ L) u =
      pbDoubleWeight L γ (perronZ γ L) u + pbActWeight L γ (perronZ γ L) u := by
    unfold bellmanOp pbDoubleWeight pbActWeight; split_ifs <;> ring
  have hbel_pos : 0 < bellmanOp L γ geomMean3 (perronZ γ L) u := by linarith
  have hpD_pos : 0 < pDblB γ L u := div_pos ha_pos hbel_pos
  have hpD_le1 : pDblB γ L u ≤ 1 := (div_le_one hbel_pos).2 (by linarith)
  have hsum1 : pDblB γ L u + pActB γ L u = 1 := by
    unfold pDblB pActB
    rw [← add_div, ← hbel_eq, div_self (ne_of_gt hbel_pos)]
  refine ⟨hpD_pos, hpD_le1, hsum1, ?_, ?_⟩
  · intro huA
    have hact := (mem_Act3_iff_b32.1 huA).2
    have hb_pos : 0 < pbActWeight L γ (perronZ γ L) u := by
      unfold pbActWeight; simp only [hact, ↓reduceIte]
      have hz0 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL huA (r := 0) (by norm_num))
      have hz1 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL huA (r := 1) (by norm_num))
      have hz2 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL huA (r := 2) (by norm_num))
      have hgm : 0 < geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
          (perronZ γ L (oddLift3 L u 2)) := by unfold geomMean3; positivity
      exact mul_pos (by positivity) hgm
    have hpA : 0 < pActB γ L u := div_pos hb_pos hbel_pos
    exact ⟨hpA, by linarith⟩
  · intro hinact
    have hb0 : pbActWeight L γ (perronZ γ L) u = 0 := by unfold pbActWeight; simp only [hinact, ↓reduceIte]
    have hpA0 : pActB γ L u = 0 := by unfold pActB; rw [hb0, zero_div]
    exact ⟨hpA0, by linarith⟩

private lemma orbProdB_lt_one_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < (∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] u)) ∧
    (∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] u)) < 1 := by
  set P := 2 * 3 ^ (L - 1)
  have hpos : 0 < ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] u) :=
    Finset.prod_pos fun r _ => (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).1
  obtain ⟨t, ht3, htA⟩ := dbl3_hits_Act3_b32 hL hu
  have htP : t < P := by
    have : 3 ≤ 3 ^ (L - 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ht_lt1 : pDblB γ L ((dbl3 L)^[t] u) < 1 :=
    ((pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu t)).2.2.2.1 htA).2
  have hsplit := Finset.mul_prod_erase (Finset.range P) (fun r => pDblB γ L ((dbl3 L)^[r] u))
    (Finset.mem_range.2 htP)
  have hrest_le : ∏ r ∈ (Finset.range P).erase t, pDblB γ L ((dbl3 L)^[r] u) ≤ 1 := by
    have hgen : ∀ s : Finset ℕ,
        (∀ r ∈ s, 0 ≤ pDblB γ L ((dbl3 L)^[r] u) ∧ pDblB γ L ((dbl3 L)^[r] u) ≤ 1) →
        ∏ r ∈ s, pDblB γ L ((dbl3 L)^[r] u) ≤ 1 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s' ha ih =>
        intro h; rw [Finset.prod_insert ha]
        have h1 := h a (Finset.mem_insert_self a s')
        have h2 := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
        have h3 : 0 ≤ ∏ r ∈ s', pDblB γ L ((dbl3 L)^[r] u) :=
          Finset.prod_nonneg fun r hr => (h r (Finset.mem_insert_of_mem hr)).1
        nlinarith
    exact hgen _ fun r _ =>
      ⟨le_of_lt (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).1,
       (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).2.1⟩
  have hrest_pos : 0 < ∏ r ∈ (Finset.range P).erase t, pDblB γ L ((dbl3 L)^[r] u) :=
    Finset.prod_pos fun r _ => (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).1
  refine ⟨hpos, ?_⟩
  rw [← hsplit]
  nlinarith

private lemma fullMZKer_explicit_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u w : ℕ}
    (hu : u ∈ U3 L) (hw : w ∈ U3 L) :
    let P := 2 * 3 ^ (L - 1)
    let orbT : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblT γ L ((dbl3 L)^[r] u)
    fullMZKer γ L u w =
      (1 / (1 - orbT P)) * ∑ t ∈ Finset.range P,
        if (dbl3 L)^[t] u = parentAct3 L w then
          orbT t * (pActT γ L ((dbl3 L)^[t] u) *
            (perronZ γ L w / (3 * perronZ γ (L - 1) (oddBase3 L ((dbl3 L)^[t] u)))))
        else 0 := by
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  set orbT : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblT γ L ((dbl3 L)^[r] u)
  have horb_eq : ∀ n : ℕ, orbT n = p0 ^ n * perronZ γ L ((dbl3 L)^[n] u) / perronZ γ L u :=
    fun n => prod_pDblT_telescoping_b32 (by omega) γ hu n
  have horbP : orbT P = p0 ^ P := by
    rw [horb_eq P, dbl3_iterate_period_b32 (by omega) hu,
      mul_div_cancel_right₀ _ (ne_of_gt (perronZ_pos_b32 (by omega) γ hu))]
  unfold fullMZKer fullMZ fullR0
  dsimp only
  change (1 / (1 - p0 ^ P) *
      ∑ t ∈ Finset.range P, p0 ^ t * fullA γ L (fun w_1 => perronZ γ L w_1 * (if w_1 = w then (1 : ℝ) else 0)) ((dbl3 L)^[t] u)) /
      perronZ γ L u =
    (1 / (1 - orbT P)) * ∑ t ∈ Finset.range P,
      if (dbl3 L)^[t] u = parentAct3 L w then
        orbT t * (pActT γ L ((dbl3 L)^[t] u) *
          (perronZ γ L w / (3 * perronZ γ (L - 1) (oddBase3 L ((dbl3 L)^[t] u)))))
      else 0
  rw [horbP, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  set xt := (dbl3 L)^[t] u
  have hxt_U : xt ∈ U3 L := dbl3_iterate_mem_U3_b32 (by omega) hu t
  by_cases hpa : xt = parentAct3 L w
  · have hxtA : xt ∈ Act3 L := by rw [hpa]; exact parentAct3_mem_Act3_b32 hL hw
    have hact9 := (mem_Act3_iff_b32.1 hxtA).2
    -- `w` matches exactly ONE of `oddLift3 L xt 0, 1, 2`!
    have hwm : w % 3 ^ (L - 1) ∈ U3 (L - 1) := by
      rw [mem_U3_iff_b32]
      refine ⟨Nat.mod_lt _ (pow_three_pos_b32 _), ?_⟩
      have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b32 (by omega)⟩
      rw [Nat.mod_mod_of_dvd w h3d]
      exact (mem_U3_iff_b32.1 hw).2
    have hob : oddBase3 L xt = w % 3 ^ (L - 1) := by
      rw [hpa, ← parentAct3_mod_eq_b32 hL, oddBase3_parentAct3_b32 hL hwm]
    have hq : w / 3 ^ (L - 1) < 3 := by
      have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b32 (by omega)
      have hwlt := (mem_U3_iff_b32.1 hw).1
      have h1 : 3 ^ (L - 1) * (w / 3 ^ (L - 1)) ≤ w := Nat.mul_div_le w _
      nlinarith
    have hdecomp : w = oddLift3 L xt (w / 3 ^ (L - 1)) := by
      unfold oddLift3; rw [hob]; have := Nat.div_add_mod w (3 ^ (L - 1)); linarith
    have hpos3 := pow_three_pos_b32 (L - 1)
    have h01 : oddLift3 L xt 0 ≠ oddLift3 L xt 1 := by unfold oddLift3; omega
    have h02 : oddLift3 L xt 0 ≠ oddLift3 L xt 2 := by unfold oddLift3; omega
    have h12 : oddLift3 L xt 1 ≠ oddLift3 L xt 2 := by unfold oddLift3; omega
    have hsum_ind : (perronZ γ L (oddLift3 L xt 0) * (if oddLift3 L xt 0 = w then (1 : ℝ) else 0) +
        perronZ γ L (oddLift3 L xt 1) * (if oddLift3 L xt 1 = w then (1 : ℝ) else 0) +
        perronZ γ L (oddLift3 L xt 2) * (if oddLift3 L xt 2 = w then (1 : ℝ) else 0)) = perronZ γ L w := by
      generalize w / 3 ^ (L - 1) = q at hq hdecomp
      have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · subst hdecomp; simp [h01.symm, h02.symm]
      · subst hdecomp; simp [h01, h12.symm]
      · subst hdecomp; simp [h02, h12]
    split_ifs
    unfold fullA
    change (p0 ^ t * (if xt % 9 = 2 ∨ xt % 9 = 8 then
        (1 - (2 : ℝ) ^ (-γ) / h3 γ) *
          (perronZ γ L (oddLift3 L xt 0) * (if oddLift3 L xt 0 = w then (1 : ℝ) else 0) +
           perronZ γ L (oddLift3 L xt 1) * (if oddLift3 L xt 1 = w then (1 : ℝ) else 0) +
           perronZ γ L (oddLift3 L xt 2) * (if oddLift3 L xt 2 = w then (1 : ℝ) else 0))
      else 0)) / perronZ γ L u =
      orbT t * (pActT γ L xt * (perronZ γ L w / (3 * perronZ γ (L - 1) (oddBase3 L xt))))
    simp only [hact9, ↓reduceIte]
    rw [hsum_ind, horb_eq t]
    have hpA : pActT γ L xt = (3 * (1 - p0)) * perronZ γ (L - 1) (oddBase3 L xt) / perronZ γ L xt := by
      unfold pActT; simp only [hact9, ↓reduceIte]
      have ham : arithMean3 (perronZ γ L (oddLift3 L xt 0)) (perronZ γ L (oddLift3 L xt 1))
          (perronZ γ L (oddLift3 L xt 2)) = perronZ γ (L - 1) (oddBase3 L xt) := by
        unfold arithMean3; rw [perronZ_sum_oddLift3_b32 hL γ hxtA]; ring
      rw [ham, one_sub_p0_eq_b32]
      have hh := ne_of_gt (h3_pos_b32 γ)
      have hzxt := ne_of_gt (perronZ_pos_b32 (by omega) γ hxt_U)
      field_simp [hh, hzxt]
    rw [hpA]
    have hzxt := ne_of_gt (perronZ_pos_b32 (by omega) γ hxt_U)
    have hzu := ne_of_gt (perronZ_pos_b32 (by omega) γ hu)
    have hzob := ne_of_gt (perronZ_pos_b32 (by omega) γ (oddBase3_mem_U3_b32 hL hxtA))
    field_simp [hzxt, hzu, hzob]
    change p0 ^ t * (1 - p0) * perronZ γ L w * perronZ γ L xt =
      p0 ^ t * perronZ γ L w * perronZ γ L xt * (1 - p0)
    ring
  · simp only [hpa, ↓reduceIte]
    unfold fullA
    split_ifs with hact9
    · have hxtA : xt ∈ Act3 L := mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hxt_U).1, hact9⟩
      have hne : ∀ r < 3, oddLift3 L xt r ≠ w := fun r hr heq => by
        have := parentAct3_oddLift3_b32 hL hxtA hr
        rw [heq] at this; exact hpa this.symm
      simp [hne 0 (by norm_num), hne 1 (by norm_num), hne 2 (by norm_num)]
    · simp

private lemma fullMBKer_props_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    (∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 ≤ fullMBKer γ L u w) ∧
    (∀ u ∈ U3 L, ∑ w ∈ U3 L, fullMBKer γ L u w = 1) ∧
    (∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 < fullMZKer γ L u w ↔ 0 < fullMBKer γ L u w) ∧
    (∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 < markovPow (U3 L) (fullMBKer γ L) L u w) := by
  have hnn : ∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 ≤ fullMBKer γ L u w := by
    intro u hu w _
    unfold fullMBKer
    have hden_pos : 0 < 1 - ∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] u) :=
      sub_pos.2 (orbProdB_lt_one_b32 hL γ hu).2
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
    split_ifs
    · have hm := dbl3_iterate_mem_U3_b32 (by omega) hu t
      have hprod_pos : 0 < ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u) :=
        Finset.prod_pos fun r _ => (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).1
      have hpA_nn : 0 ≤ pActB γ L ((dbl3 L)^[t] u) := by
        linarith [(pDblB_bounds_b32 hL γ hm).2.1, (pDblB_bounds_b32 hL γ hm).2.2.1]
      exact mul_nonneg (le_of_lt hprod_pos) (by linarith)
    · exact le_rfl
  have hrow : ∀ u ∈ U3 L, ∑ w ∈ U3 L, fullMBKer γ L u w = 1 := by
    intro u hu
    set P := 2 * 3 ^ (L - 1)
    set orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
    have hden_pos : 0 < 1 - orbB P := sub_pos.2 (orbProdB_lt_one_b32 hL γ hu).2
    unfold fullMBKer
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.range P,
        ∑ w ∈ U3 L, (if (dbl3 L)^[t] u = parentAct3 L w then orbB t * (pActB γ L ((dbl3 L)^[t] u) / 3) else 0) =
          orbB t - orbB (t + 1) := by
      intro t _
      set xt := (dbl3 L)^[t] u
      have hxtU : xt ∈ U3 L := dbl3_iterate_mem_U3_b32 (by omega) hu t
      rw [sum_U3_by_parentAct3_b32 hL]
      have hterm : ∀ v ∈ Act3 L,
          ((if xt = parentAct3 L (oddLift3 L v 0) then orbB t * (pActB γ L xt / 3) else 0) +
           (if xt = parentAct3 L (oddLift3 L v 1) then orbB t * (pActB γ L xt / 3) else 0) +
           (if xt = parentAct3 L (oddLift3 L v 2) then orbB t * (pActB γ L xt / 3) else 0)) =
          if xt = v then orbB t * pActB γ L xt else 0 := by
        intro v hv
        rw [parentAct3_oddLift3_b32 hL hv (by norm_num),
          parentAct3_oddLift3_b32 hL hv (by norm_num),
          parentAct3_oddLift3_b32 hL hv (by norm_num)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      by_cases hact : xt ∈ Act3 L
      · rw [Finset.sum_eq_single xt]
        · simp only [↓reduceIte]
          have h1 : pActB γ L xt = 1 - pDblB γ L xt := by linarith [(pDblB_bounds_b32 hL γ hxtU).2.2.1]
          rw [h1]; unfold orbB; rw [Finset.prod_range_succ]; ring
        · intro v _ hvx; simp [Ne.symm hvx]
        · intro hna; exact absurd hact hna
      · have hzero : ∑ v ∈ Act3 L, (if xt = v then orbB t * pActB γ L xt else 0) = 0 :=
          Finset.sum_eq_zero fun v hv => by
            have hne : xt ≠ v := fun h => hact (by rwa [h])
            simp [hne]
        rw [hzero]
        have hinact : ¬ (xt % 9 = 2 ∨ xt % 9 = 8) := fun h =>
          hact (mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hxtU).1, h⟩)
        have hd1 := ((pDblB_bounds_b32 hL γ hxtU).2.2.2.2 hinact).2
        unfold orbB; rw [Finset.prod_range_succ, hd1]; ring
    rw [Finset.sum_congr rfl hinner]
    have htele : ∀ n : ℕ, ∑ t ∈ Finset.range n, (orbB t - orbB (t + 1)) = 1 - orbB n := by
      intro n; induction n with
      | zero => simp [orbB]
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele P, one_div_mul_cancel (ne_of_gt hden_pos)]
  have hsupp : ∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 < fullMZKer γ L u w ↔ 0 < fullMBKer γ L u w := by
    intro u hu w hw
    set P := 2 * 3 ^ (L - 1)
    set orbT : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblT γ L ((dbl3 L)^[r] u)
    set orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
    have horbT_P : orbT P = ((2 : ℝ) ^ (-γ) / h3 γ) ^ P := by
      have h := prod_pDblT_telescoping_b32 (by omega) γ hu P
      rw [dbl3_iterate_period_b32 (by omega) hu,
        mul_div_cancel_right₀ _ (ne_of_gt (perronZ_pos_b32 (by omega) γ hu))] at h
      exact h
    have hdenT : 0 < 1 - orbT P := by
      rw [horbT_P]
      exact sub_pos.2 (pow_lt_one₀ (le_of_lt (p0_pos_b32 γ)) (p0_lt_one_b32 γ) (by positivity))
    have hdenB : 0 < 1 - orbB P := sub_pos.2 (orbProdB_lt_one_b32 hL γ hu).2
    have hpaA : parentAct3 L w ∈ Act3 L := parentAct3_mem_Act3_b32 hL hw
    have hposT_term : ∀ t < P, (dbl3 L)^[t] u = parentAct3 L w →
        0 < orbT t * (pActT γ L ((dbl3 L)^[t] u) *
          (perronZ γ L w / (3 * perronZ γ (L - 1) (oddBase3 L ((dbl3 L)^[t] u))))) := by
      intro t _ hteq
      have h1 : 0 < orbT t := Finset.prod_pos fun r _ => pDblT_pos_b32 (by omega) γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)
      have hxtA : (dbl3 L)^[t] u ∈ Act3 L := by rwa [hteq]
      have hpAT : 0 < pActT γ L ((dbl3 L)^[t] u) := by
        unfold pActT; simp only [(mem_Act3_iff_b32.1 hxtA).2, ↓reduceIte]
        have hz0 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxtA (r := 0) (by norm_num))
        have hz1 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxtA (r := 1) (by norm_num))
        have hz2 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxtA (r := 2) (by norm_num))
        have ham : 0 < arithMean3 (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 0))
            (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 1)) (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 2)) := by
          unfold arithMean3; positivity
        exact div_pos (mul_pos (by positivity) ham)
          (mul_pos (h3_pos_b32 γ) (perronZ_pos_b32 (by omega) γ (dbl3_iterate_mem_U3_b32 (by omega) hu t)))
      exact mul_pos h1 (mul_pos hpAT (div_pos (perronZ_pos_b32 (by omega) γ hw)
        (mul_pos (by norm_num) (perronZ_pos_b32 (by omega) γ (oddBase3_mem_U3_b32 hL hxtA)))))
    have hposB_term : ∀ t < P, (dbl3 L)^[t] u = parentAct3 L w →
        0 < orbB t * (pActB γ L ((dbl3 L)^[t] u) / 3) := by
      intro t _ hteq
      have h1 : 0 < orbB t := Finset.prod_pos fun r _ => (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).1
      have hxtA : (dbl3 L)^[t] u ∈ Act3 L := by rwa [hteq]
      have hpAB : 0 < pActB γ L ((dbl3 L)^[t] u) :=
        ((pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu t)).2.2.2.1 hxtA).1
      exact mul_pos h1 (by linarith)
    have hiff_ex : (0 < fullMZKer γ L u w ↔ ∃ t < P, (dbl3 L)^[t] u = parentAct3 L w) ∧
        (0 < fullMBKer γ L u w ↔ ∃ t < P, (dbl3 L)^[t] u = parentAct3 L w) := by
      constructor
      · rw [fullMZKer_explicit_b32 hL γ hu hw]
        constructor
        · intro hpos
          by_contra hnone
          have hz : ∑ t ∈ Finset.range P,
              (if (dbl3 L)^[t] u = parentAct3 L w then
                orbT t * (pActT γ L ((dbl3 L)^[t] u) *
                  (perronZ γ L w / (3 * perronZ γ (L - 1) (oddBase3 L ((dbl3 L)^[t] u)))))
              else 0) = 0 := Finset.sum_eq_zero fun t ht => by
            have hne : (dbl3 L)^[t] u ≠ parentAct3 L w := fun h => hnone ⟨t, Finset.mem_range.1 ht, h⟩
            simp [hne]
          rw [hz, mul_zero] at hpos; exact lt_irrefl _ hpos
        · rintro ⟨t, ht, hteq⟩
          refine mul_pos (by positivity) ?_
          have hle := Finset.single_le_sum
            (f := fun r => if (dbl3 L)^[r] u = parentAct3 L w then
              orbT r * (pActT γ L ((dbl3 L)^[r] u) *
                (perronZ γ L w / (3 * perronZ γ (L - 1) (oddBase3 L ((dbl3 L)^[r] u)))))
              else 0)
            (fun r hr => by
              split_ifs with h
              · exact le_of_lt (hposT_term r (Finset.mem_range.1 hr) h)
              · exact le_rfl)
            (Finset.mem_range.2 ht)
          simp only [hteq, ↓reduceIte] at hle
          have hpt := hposT_term t ht hteq
          simp only [hteq] at hpt
          exact lt_of_lt_of_le hpt hle
      · unfold fullMBKer
        dsimp only
        constructor
        · intro hpos
          by_contra hnone
          have hz : ∑ t ∈ Finset.range P,
              (if (dbl3 L)^[t] u = parentAct3 L w then orbB t * (pActB γ L ((dbl3 L)^[t] u) / 3) else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => by
              have hne : (dbl3 L)^[t] u ≠ parentAct3 L w := fun h => hnone ⟨t, Finset.mem_range.1 ht, h⟩
              simp [hne]
          rw [hz, mul_zero] at hpos; exact lt_irrefl _ hpos
        · rintro ⟨t, ht, hteq⟩
          refine mul_pos (by positivity) ?_
          have hle := Finset.single_le_sum
            (f := fun r => if (dbl3 L)^[r] u = parentAct3 L w then orbB r * (pActB γ L ((dbl3 L)^[r] u) / 3) else 0)
            (fun r hr => by
              split_ifs with h
              · exact le_of_lt (hposB_term r (Finset.mem_range.1 hr) h)
              · exact le_rfl)
            (Finset.mem_range.2 ht)
          simp only [hteq, ↓reduceIte] at hle
          have hpb := hposB_term t ht hteq
          simp only [hteq] at hpb
          exact lt_of_lt_of_le hpb hle
    exact hiff_ex.1.trans hiff_ex.2.symm
  have hpow_pos : ∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 < markovPow (U3 L) (fullMBKer γ L) L u w := by
    have hsupp_pow : ∀ m : ℕ, ∀ u ∈ U3 L, ∀ w ∈ U3 L,
        0 < markovPow (U3 L) (fullMZKer γ L) m u w → 0 < markovPow (U3 L) (fullMBKer γ L) m u w := by
      intro m
      induction m with
      | zero => intro u _ w _ h; simpa [markovPow] using h
      | succ k ih =>
        intro u hu w hw hpos
        simp only [markovPow] at hpos ⊢
        have hex : ∃ x ∈ U3 L, 0 < markovPow (U3 L) (fullMZKer γ L) k u x * fullMZKer γ L x w := by
          by_contra hnone
          have hle : ∀ x ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) k u x * fullMZKer γ L x w ≤ 0 :=
            fun x hx => le_of_not_gt fun h => hnone ⟨x, hx, h⟩
          linarith [Finset.sum_nonpos hle]
        obtain ⟨x, hx, hxpos⟩ := hex
        have hMZ_nn : ∀ n : ℕ, ∀ a ∈ U3 L, ∀ b ∈ U3 L, 0 ≤ markovPow (U3 L) (fullMZKer γ L) n a b := by
          intro n; induction n with
          | zero => intro a _ b _; simp only [markovPow]; split_ifs <;> norm_num
          | succ r ihr =>
            intro a ha b hb; simp only [markovPow]
            exact Finset.sum_nonneg fun c hc => mul_nonneg (ihr a ha c hc) (fullMZKer_nonneg_b32 hL γ hc)
        have hMB_nn : ∀ n : ℕ, ∀ a ∈ U3 L, ∀ b ∈ U3 L, 0 ≤ markovPow (U3 L) (fullMBKer γ L) n a b := by
          intro n; induction n with
          | zero => intro a _ b _; simp only [markovPow]; split_ifs <;> norm_num
          | succ r ihr =>
            intro a ha b hb; simp only [markovPow]
            exact Finset.sum_nonneg fun c hc => mul_nonneg (ihr a ha c hc) (hnn c hc b hb)
        have h1 : 0 < markovPow (U3 L) (fullMZKer γ L) k u x := by
          rcases lt_or_eq_of_le (hMZ_nn k u hu x hx) with h | h
          · exact h
          · rw [← h, zero_mul] at hxpos; exact absurd hxpos (lt_irrefl _)
        have h2 : 0 < fullMZKer γ L x w := by
          rcases lt_or_eq_of_le (fullMZKer_nonneg_b32 hL γ hx) with h | h
          · exact h
          · rw [← h, mul_zero] at hxpos; exact absurd hxpos (lt_irrefl _)
        have hterm := mul_pos (ih u hu x hx h1) ((hsupp x hx w hw).1 h2)
        have hle := Finset.single_le_sum (f := fun c => markovPow (U3 L) (fullMBKer γ L) k u c * fullMBKer γ L c w)
          (fun c hc => mul_nonneg (hMB_nn k u hu c hc) (hnn c hc w hw)) hx
        exact lt_of_lt_of_le hterm hle
    intro u hu w hw
    have hrank := (exact_cylinder_intertwining_triangular_wavelet_annihilation_and_rank_one_perfect_sampler.2.2.2
      L γ (fun _ => 0) hL).2.1 u hu w hw
    exact hsupp_pow L u hu w hw (by rw [hrank]; exact piZ_pos_b32 (by omega) γ hw)
  exact ⟨hnn, hrow, hsupp, hpow_pos⟩

private lemma fullMZKer_fullMBKer_one_step_KL_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ)
    {u : ℕ} (hu : u ∈ U3 L) :
    finKL (U3 L) (fullMZKer γ L u) (fullMBKer γ L u) ≤ klPathFull γ L u := by
  set P := 2 * 3 ^ (L - 1)
  have hP_pos : 0 < P := by positivity
  set orbT : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblT γ L ((dbl3 L)^[r] u)
  set orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
  have horbT_eq : ∀ n : ℕ, orbT n = ((2 : ℝ) ^ (-γ) / h3 γ) ^ n * perronZ γ L ((dbl3 L)^[n] u) / perronZ γ L u :=
    fun n => prod_pDblT_telescoping_b32 (by omega) γ hu n
  have horbT_P : orbT P = ((2 : ℝ) ^ (-γ) / h3 γ) ^ P := by
    rw [horbT_eq P, dbl3_iterate_period_b32 (by omega) hu,
      mul_div_cancel_right₀ _ (ne_of_gt (perronZ_pos_b32 (by omega) γ hu))]
  have hAT_pos : 0 < orbT P := by rw [horbT_P]; exact pow_pos (p0_pos_b32 γ) P
  have hAT_lt1 : orbT P < 1 := by
    rw [horbT_P]; exact pow_lt_one₀ (le_of_lt (p0_pos_b32 γ)) (p0_lt_one_b32 γ) (ne_of_gt hP_pos)
  have hAB_pos : 0 < orbB P := (orbProdB_lt_one_b32 hL γ hu).1
  have hAB_lt1 : orbB P < 1 := (orbProdB_lt_one_b32 hL γ hu).2
  have hdenT : 0 < 1 - orbT P := sub_pos.2 hAT_lt1
  have hdenB : 0 < 1 - orbB P := sub_pos.2 hAB_lt1
  let qT : ℕ → ℕ → ℝ := fun w t =>
    if (dbl3 L)^[t] u = parentAct3 L w then
      (1 / (1 - orbT P)) * (orbT t * (pActT γ L ((dbl3 L)^[t] u) *
        (perronZ γ L w / (3 * perronZ γ (L - 1) (oddBase3 L ((dbl3 L)^[t] u))))))
    else 0
  let qB : ℕ → ℕ → ℝ := fun w t =>
    if (dbl3 L)^[t] u = parentAct3 L w then
      (1 / (1 - orbB P)) * (orbB t * (pActB γ L ((dbl3 L)^[t] u) / 3))
    else 0
  have hsum_qT : ∀ w ∈ U3 L, ∑ t ∈ Finset.range P, qT w t = fullMZKer γ L u w := by
    intro w hw; rw [fullMZKer_explicit_b32 hL γ hu hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by dsimp only [qT]; split_ifs <;> ring
  have hsum_qB : ∀ w ∈ U3 L, ∑ t ∈ Finset.range P, qB w t = fullMBKer γ L u w := by
    intro w _; unfold fullMBKer; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by dsimp only [qB]; split_ifs <;> ring
  -- Apply Stage 634 Log-Sum Inequality on `Finset.range P` for each `w ∈ U3 L`!
  have hPne : (Finset.range P).Nonempty := ⟨0, Finset.mem_range.2 hP_pos⟩
  have hlogsum := (universal_finite_state_pinsker_kl_data_processing_dobrushin_and_jensen_kl_overlap
    (Finset.range P) hPne).1
  have hpt_kl : ∀ w ∈ U3 L,
      (if fullMZKer γ L u w = 0 then 0 else fullMZKer γ L u w * Real.log (fullMZKer γ L u w / fullMBKer γ L u w)) ≤
      ∑ t ∈ Finset.range P, if qT w t = 0 then 0 else qT w t * Real.log (qT w t / qB w t) := by
    intro w hw
    have hqT_nn : ∀ t ∈ Finset.range P, 0 ≤ qT w t := fun t _ => by
      dsimp only [qT]; split_ifs with hteq
      · have hxtA : (dbl3 L)^[t] u ∈ Act3 L := by rw [hteq]; exact parentAct3_mem_Act3_b32 hL hw
        have h1 : 0 < orbT t := Finset.prod_pos fun r _ => pDblT_pos_b32 (by omega) γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)
        have hpAT : 0 ≤ pActT γ L ((dbl3 L)^[t] u) := by
          unfold pActT; simp only [(mem_Act3_iff_b32.1 hxtA).2, ↓reduceIte]
          have hz0 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxtA (r := 0) (by norm_num))
          have hz1 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxtA (r := 1) (by norm_num))
          have hz2 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hxtA (r := 2) (by norm_num))
          have ham : 0 ≤ arithMean3 (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 0))
              (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 1)) (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 2)) := by
            unfold arithMean3; positivity
          exact div_nonneg (mul_nonneg (by positivity) ham)
            (mul_nonneg (le_of_lt (h3_pos_b32 γ)) (le_of_lt (perronZ_pos_b32 (by omega) γ (dbl3_iterate_mem_U3_b32 (by omega) hu t))))
        have hzw := le_of_lt (perronZ_pos_b32 (by omega) γ hw)
        have hzob := le_of_lt (perronZ_pos_b32 (by omega) γ (oddBase3_mem_U3_b32 hL hxtA))
        exact mul_nonneg (by positivity) (mul_nonneg (le_of_lt h1) (mul_nonneg hpAT (div_nonneg hzw (by linarith))))
      · exact le_rfl
    have hqB_nn : ∀ t ∈ Finset.range P, 0 ≤ qB w t := fun t _ => by
      dsimp only [qB]; split_ifs with hteq
      · have hxtU := dbl3_iterate_mem_U3_b32 (by omega) hu t
        have h1 : 0 < orbB t := Finset.prod_pos fun r _ => (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).1
        have hpAB : 0 ≤ pActB γ L ((dbl3 L)^[t] u) := by
          linarith [(pDblB_bounds_b32 hL γ hxtU).2.1, (pDblB_bounds_b32 hL γ hxtU).2.2.1]
        exact mul_nonneg (by positivity) (mul_nonneg (le_of_lt h1) (by linarith))
      · exact le_rfl
    have hq_supp : ∀ t ∈ Finset.range P, 0 < qT w t → 0 < qB w t := fun t _ hpos => by
      dsimp only [qT, qB] at hpos ⊢
      split_ifs with hteq
      · have hxtU := dbl3_iterate_mem_U3_b32 (by omega) hu t
        have hxtA : (dbl3 L)^[t] u ∈ Act3 L := by rw [hteq]; exact parentAct3_mem_Act3_b32 hL hw
        have h1 : 0 < orbB t := Finset.prod_pos fun r _ => (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).1
        have hpAB := ((pDblB_bounds_b32 hL γ hxtU).2.2.2.1 hxtA).1
        exact mul_pos (by positivity) (mul_pos h1 (by linarith))
      · simp only [hteq, ↓reduceIte] at hpos; exact absurd hpos (lt_irrefl _)
    split_ifs with hz
    · have hall0 : ∀ t ∈ Finset.range P, qT w t = 0 := by
        intro t ht
        have hsum0 : ∑ r ∈ Finset.range P, qT w r = 0 := by rw [hsum_qT w hw, hz]
        exact (Finset.sum_eq_zero_iff_of_nonneg hqT_nn).1 hsum0 t ht
      have h0 : ∑ t ∈ Finset.range P, (if qT w t = 0 then 0 else qT w t * Real.log (qT w t / qB w t)) = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [hall0 t ht]
      rw [h0]
    · have hpos_sum : 0 < ∑ t ∈ Finset.range P, qT w t := by
        rw [hsum_qT w hw]
        exact lt_of_le_of_ne (fullMZKer_nonneg_b32 hL γ hu) (Ne.symm hz)
      have hls := (hlogsum (qT w) (qB w) hqT_nn hqB_nn hq_supp).1 hpos_sum
      rw [hsum_qT w hw, hsum_qB w hw] at hls
      exact hls.2
  have hsum_kl := Finset.sum_le_sum hpt_kl
  rw [Finset.sum_comm] at hsum_kl
  -- Evaluate the inner sum over `w ∈ U3 L` for each `t ∈ Finset.range P`!
  have hinner_t : ∀ t ∈ Finset.range P,
      ∑ w ∈ U3 L, (if qT w t = 0 then 0 else qT w t * Real.log (qT w t / qB w t)) =
        (1 / (1 - orbT P)) *
          ((orbT t - orbT (t + 1)) * Real.log ((1 - orbB P) / (1 - orbT P)) +
           (orbT t - orbT (t + 1)) * Real.log (orbT t / orbB t) +
           orbT t * (klStepTB γ L ((dbl3 L)^[t] u) -
             pDblT γ L ((dbl3 L)^[t] u) * Real.log (pDblT γ L ((dbl3 L)^[t] u) / pDblB γ L ((dbl3 L)^[t] u)))) := by
    intro t _
    set xt := (dbl3 L)^[t] u
    have hxtU : xt ∈ U3 L := dbl3_iterate_mem_U3_b32 (by omega) hu t
    rw [sum_U3_by_parentAct3_b32 hL]
    by_cases hact : xt ∈ Act3 L
    · have hact9 := (mem_Act3_iff_b32.1 hact).2
      rw [Finset.sum_eq_single xt]
      · have hchild : ∀ r < 3,
            (if qT (oddLift3 L xt r) t = 0 then 0
             else qT (oddLift3 L xt r) t * Real.log (qT (oddLift3 L xt r) t / qB (oddLift3 L xt r) t)) =
            (1 / (1 - orbT P)) * (orbT t * (pActT γ L xt *
              (perronZ γ L (oddLift3 L xt r) / (3 * perronZ γ (L - 1) (oddBase3 L xt))))) *
              (Real.log ((1 - orbB P) / (1 - orbT P)) + Real.log (orbT t / orbB t) +
                Real.log ((pActT γ L xt * (perronZ γ L (oddLift3 L xt r) / (3 * perronZ γ (L - 1) (oddBase3 L xt)))) /
                  (pActB γ L xt / 3))) := by
          intro r hr
          have hpa_r := parentAct3_oddLift3_b32 hL hact hr
          have hqT_r : qT (oddLift3 L xt r) t =
              (1 / (1 - orbT P)) * (orbT t * (pActT γ L xt *
                (perronZ γ L (oddLift3 L xt r) / (3 * perronZ γ (L - 1) (oddBase3 L xt))))) := by
            dsimp only [qT]; rw [hpa_r]
            change (if xt = xt then _ else 0) = _
            simp only [↓reduceIte]; rfl
          have hqB_r : qB (oddLift3 L xt r) t =
              (1 / (1 - orbB P)) * (orbB t * (pActB γ L xt / 3)) := by
            dsimp only [qB]; rw [hpa_r]
            change (if xt = xt then _ else 0) = _
            simp only [↓reduceIte]; rfl
          have horbT_pos : 0 < orbT t := Finset.prod_pos fun k _ => pDblT_pos_b32 (by omega) γ (dbl3_iterate_mem_U3_b32 (by omega) hu k)
          have horbB_pos : 0 < orbB t := Finset.prod_pos fun k _ => (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu k)).1
          have hpAT_pos : 0 < pActT γ L xt := by
            unfold pActT; simp only [hact9, ↓reduceIte]
            have hz0 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hact (r := 0) (by norm_num))
            have hz1 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hact (r := 1) (by norm_num))
            have hz2 := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hact (r := 2) (by norm_num))
            have ham : 0 < arithMean3 (perronZ γ L (oddLift3 L xt 0)) (perronZ γ L (oddLift3 L xt 1))
                (perronZ γ L (oddLift3 L xt 2)) := by unfold arithMean3; positivity
            exact div_pos (mul_pos (by positivity) ham) (mul_pos (h3_pos_b32 γ) (perronZ_pos_b32 (by omega) γ hxtU))
          have hpAB_pos : 0 < pActB γ L xt := ((pDblB_bounds_b32 hL γ hxtU).2.2.2.1 hact).1
          have hzr_pos := perronZ_pos_b32 (by omega) γ (oddLift3_mem_U3_b32 hL hact hr)
          have hzob_pos := perronZ_pos_b32 (by omega) γ (oddBase3_mem_U3_b32 hL hact)
          have hqT_pos : 0 < qT (oddLift3 L xt r) t := by
            rw [hqT_r]; exact mul_pos (by positivity) (mul_pos horbT_pos (mul_pos hpAT_pos (div_pos hzr_pos (by linarith))))
          simp only [ne_of_gt hqT_pos, ↓reduceIte]
          rw [hqT_r, hqB_r]
          congr 1
          have hrat : ((1 / (1 - orbT P)) * (orbT t * (pActT γ L xt *
                (perronZ γ L (oddLift3 L xt r) / (3 * perronZ γ (L - 1) (oddBase3 L xt)))))) /
              ((1 / (1 - orbB P)) * (orbB t * (pActB γ L xt / 3))) =
              ((1 - orbB P) / (1 - orbT P)) * (orbT t / orbB t) *
                ((pActT γ L xt * (perronZ γ L (oddLift3 L xt r) / (3 * perronZ γ (L - 1) (oddBase3 L xt)))) /
                  (pActB γ L xt / 3)) := by
            field_simp [ne_of_gt hdenT, ne_of_gt hdenB, ne_of_gt horbB_pos, ne_of_gt hpAB_pos, ne_of_gt hzob_pos]
          rw [hrat, Real.log_mul (ne_of_gt (mul_pos (div_pos hdenB hdenT) (div_pos horbT_pos horbB_pos)))
            (ne_of_gt (div_pos (mul_pos hpAT_pos (div_pos hzr_pos (by linarith))) (by linarith))),
            Real.log_mul (ne_of_gt (div_pos hdenB hdenT)) (ne_of_gt (div_pos horbT_pos horbB_pos))]
        rw [hchild 0 (by norm_num), hchild 1 (by norm_num), hchild 2 (by norm_num)]
        have ham : arithMean3 (perronZ γ L (oddLift3 L xt 0)) (perronZ γ L (oddLift3 L xt 1))
            (perronZ γ L (oddLift3 L xt 2)) = perronZ γ (L - 1) (oddBase3 L xt) := by
          unfold arithMean3; rw [perronZ_sum_oddLift3_b32 hL γ hact]; ring
        have hsum_w : perronZ γ L (oddLift3 L xt 0) / (3 * perronZ γ (L - 1) (oddBase3 L xt)) +
            perronZ γ L (oddLift3 L xt 1) / (3 * perronZ γ (L - 1) (oddBase3 L xt)) +
            perronZ γ L (oddLift3 L xt 2) / (3 * perronZ γ (L - 1) (oddBase3 L xt)) = 1 := by
          have h1 := perronZ_sum_oddLift3_b32 hL γ hact
          have hzob := ne_of_gt (perronZ_pos_b32 (by omega) γ (oddBase3_mem_U3_b32 hL hact))
          field_simp [hzob]; linarith
        have horb_diff : orbT t - orbT (t + 1) = orbT t * pActT γ L xt := by
          unfold orbT; rw [Finset.prod_range_succ]
          have hpa : pActT γ L xt = 1 - pDblT γ L xt := by linarith [pDblT_add_pActT_b32 hL γ hxtU]
          rw [hpa]
          change (∏ r ∈ Finset.range t, pDblT γ L ((dbl3 L)^[r] u)) -
              (∏ r ∈ Finset.range t, pDblT γ L ((dbl3 L)^[r] u)) * pDblT γ L xt =
            (∏ r ∈ Finset.range t, pDblT γ L ((dbl3 L)^[r] u)) * (1 - pDblT γ L xt)
          ring
        have hkl_act : klStepTB γ L xt - pDblT γ L xt * Real.log (pDblT γ L xt / pDblB γ L xt) =
            pActT γ L xt * (
              (perronZ γ L (oddLift3 L xt 0) / (3 * perronZ γ (L - 1) (oddBase3 L xt))) *
                Real.log ((pActT γ L xt * (perronZ γ L (oddLift3 L xt 0) / (3 * perronZ γ (L - 1) (oddBase3 L xt)))) /
                  (pActB γ L xt / 3)) +
              (perronZ γ L (oddLift3 L xt 1) / (3 * perronZ γ (L - 1) (oddBase3 L xt))) *
                Real.log ((pActT γ L xt * (perronZ γ L (oddLift3 L xt 1) / (3 * perronZ γ (L - 1) (oddBase3 L xt)))) /
                  (pActB γ L xt / 3)) +
              (perronZ γ L (oddLift3 L xt 2) / (3 * perronZ γ (L - 1) (oddBase3 L xt))) *
                Real.log ((pActT γ L xt * (perronZ γ L (oddLift3 L xt 2) / (3 * perronZ γ (L - 1) (oddBase3 L xt)))) /
                  (pActB γ L xt / 3))) := by
          unfold klStepTB; simp only [hact9, ↓reduceIte, ham]; ring
        rw [horb_diff, hkl_act]
        set w0 := perronZ γ L (oddLift3 L xt 0) / (3 * perronZ γ (L - 1) (oddBase3 L xt))
        set w1 := perronZ γ L (oddLift3 L xt 1) / (3 * perronZ γ (L - 1) (oddBase3 L xt))
        set w2 := perronZ γ L (oddLift3 L xt 2) / (3 * perronZ γ (L - 1) (oddBase3 L xt))
        have hlin : (w0 + w1 + w2) * (Real.log ((1 - orbB P) / (1 - orbT P)) + Real.log (orbT t / orbB t)) =
            Real.log ((1 - orbB P) / (1 - orbT P)) + Real.log (orbT t / orbB t) := by
          rw [hsum_w, one_mul]
        linear_combination (1 / (1 - orbT P)) * orbT t * pActT γ L xt * hlin
      · intro v hv hvx
        have hq0 : ∀ r < 3, qT (oddLift3 L v r) t = 0 := fun r hr => by
          dsimp only [qT]; rw [parentAct3_oddLift3_b32 hL hv hr]
          change (if xt = v then _ else 0) = 0
          split_ifs with h
          · exact absurd h.symm hvx
          · rfl
        simp [hq0 0 (by norm_num), hq0 1 (by norm_num), hq0 2 (by norm_num)]
      · intro hna; exact absurd hact hna
    · have hinact : ¬ (xt % 9 = 2 ∨ xt % 9 = 8) := fun h =>
        hact (mem_Act3_iff_b32.2 ⟨(mem_U3_iff_b32.1 hxtU).1, h⟩)
      have hlhs : ∑ v ∈ Act3 L,
          ((if qT (oddLift3 L v 0) t = 0 then 0 else qT (oddLift3 L v 0) t * Real.log (qT (oddLift3 L v 0) t / qB (oddLift3 L v 0) t)) +
           (if qT (oddLift3 L v 1) t = 0 then 0 else qT (oddLift3 L v 1) t * Real.log (qT (oddLift3 L v 1) t / qB (oddLift3 L v 1) t)) +
           (if qT (oddLift3 L v 2) t = 0 then 0 else qT (oddLift3 L v 2) t * Real.log (qT (oddLift3 L v 2) t / qB (oddLift3 L v 2) t))) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvx : xt ≠ v := fun h => hact (by rwa [h])
        have hq0 : ∀ r < 3, qT (oddLift3 L v r) t = 0 := fun r hr => by
          dsimp only [qT]; rw [parentAct3_oddLift3_b32 hL hv hr]
          change (if xt = v then _ else 0) = 0
          split_ifs with h
          · exact absurd h hvx
          · rfl
        simp [hq0 0 (by norm_num), hq0 1 (by norm_num), hq0 2 (by norm_num)]
      rw [hlhs]
      have hpAT0 : pActT γ L xt = 0 := by unfold pActT; simp only [hinact, ↓reduceIte]
      have hpDT1 : pDblT γ L xt = 1 := by linarith [pDblT_add_pActT_b32 hL γ hxtU]
      have hpDB1 : pDblB γ L xt = 1 := ((pDblB_bounds_b32 hL γ hxtU).2.2.2.2 hinact).2
      have horb_eq : orbT t - orbT (t + 1) = 0 := by
        unfold orbT; rw [Finset.prod_range_succ, hpDT1]; ring
      rw [horb_eq, klStepTB_inact_zero_b32 hL γ hxtU hinact, hpDT1, hpDB1]
      simp
  rw [Finset.sum_congr rfl hinner_t] at hsum_kl
  -- Swap sums on `∑_{t < P} (orbT t - orbT (t + 1)) * log (orbT t / orbB t)` and cancel binary KL!
  have hlog_orb : ∀ t : ℕ, Real.log (orbT t / orbB t) =
      ∑ r ∈ Finset.range t, Real.log (pDblT γ L ((dbl3 L)^[r] u) / pDblB γ L ((dbl3 L)^[r] u)) := by
    intro t
    induction t with
    | zero => simp [orbT, orbB]
    | succ k ih =>
      unfold orbT orbB at ih ⊢
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ, ← ih]
      have h1 : 0 < ∏ r ∈ Finset.range k, pDblT γ L ((dbl3 L)^[r] u) :=
        Finset.prod_pos fun r _ => pDblT_pos_b32 (by omega) γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)
      have h2 : 0 < ∏ r ∈ Finset.range k, pDblB γ L ((dbl3 L)^[r] u) :=
        Finset.prod_pos fun r _ => (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).1
      have h3 := pDblT_pos_b32 (by omega) γ (dbl3_iterate_mem_U3_b32 (by omega) hu k)
      have h4 := (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu k)).1
      rw [mul_div_mul_comm, Real.log_mul (ne_of_gt (div_pos h1 h2)) (ne_of_gt (div_pos h3 h4))]
  have hswap : ∑ t ∈ Finset.range P, (orbT t - orbT (t + 1)) * Real.log (orbT t / orbB t) =
      (∑ r ∈ Finset.range P, orbT r * pDblT γ L ((dbl3 L)^[r] u) *
          Real.log (pDblT γ L ((dbl3 L)^[r] u) / pDblB γ L ((dbl3 L)^[r] u))) -
        orbT P * Real.log (orbT P / orbB P) := by
    have h1 : ∑ t ∈ Finset.range P, (orbT t - orbT (t + 1)) * Real.log (orbT t / orbB t) =
        ∑ t ∈ Finset.range P, ∑ r ∈ Finset.range P,
          if r < t then (orbT t - orbT (t + 1)) * Real.log (pDblT γ L ((dbl3 L)^[r] u) / pDblB γ L ((dbl3 L)^[r] u))
          else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hlog_orb t, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
    rw [h1, Finset.sum_comm]
    have h2 : ∀ r ∈ Finset.range P,
        ∑ t ∈ Finset.range P,
          (if r < t then (orbT t - orbT (t + 1)) * Real.log (pDblT γ L ((dbl3 L)^[r] u) / pDblB γ L ((dbl3 L)^[r] u))
           else 0) =
        (orbT (r + 1) - orbT P) * Real.log (pDblT γ L ((dbl3 L)^[r] u) / pDblB γ L ((dbl3 L)^[r] u)) := by
      intro r hr
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1
      have hfilt : (Finset.range P).filter (fun t => r < t) = Finset.Ico (r + 1) P := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
      have htele_ico : ∀ a b : ℕ, a ≤ b → ∑ t ∈ Finset.Ico a b, (orbT t - orbT (t + 1)) = orbT a - orbT b := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => simp
        | succ s ih =>
          have hsp : Finset.Ico a (a + (s + 1)) = insert (a + s) (Finset.Ico a (a + s)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hadd : a + (s + 1) = a + s + 1 := by omega
          rw [hsp, Finset.sum_insert (by simp), ih (by omega), hadd]; ring
      exact htele_ico (r + 1) P (by have := Finset.mem_range.1 hr; omega)
    rw [Finset.sum_congr rfl h2]
    have h3 : ∀ r ∈ Finset.range P,
        (orbT (r + 1) - orbT P) * Real.log (pDblT γ L ((dbl3 L)^[r] u) / pDblB γ L ((dbl3 L)^[r] u)) =
        orbT r * pDblT γ L ((dbl3 L)^[r] u) * Real.log (pDblT γ L ((dbl3 L)^[r] u) / pDblB γ L ((dbl3 L)^[r] u)) -
          orbT P * Real.log (pDblT γ L ((dbl3 L)^[r] u) / pDblB γ L ((dbl3 L)^[r] u)) := by
      intro r _; unfold orbT; rw [Finset.prod_range_succ]; ring
    rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hlog_orb P]
  have htele_one : ∑ t ∈ Finset.range P, (orbT t - orbT (t + 1)) = 1 - orbT P := by
    have h : ∀ n : ℕ, ∑ t ∈ Finset.range n, (orbT t - orbT (t + 1)) = 1 - orbT n := by
      intro n; induction n with
      | zero => simp [orbT]
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    exact h P
  have hkl_path_eq : (1 / (1 - orbT P)) * ∑ t ∈ Finset.range P, orbT t * klStepTB γ L ((dbl3 L)^[t] u) =
      klPathFull γ L u := by
    unfold klPathFull
    dsimp only
    change (1 / (1 - orbT P)) * ∑ t ∈ Finset.range P, orbT t * klStepTB γ L ((dbl3 L)^[t] u) =
      (1 / ((1 - ((2 : ℝ) ^ (-γ) / h3 γ) ^ P) * perronZ γ L u)) *
        ∑ t ∈ Finset.range P, ((2 : ℝ) ^ (-γ) / h3 γ) ^ t * perronZ γ L ((dbl3 L)^[t] u) * klStepTB γ L ((dbl3 L)^[t] u)
    rw [horbT_P]
    have hterm : ∀ t ∈ Finset.range P, orbT t * klStepTB γ L ((dbl3 L)^[t] u) =
        (((2 : ℝ) ^ (-γ) / h3 γ) ^ t * perronZ γ L ((dbl3 L)^[t] u) * klStepTB γ L ((dbl3 L)^[t] u)) /
          perronZ γ L u := fun t _ => by rw [horbT_eq t]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, one_div, one_div, mul_inv, div_eq_mul_inv]
    ring
  -- Binary KL nonnegativity: `(1 - A_T) log((1 - A_B)/(1 - A_T)) - A_T log(A_T/A_B) ≤ 0`!
  have hbin_le : (1 - orbT P) * Real.log ((1 - orbB P) / (1 - orbT P)) -
      orbT P * Real.log (orbT P / orbB P) ≤ 0 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hdenB hdenT)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hAB_pos hAT_pos)
    rw [Real.log_div (ne_of_gt hAB_pos) (ne_of_gt hAT_pos)] at h2
    have h2' : -Real.log (orbT P / orbB P) ≤ orbB P / orbT P - 1 := by
      rw [Real.log_div (ne_of_gt hAT_pos) (ne_of_gt hAB_pos)]; linarith
    have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hdenT)
    have hm2 := mul_le_mul_of_nonneg_left h2' (le_of_lt hAT_pos)
    have hc1 : (1 - orbT P) * ((1 - orbB P) / (1 - orbT P) - 1) = orbT P - orbB P := by
      field_simp [ne_of_gt hdenT]; ring
    have hc2 : orbT P * (orbB P / orbT P - 1) = orbB P - orbT P := by
      field_simp [ne_of_gt hAT_pos]
    linarith
  -- Combine!
  have hrhs_simpl : ∑ t ∈ Finset.range P,
      (1 / (1 - orbT P)) *
        ((orbT t - orbT (t + 1)) * Real.log ((1 - orbB P) / (1 - orbT P)) +
         (orbT t - orbT (t + 1)) * Real.log (orbT t / orbB t) +
         orbT t * (klStepTB γ L ((dbl3 L)^[t] u) -
           pDblT γ L ((dbl3 L)^[t] u) * Real.log (pDblT γ L ((dbl3 L)^[t] u) / pDblB γ L ((dbl3 L)^[t] u)))) =
      klPathFull γ L u +
        (1 / (1 - orbT P)) * ((1 - orbT P) * Real.log ((1 - orbB P) / (1 - orbT P)) -
          orbT P * Real.log (orbT P / orbB P)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      htele_one, hswap]
    have hsplit_kl : ∑ t ∈ Finset.range P,
        orbT t * (klStepTB γ L ((dbl3 L)^[t] u) -
          pDblT γ L ((dbl3 L)^[t] u) * Real.log (pDblT γ L ((dbl3 L)^[t] u) / pDblB γ L ((dbl3 L)^[t] u))) =
        (∑ t ∈ Finset.range P, orbT t * klStepTB γ L ((dbl3 L)^[t] u)) -
        (∑ t ∈ Finset.range P, orbT t * pDblT γ L ((dbl3 L)^[t] u) *
          Real.log (pDblT γ L ((dbl3 L)^[t] u) / pDblB γ L ((dbl3 L)^[t] u))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit_kl, ← hkl_path_eq]
    ring
  unfold finKL
  rw [hrhs_simpl] at hsum_kl
  have hnonpos : (1 / (1 - orbT P)) * ((1 - orbT P) * Real.log ((1 - orbB P) / (1 - orbT P)) -
      orbT P * Real.log (orbT P / orbB P)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hbin_le
  linarith

private lemma half3_iterate_dbl3_iterate_b32 {L : ℕ} (hL : 1 ≤ L) {v : ℕ} (hv : v ∈ U3 L) (k : ℕ) :
    (half3 L)^[k] ((dbl3 L)^[k] v) = v := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      half3_dbl3_b32 (mem_U3_iff_b32.1 (dbl3_iterate_mem_U3_b32 hL hv m)).1, ih]

private lemma piTildeB_stat_and_tv_b32 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ)
    {πB : ℕ → ℝ} (hnn : ∀ u ∈ U3 L, 0 ≤ πB u) (hsum : ∑ u ∈ U3 L, πB u = 1)
    (hstat : ∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) :
    let ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
    let piHatB := fun u => (πB u * pActB γ L u) / ZB
    let piTildeB := fun w => (πB (parentAct3 L w) * (pActB γ L (parentAct3 L w) / 3)) / ZB
    0 < ZB ∧
    (∀ w ∈ U3 L, 0 ≤ piTildeB w) ∧
    (∑ w ∈ U3 L, piTildeB w = 1) ∧
    (∀ w ∈ U3 L, markovPush (U3 L) (fullMBKer γ L) piTildeB w = piTildeB w) ∧
    finTV (Act3 L) (piHatZ γ L) piHatB ≤ finTV (U3 L) (piZ γ L) piTildeB := by
  dsimp only
  set ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
  set piHatB : ℕ → ℝ := fun u => (πB u * pActB γ L u) / ZB
  set piTildeB : ℕ → ℝ := fun w => (πB (parentAct3 L w) * (pActB γ L (parentAct3 L w) / 3)) / ZB
  -- Step 1: `0 < ZB` (if `ZB = 0`, then `πB = 0` on `Act3 L`, hence by `pbKernelTrans`, `πB (dbl3^k u) = πB u` on inactive states and `πB = 0` everywhere, contradicting `∑ πB = 1`!).
  have hZB_pos : 0 < ZB := by
    have hZB_nn : 0 ≤ ZB := Finset.sum_nonneg fun u hu =>
      mul_nonneg (hnn u (Finset.mem_filter.1 hu).1)
        (le_of_lt ((pDblB_bounds_b32 hL γ (Finset.mem_filter.1 hu).1).2.2.2.1 hu).1)
    rcases lt_or_eq_of_le hZB_nn with hpos | hzero
    · exact hpos
    · exfalso
      have hact0 : ∀ u ∈ Act3 L, πB u = 0 := by
        intro u hu
        have hterm0 : πB u * pActB γ L u = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
            mul_nonneg (hnn v (Finset.mem_filter.1 hv).1)
              (le_of_lt ((pDblB_bounds_b32 hL γ (Finset.mem_filter.1 hv).1).2.2.2.1 hv).1)).1 hzero.symm u hu
        exact (mul_eq_zero.1 hterm0).resolve_right
          (ne_of_gt ((pDblB_bounds_b32 hL γ (Finset.mem_filter.1 hu).1).2.2.2.1 hu).1)
      -- Then `pbKernelTrans γ L πB v = πB (half3 L v) * pDblB (half3 L v)` for ALL `v ∈ U3 L`!
      have hstep : ∀ v ∈ U3 L, πB (dbl3 L v) = πB v * pDblB γ L v := by
        intro v hv
        have hs := hstat (dbl3 L v) (mem_U3_dbl3_b32 (by omega) hv)
        unfold pbKernelTrans at hs
        rw [half3_dbl3_b32 (mem_U3_iff_b32.1 hv).1,
          hact0 _ (parentAct3_mem_Act3_b32 hL (mem_U3_dbl3_b32 (by omega) hv)), zero_mul, add_zero] at hs
        exact hs.symm
      have hall0 : ∀ u ∈ U3 L, πB u = 0 := by
        intro u hu
        obtain ⟨t, _, htA⟩ := dbl3_hits_Act3_b32 hL hu
        have hprod : ∀ k : ℕ, πB ((dbl3 L)^[k] u) =
            πB u * ∏ r ∈ Finset.range k, pDblB γ L ((dbl3 L)^[r] u) := by
          intro k; induction k with
          | zero => simp
          | succ m ih =>
            rw [Function.iterate_succ_apply', hstep _ (dbl3_iterate_mem_U3_b32 (by omega) hu m),
              ih, Finset.prod_range_succ]; ring
        have h1 := hprod t
        rw [hact0 _ htA] at h1
        have hpp : 0 < ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u) :=
          Finset.prod_pos fun r _ => (pDblB_bounds_b32 hL γ (dbl3_iterate_mem_U3_b32 (by omega) hu r)).1
        exact (mul_eq_zero.1 h1.symm).resolve_right (ne_of_gt hpp)
      have h0 : ∑ u ∈ U3 L, πB u = 0 := Finset.sum_eq_zero hall0
      linarith
  have hpiT_nn : ∀ w ∈ U3 L, 0 ≤ piTildeB w := fun w hw => by
    have hpaA := parentAct3_mem_Act3_b32 hL hw
    exact div_nonneg (mul_nonneg (hnn _ (Finset.mem_filter.1 hpaA).1)
      (by linarith [((pDblB_bounds_b32 hL γ (Finset.mem_filter.1 hpaA).1).2.2.2.1 hpaA).1])) (le_of_lt hZB_pos)
  have hpiT_sum : ∑ w ∈ U3 L, piTildeB w = 1 := by
    rw [sum_U3_by_parentAct3_b32 hL]
    have h1 : ∀ u ∈ Act3 L, piTildeB (oddLift3 L u 0) + piTildeB (oddLift3 L u 1) + piTildeB (oddLift3 L u 2) =
        (πB u * pActB γ L u) / ZB := by
      intro u hu
      dsimp only [piTildeB]
      rw [parentAct3_oddLift3_b32 hL hu (by norm_num),
        parentAct3_oddLift3_b32 hL hu (by norm_num),
        parentAct3_oddLift3_b32 hL hu (by norm_num)]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, div_self (ne_of_gt hZB_pos)]
  -- Step 2: Stationarity of `piTildeB` under `fullMBKer γ L`!
  have hpiT_stat : ∀ w ∈ U3 L, markovPush (U3 L) (fullMBKer γ L) piTildeB w = piTildeB w := by
    intro w hw
    set P := 2 * 3 ^ (L - 1)
    set x0 := parentAct3 L w
    have hx0U : x0 ∈ U3 L := (Finset.mem_filter.1 (parentAct3_mem_Act3_b32 hL hw)).1
    -- For ANY `u ∈ U3 L`, `orbB(u, P)` is invariant under `dbl3 L`!
    have horb_inv : ∀ v ∈ U3 L,
        (∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] (dbl3 L v))) =
        (∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] v)) := by
      intro v hv
      have h1 : ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] (dbl3 L v)) =
          ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r + 1] v) :=
        Finset.prod_congr rfl fun r _ => by rw [Function.iterate_succ_apply]
      rw [h1]
      have hmul1 : pDblB γ L v * ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r + 1] v) =
          ∏ r ∈ Finset.range (P + 1), pDblB γ L ((dbl3 L)^[r] v) := by
        rw [Finset.prod_range_succ', Function.iterate_zero_apply, mul_comm]
      have hmul2 : (∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] v)) * pDblB γ L v =
          ∏ r ∈ Finset.range (P + 1), pDblB γ L ((dbl3 L)^[r] v) := by
        rw [Finset.prod_range_succ, dbl3_iterate_period_b32 (by omega) hv]
      have hpv : pDblB γ L v ≠ 0 := ne_of_gt (pDblB_bounds_b32 hL γ hv).1
      exact mul_left_cancel₀ hpv (by linarith)
    have horb_inv_iter : ∀ n : ℕ, ∀ v ∈ U3 L,
        (∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] ((dbl3 L)^[n] v))) =
        (∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] v)) := by
      intro n; induction n with
      | zero => intro v _; rfl
      | succ k ih =>
        intro v hv
        rw [Function.iterate_succ_apply', horb_inv _ (dbl3_iterate_mem_U3_b32 (by omega) hv k), ih v hv]
    -- Compute `∑ u ∈ U3 L, (ZB * piTildeB u) * ((1 / (1 - orbB(u, P))) * ∑_{t < P} if dbl3^t u = x0 then orbB(u, t) else 0) = πB x0`!
    have hresol : ∑ u ∈ U3 L, piTildeB u *
          ((1 / (1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] u))) *
            ∑ t ∈ Finset.range P,
              if (dbl3 L)^[t] u = x0 then ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u) else 0) =
        πB x0 / ZB := by
      have hpush_in : ∀ u ∈ U3 L,
          piTildeB u * ((1 / (1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] u))) *
            ∑ t ∈ Finset.range P,
              if (dbl3 L)^[t] u = x0 then ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u) else 0) =
          ∑ t ∈ Finset.range P,
            if (dbl3 L)^[t] u = x0 then
              piTildeB u * ((1 / (1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] x0))) *
                ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u))
            else 0 := by
        intro u hu
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with hteq
        · rw [← hteq, horb_inv_iter t u hu]
        · ring
      rw [Finset.sum_congr rfl hpush_in, Finset.sum_comm]
      have hinner_t : ∀ t ∈ Finset.range P,
          ∑ u ∈ U3 L, (if (dbl3 L)^[t] u = x0 then
              piTildeB u * ((1 / (1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] x0))) *
                ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u))
            else 0) =
          (1 / (1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] x0))) *
            (piTildeB ((half3 L)^[t] x0) *
              ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] ((half3 L)^[t] x0))) := by
        intro t _
        set ut := (half3 L)^[t] x0
        have hutU : ut ∈ U3 L := half3_iterate_mem_U3_b32 (by omega) hx0U t
        rw [Finset.sum_eq_single ut]
        · rw [dbl3_iterate_half3_iterate_b32 (by omega) hx0U t]; simp only [↓reduceIte]; ring
        · intro u hu hne
          have hneq : (dbl3 L)^[t] u ≠ x0 := by
            intro heq
            apply hne
            exact (half3_iterate_dbl3_iterate_b32 (by omega) hu t).symm.trans (congrArg ((half3 L)^[t]) heq)
          simp [hneq]
        · intro hnu; exact absurd hutU hnu
      rw [Finset.sum_congr rfl hinner_t, ← Finset.mul_sum]
      -- Telescope `∑_{t < P} piTildeB ((half3 L)^[t] x0) * prod_t = (1 - orbB(x0, P)) * (πB x0 / ZB)`!
      have htele : ∀ n : ℕ,
          ∑ t ∈ Finset.range n,
            (piTildeB ((half3 L)^[t] x0) *
              ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] ((half3 L)^[t] x0))) =
          (πB x0 - πB ((half3 L)^[n] x0) *
            ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] ((half3 L)^[n] x0))) / ZB := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          set um := (half3 L)^[m] x0
          have humU : um ∈ U3 L := half3_iterate_mem_U3_b32 (by omega) hx0U m
          have hst := hstat um humU
          unfold pbKernelTrans at hst
          have hpiT_um : piTildeB um = (πB um - πB (half3 L um) * pDblB γ L (half3 L um)) / ZB := by
            dsimp only [piTildeB]
            rw [show πB (parentAct3 L um) * (pActB γ L (parentAct3 L um) / 3) =
              πB um - πB (half3 L um) * pDblB γ L (half3 L um) by linarith]
          have hprod_ms : ∏ r ∈ Finset.range (m + 1), pDblB γ L ((dbl3 L)^[r] ((half3 L)^[m + 1] x0)) =
              pDblB γ L (half3 L um) * ∏ r ∈ Finset.range m, pDblB γ L ((dbl3 L)^[r] um) := by
            rw [Finset.prod_range_succ', mul_comm]
            have h0 : (dbl3 L)^[0] ((half3 L)^[m + 1] x0) = half3 L um := by
              rw [Function.iterate_zero_apply, Function.iterate_succ_apply']
            rw [h0]; congr 1
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
              dbl3_half3_b32 (mem_U3_iff_b32.1 humU).1]
          have hms : (half3 L)^[m + 1] x0 = half3 L um := Function.iterate_succ_apply' _ _ _
          rw [hpiT_um, hprod_ms, hms]
          ring
      rw [htele P]
      have hper_half : (half3 L)^[P] x0 = x0 := by
        have h1 := dbl3_iterate_period_b32 (by omega) hx0U
        have h2 := congrArg ((half3 L)^[P]) h1
        rw [half3_iterate_dbl3_iterate_b32 (by omega) hx0U P] at h2
        exact h2.symm
      rw [hper_half]
      have hden_ne : 1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] x0) ≠ 0 :=
        ne_of_gt (sub_pos.2 (orbProdB_lt_one_b32 hL γ hx0U).2)
      field_simp [hden_ne, ne_of_gt hZB_pos]
    unfold markovPush fullMBKer
    dsimp only
    have hfactor : ∀ u ∈ U3 L,
        piTildeB u * ((1 / (1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] u))) *
          ∑ t ∈ Finset.range P,
            if (dbl3 L)^[t] u = x0 then
              (∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u)) * (pActB γ L ((dbl3 L)^[t] u) / 3)
            else 0) =
        (piTildeB u * ((1 / (1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] u))) *
          ∑ t ∈ Finset.range P,
            if (dbl3 L)^[t] u = x0 then ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u) else 0)) *
          (pActB γ L x0 / 3) := by
      intro u _
      have h1 : ∀ t ∈ Finset.range P,
          (if (dbl3 L)^[t] u = x0 then
            (∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u)) * (pActB γ L ((dbl3 L)^[t] u) / 3)
           else 0) =
          (if (dbl3 L)^[t] u = x0 then ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u) else 0) *
            (pActB γ L x0 / 3) := fun t _ => by
        split_ifs with h
        · rw [h]
        · simp
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, hresol]
    dsimp only [piTildeB]; ring
  -- Step 3: Fiber contraction `finTV (Act3 L) (piHatZ γ L) piHatB ≤ finTV (U3 L) (piZ γ L) piTildeB`!
  have htv_le : finTV (Act3 L) (piHatZ γ L) piHatB ≤ finTV (U3 L) (piZ γ L) piTildeB := by
    unfold finTV
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [sum_U3_by_parentAct3_b32 hL]
    refine Finset.sum_le_sum fun u hu => ?_
    have hZ : piZ γ L (oddLift3 L u 0) + piZ γ L (oddLift3 L u 1) + piZ γ L (oddLift3 L u 2) =
        piHatZ γ L u := by
      unfold piZ piHatZ
      rw [← add_div, ← add_div, perronZ_sum_oddLift3_b32 hL γ hu]
    have hB : piTildeB (oddLift3 L u 0) + piTildeB (oddLift3 L u 1) + piTildeB (oddLift3 L u 2) =
        piHatB u := by
      dsimp only [piTildeB, piHatB]
      rw [parentAct3_oddLift3_b32 hL hu (by norm_num),
        parentAct3_oddLift3_b32 hL hu (by norm_num),
        parentAct3_oddLift3_b32 hL hu (by norm_num)]
      ring
    have hdiff : piHatZ γ L u - piHatB u =
        (piZ γ L (oddLift3 L u 0) - piTildeB (oddLift3 L u 0)) +
        (piZ γ L (oddLift3 L u 1) - piTildeB (oddLift3 L u 1)) +
        (piZ γ L (oddLift3 L u 2) - piTildeB (oddLift3 L u 2)) := by linarith
    rw [hdiff]
    have h1 := abs_add_le ((piZ γ L (oddLift3 L u 0) - piTildeB (oddLift3 L u 0)) +
      (piZ γ L (oddLift3 L u 1) - piTildeB (oddLift3 L u 1)))
      (piZ γ L (oddLift3 L u 2) - piTildeB (oddLift3 L u 2))
    have h2 := abs_add_le (piZ γ L (oddLift3 L u 0) - piTildeB (oddLift3 L u 0))
      (piZ γ L (oddLift3 L u 1) - piTildeB (oddLift3 L u 1))
    linarith
  exact ⟨hZB_pos, hpiT_nn, hpiT_sum, hpiT_stat, htv_le⟩

private lemma dyadic_harmonic_sum_ge_b32 (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero =>
    simp only [zero_add]
    have h1 : Finset.Icc (2 : ℕ) (2 ^ 1) = ({2} : Finset ℕ) := by decide
    rw [h1, Finset.sum_singleton]; norm_num
  | succ r ih =>
    have hsplit : Finset.Icc (2 : ℕ) (2 ^ (r + 2)) =
        Finset.Icc (2 : ℕ) (2 ^ (r + 1)) ∪ Finset.Icc (2 ^ (r + 1) + 1) (2 ^ (r + 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]
      have h1 : 2 ≤ 2 ^ (r + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (r + 1) ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdisj : Disjoint (Finset.Icc (2 : ℕ) (2 ^ (r + 1))) (Finset.Icc (2 ^ (r + 1) + 1) (2 ^ (r + 2))) :=
      Finset.disjoint_left.2 fun k hk1 hk2 => by
        simp only [Finset.mem_Icc] at hk1 hk2; omega
    simp only [show r + 1 + 1 = r + 2 by omega]
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Icc (2 ^ (r + 1) + 1 : ℕ) (2 ^ (r + 2)), (1 : ℝ) / (k : ℝ) := by
      have hterm : ∀ k ∈ Finset.Icc (2 ^ (r + 1) + 1 : ℕ) (2 ^ (r + 2)),
          (1 : ℝ) / ((2 ^ (r + 2) : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
        intro k hk
        have hk' := Finset.mem_Icc.1 hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le (Nat.succ_pos (2 ^ (r + 1))) hk'.1)
        exact one_div_le_one_div_of_le hk_pos (by exact_mod_cast hk'.2)
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
      have hcard : 2 ^ (r + 2) + 1 - (2 ^ (r + 1) + 1) = 2 ^ (r + 1) := by
        have h2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ]; ring
        omega
      rw [hcard] at h1
      have hval : ((2 ^ (r + 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (r + 2) : ℕ) : ℝ)) = 1 / 2 := by
        have h2 : ((2 ^ (r + 2) : ℕ) : ℝ) = 2 * ((2 ^ (r + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show 2 ^ (r + 2) = 2 * 2 ^ (r + 1) by rw [pow_succ]; ring)
        rw [h2]
        have hpos : ((2 ^ (r + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      linarith
    push_cast
    linarith

private lemma bounded_shannonH_implies_inf_L_fwdKL_b32 {γ CH : ℝ}
    (hH : ∀ L : ℕ, 2 ≤ L → shannonH γ L ≤ CH) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) * fwdKL γ L < ε := by
  intro ε hε
  by_contra hnone
  have hall : ∀ L : ℕ, 2 ≤ L → ε ≤ (L : ℝ) * fwdKL γ L := fun L hL =>
    le_of_not_gt fun h => hnone ⟨L, hL, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (max CH 0) / ε)
  have hsum_le : ∑ k ∈ Finset.Icc 2 (2 ^ (m + 1)), fwdKL γ k ≤ CH := by
    have htele : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.Icc 2 n, fwdKL γ k = shannonH γ n - shannonH γ 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => omega
        | succ s =>
          cases s with
          | zero =>
            have h1 : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
            rw [h1, Finset.sum_singleton]
            exact (exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge.2.1 2 γ (by omega)).2.1
          | succ t =>
            have hsplit : Finset.Icc 2 (t + 3) = insert (t + 3) (Finset.Icc 2 (t + 2)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
            have hf := (exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge.2.1
              (t + 3) γ (by omega)).2.1
            simp only [show t + 3 - 1 = t + 2 by omega] at hf
            linarith
    have h2pow : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [htele _ h2pow]
    linarith [hH _ h2pow, shannonH_one_nonneg_b32 γ]
  have hsum_ge : ε * ((m : ℝ) / 2) ≤ ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ (m + 1)), fwdKL γ k := by
    have h1 : ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ (m + 1)), ε * ((1 : ℝ) / (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ (m + 1)), fwdKL γ k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Icc.1 hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hge := hall k hk'.1
      rw [mul_one_div, div_le_iff₀ hk_pos]
      linarith
    rw [← Finset.mul_sum] at h1
    exact le_trans (mul_le_mul_of_nonneg_left (dyadic_harmonic_sum_ge_b32 m) (le_of_lt hε)) h1
  have hstrict : max CH 0 < ε * ((m : ℝ) / 2) := by
    have h1 : 2 * max CH 0 < ε * (m : ℝ) := by
      have := (div_lt_iff₀ hε).1 hm; linarith
    linarith
  linarith [le_max_left CH 0]

/-- **`§4` (`[MC3]` + `[MD3]` + `[ME3]` + `[MF3]` — Exact Stationary Path-KL, `Δ_0^{(z)}(kl_path) = 0`,
Unconditional `kl_path ≤ log (11 / 2)` Ceiling, `10`-Line Unconditional Log-Sum Proof of
`S_max(L) ≤ (L / p) D_L(γ) + (9 / 2) (H(z_L) - H(z_1))`, Bretagnolle–Huber Overlap on `M_{B, L}^L`,
& PURE-ENTROPY `H(z_L) = O(1)` Zero-Table Global Descent Knockout Bridge!)**:
1. Exact stationary path-KL identity `E = (1 / p) E_{π_z}[klStepTB] ≤ (9 / 2) fwdKL γ L`,
   exact vanishing `cylProjZ γ L 1 (klPathFull γ L) u = E`, `waveletZ γ L 0 (klPathFull γ L) u = 0`,
   `((fullMZ γ L)^[L - 1] (klPathFull γ L - E)) u = 0`, AND UNCONDITIONAL pointwise Harnack ceiling
   `0 ≤ klPathFull γ L u ≤ Real.log (11 / 2)`.
2. **`[MF3]` Exact `1`-Line Cylinder Log-Sum Monotonicity & Global Cylinder Bounds**:
   - `cylFwdKL γ L 1 w = fwdKL γ L` (`∀ L ≥ 2, w ∈ U3 1`),
   - `cylFwdKL γ L m w ≤ pDblT γ m w * cylFwdKL γ L m (dbl3 m w) + pActT γ m w * cylFwdKL γ (L - 1) (m - 1) (oddBase3 m w)`
     (`∀ L ≥ 3, 2 ≤ m < L, w ∈ U3 m`),
   - `cylFwdKL γ L m w ≤ fwdKL γ (L - m + 1)` (`∀ L ≥ 2, 1 ≤ m < L, w ∈ U3 m`),
   - `0 ≤ cylProjZ γ L m (klPathFull γ L) u ≤ (9 / 2) * fwdKL γ (L - m + 2)` (`∀ L ≥ 2, 2 ≤ m ≤ L, γ ≤ 1`).
3. **Complete Zero-Lyapunov `S_max` Wavelet Escape Chain + Unconditional `[MF3]` Entropy Bound**:
   `sPathFull γ L u ≤ L * E + ∑_{j < L-1} ‖M_z^j (kl_p - E)‖_∞ ≤ L * E + ∑_{m=2}^L ‖P_m - E‖_∞ ≤ L * E + ∑_{k=1}^{L-1} k ‖Δ_{L-k}‖_∞`,
   AND UNCONDITIONALLY:
   `sPathFull γ L u ≤ (L / p) E_{π_z}[klStepTB] + (9 / 2) (shannonH γ L - shannonH γ 1) ≤ (9 / 2) (L * fwdKL γ L + shannonH γ L)`.
4. **Full-Space `M_{B, L}^L` KL Data-Processing, Sharp Bretagnolle–Huber Overlap, & UNCONDITIONAL Entropy-Only `⟨π_B, d_B⟩` Bound**:
   - `finKL (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u) ≤ sPathFull γ L u`,
   - `Real.exp (-sPathFull γ L u) ≤ 1 - (finTV (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u)) ^ 2`,
   - `(1 / 2 : ℝ) * Real.exp (-sPathFull γ L u) ≤ 1 - finTV (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u)`,
   - For ANY stationary `πB` of `pbKernelTrans γ L` (`0 ≤ γ ≤ 1`):
     `dobrushinTV (U3 L) (markovPow (U3 L) (fullMBKer γ L) L) ≤ 1 - Real.exp (-(9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)))`,
     `∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤ 5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) + (3 / 8) * Real.sqrt ((L : ℝ) * fwdKL γ L) * Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1))`!
5. **PURE-ENTROPY ZERO-TABLE GLOBAL DESCENT KNOCKOUT (`∀ γ ∈ [0, 1)`)**:
   Bounded Shannon entropy `∃ CH, ∀ L ≥ 2, shannonH γ L ≤ CH` ALONE (ZERO `S_max`, ZERO `L * fwdKL → 0`,
   ZERO Foster–Lyapunov, ZERO `L^2`/`L^∞`, ZERO finite tables!) + stationary `πB` & Poisson potential `φ`
   for `P_B` unconditionally forces Stage 618's exponential `L^q` blowup `kappaQ k q p → +∞`! -/
theorem zero_lyapunov_Smax_wavelet_bounds_bretagnolle_huber_overlap_and_entropy_knockout_bridge :
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L → γ ≤ 1 →
      let p : ℝ := 1 - (2 : ℝ) ^ (-γ) / h3 γ
      let E : ℝ := ∑ w ∈ U3 L, piZ γ L w * klPathFull γ L w
      E = (1 / p) * (∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w) ∧
      E ≤ (9 / 2 : ℝ) * fwdKL γ L ∧
      (∀ u ∈ U3 L, cylProjZ γ L 1 (klPathFull γ L) u = E) ∧
      (∀ u ∈ U3 L, waveletZ γ L 0 (klPathFull γ L) u = 0) ∧
      (∀ u ∈ U3 L, ((fullMZ γ L)^[L - 1] (fun w => klPathFull γ L w - E)) u = 0) ∧
      (∀ u ∈ U3 L, 0 ≤ klPathFull γ L u ∧ klPathFull γ L u ≤ Real.log (11 / 2))) ∧
    ((∀ (L : ℕ) (γ : ℝ) (w : ℕ), 2 ≤ L → w ∈ U3 1 → cylFwdKL γ L 1 w = fwdKL γ L) ∧
      (∀ (L m : ℕ) (γ : ℝ) (w : ℕ), 2 ≤ m → m + 1 ≤ L → w ∈ U3 m →
        cylFwdKL γ L m w ≤ pDblT γ m w * cylFwdKL γ L m (dbl3 m w) +
          pActT γ m w * cylFwdKL γ (L - 1) (m - 1) (oddBase3 m w)) ∧
      (∀ (L m : ℕ) (γ : ℝ) (w : ℕ), 1 ≤ m → m + 1 ≤ L → w ∈ U3 m →
        cylFwdKL γ L m w ≤ fwdKL γ (L - m + 1)) ∧
      (∀ (L m : ℕ) (γ : ℝ) (u : ℕ), 2 ≤ m → m ≤ L → γ ≤ 1 → u ∈ U3 L →
        0 ≤ cylProjZ γ L m (klPathFull γ L) u ∧
        cylProjZ γ L m (klPathFull γ L) u ≤ (9 / 2 : ℝ) * fwdKL γ (L - m + 2))) ∧
    (∀ (L : ℕ) (γ : ℝ) (u : ℕ), 2 ≤ L → γ ≤ 1 → u ∈ U3 L →
      let E : ℝ := ∑ w ∈ U3 L, piZ γ L w * klPathFull γ L w
      sPathFull γ L u ≤ (L : ℝ) * E +
          ∑ j ∈ Finset.range (L - 1), linfU3 L ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) ∧
      (L : ℝ) * E +
          ∑ j ∈ Finset.range (L - 1), linfU3 L ((fullMZ γ L)^[j] (fun w => klPathFull γ L w - E)) ≤
        (L : ℝ) * E +
          ∑ m ∈ Finset.Icc 2 L, linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) ∧
      (L : ℝ) * E +
          ∑ m ∈ Finset.Icc 2 L, linfU3 L (fun w => cylProjZ γ L m (klPathFull γ L) w - E) ≤
        (L : ℝ) * E +
          ∑ k ∈ Finset.Icc 1 (L - 1), (k : ℝ) * linfU3 L (waveletZ γ L (L - k) (klPathFull γ L)) ∧
      sPathFull γ L u ≤
        ((L : ℝ) / (1 - (2 : ℝ) ^ (-γ) / h3 γ)) * (∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w) +
          (9 / 2 : ℝ) * (shannonH γ L - shannonH γ 1) ∧
      sPathFull γ L u ≤ (9 / 2 : ℝ) * ((L : ℝ) * fwdKL γ L + shannonH γ L)) ∧
    ((∀ (L : ℕ) (γ : ℝ) (u : ℕ), 2 ≤ L → u ∈ U3 L →
        finKL (U3 L) (fullMZKer γ L u) (fullMBKer γ L u) ≤ klPathFull γ L u ∧
        finKL (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u) ≤ sPathFull γ L u ∧
        Real.exp (-sPathFull γ L u) ≤
          1 - (finTV (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u)) ^ 2 ∧
        (1 / 2 : ℝ) * Real.exp (-sPathFull γ L u) ≤
          1 - finTV (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u)) ∧
      (∀ (L : ℕ) (γ : ℝ) (πB : ℕ → ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
        (∀ u ∈ U3 L, 0 ≤ πB u) → (∑ u ∈ U3 L, πB u = 1) →
        (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) →
        dobrushinTV (U3 L) (markovPow (U3 L) (fullMBKer γ L) L) ≤
          1 - Real.exp (-(9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1))) ∧
        ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
          5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
            (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
              Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)))) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      (∃ CH : ℝ, ∀ L : ℕ, 2 ≤ L → shannonH γ L ≤ CH) →
      (∀ L : ℕ, 2 ≤ L →
        ∃ πB φ : ℕ → ℝ,
          (∀ u ∈ U3 L, 0 ≤ πB u) ∧ (∑ u ∈ U3 L, πB u = 1) ∧
          (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) ∧
          (∀ u ∈ U3 L, φ u - pbKernelOp L γ (perronZ γ L) φ u ≤
            (∑ w ∈ U3 L, πB w * pbDefect L γ (perronZ γ L) w) - pbDefect L γ (perronZ γ L) u)) →
      ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p) := by
  have hpart4b : ∀ (L : ℕ) (γ : ℝ) (πB : ℕ → ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      (∀ u ∈ U3 L, 0 ≤ πB u) → (∑ u ∈ U3 L, πB u = 1) →
      (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) →
      dobrushinTV (U3 L) (markovPow (U3 L) (fullMBKer γ L) L) ≤
        1 - Real.exp (-(9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1))) ∧
      ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
            Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)) := by
    intro L γ πB hL hγ0 hγ1 hnn hsum hstat
    have hne := U3_nonempty_b32 (by omega : 1 ≤ L)
    have hthm3 := universal_finite_state_pinsker_kl_data_processing_dobrushin_and_jensen_kl_overlap (U3 L) hne
    have hMB := fullMBKer_props_b32 hL γ
    have hMZ_th3 := exact_cylinder_intertwining_triangular_wavelet_annihilation_and_rank_one_perfect_sampler
    have hMZ_nn : ∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 ≤ fullMZKer γ L u w := (hMZ_th3.1 L γ (fun _ => 0) hL).2.1
    have hMZ_row : ∀ u ∈ U3 L, ∑ w ∈ U3 L, fullMZKer γ L u w = 1 := (hMZ_th3.1 L γ (fun _ => 0) hL).2.2.1
    have hMZ_stat : ∀ w ∈ U3 L, markovPush (U3 L) (fullMZKer γ L) (piZ γ L) w = piZ γ L w :=
      (hMZ_th3.1 L γ (fun _ => 0) hL).2.2.2.2.1
    have hMZ_rank : ∀ u ∈ U3 L, ∀ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) L u w = piZ γ L w :=
      (hMZ_th3.2.2.2 L γ (fun _ => 0) hL).2.1
    set Sbd := (9 / 2 : ℝ) * ((L : ℝ) * fwdKL γ L + shannonH γ L)
    have hS_le : ∀ u ∈ U3 L,
        ∑ j ∈ Finset.range L, ∑ w ∈ U3 L,
          markovPow (U3 L) (fullMZKer γ L) j u w * finKL (U3 L) (fullMZKer γ L w) (fullMBKer γ L w) ≤ Sbd := by
      intro u hu
      have h1 : ∑ j ∈ Finset.range L, ∑ w ∈ U3 L,
            markovPow (U3 L) (fullMZKer γ L) j u w * finKL (U3 L) (fullMZKer γ L w) (fullMBKer γ L w) ≤
          sPathFull γ L u := by
        unfold sPathFull
        refine Finset.sum_le_sum fun j _ => ?_
        rw [fullMZ_iter_eq_markovPow_b32 hL γ (klPathFull γ L) j u hu]
        refine Finset.sum_le_sum fun w hw => ?_
        have hmp_nn : ∀ n : ℕ, ∀ a ∈ U3 L, ∀ b ∈ U3 L, 0 ≤ markovPow (U3 L) (fullMZKer γ L) n a b := by
          intro n; induction n with
          | zero => intro a _ b _; simp only [markovPow]; split_ifs <;> norm_num
          | succ r ihr =>
            intro a ha b hb; simp only [markovPow]
            exact Finset.sum_nonneg fun c hc => mul_nonneg (ihr a ha c hc) (hMZ_nn c hc b hb)
        exact mul_le_mul_of_nonneg_left (fullMZKer_fullMBKer_one_step_KL_b32 hL γ hw) (hmp_nn j u hu w hw)
      have hb := sPathFull_zero_lyapunov_wavelet_and_entropy_bounds_b32 hL hγ1 hu
      exact le_trans h1 (le_trans (le_trans (le_trans hb.1 hb.2.1) hb.2.2.2.1) hb.2.2.2.2)
    have hrank := hthm3.2.2.2.2 (fullMZKer γ L) (fullMBKer γ L) (piZ γ L) L Sbd
      hMZ_nn hMB.1 hMZ_row hMB.2.1 (fun u hu w hw h => (hMB.2.2.1 u hu w hw).1 h) hMZ_rank hS_le
    have h2S : 2 * Sbd = 9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) := by unfold Sbd; ring
    rw [h2S] at hrank
    have hdob_le : dobrushinTV (U3 L) (markovPow (U3 L) (fullMBKer γ L) L) ≤
        1 - Real.exp (-(9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1))) := hrank.2
    have hdob_lt1 : dobrushinTV (U3 L) (markovPow (U3 L) (fullMBKer γ L) L) < 1 := by
      linarith [Real.exp_pos (-(9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)))]
    have hpiT := piTildeB_stat_and_tv_b32 hL γ hnn hsum hstat
    have hbridge := hthm3.2.2.1.2 (fullMZKer γ L) (fullMBKer γ L) (piZ γ L)
      (fun w => (πB (parentAct3 L w) * (pActB γ L (parentAct3 L w) / 3)) / ∑ u ∈ Act3 L, πB u * pActB γ L u)
      L hMZ_nn hMB.1 hMZ_row hMB.2.1 (fun u hu w hw h => (hMB.2.2.1 u hu w hw).1 h)
      (fun u hu => le_of_lt (piZ_pos_b32 (by omega) γ hu)) (sum_U3_piZ_eq_one_b32 (by omega) γ) hMZ_stat
      hpiT.2.1 hpiT.2.2.1 hpiT.2.2.2.1 hdob_lt1
    have hE_kl : ∑ u ∈ U3 L, piZ γ L u * finKL (U3 L) (fullMZKer γ L u) (fullMBKer γ L u) ≤
        (9 / 2 : ℝ) * fwdKL γ L := by
      have h1 : ∑ u ∈ U3 L, piZ γ L u * finKL (U3 L) (fullMZKer γ L u) (fullMBKer γ L u) ≤
          ∑ u ∈ U3 L, piZ γ L u * klPathFull γ L u :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          (fullMZKer_fullMBKer_one_step_KL_b32 hL γ hu) (le_of_lt (piZ_pos_b32 (by omega) γ hu))
      exact le_trans h1 (klPathFull_stat_and_delta0_b32 hL hγ1).2.1
    have htv_bnd : finTV (U3 L) (piZ γ L)
          (fun w => (πB (parentAct3 L w) * (pActB γ L (parentAct3 L w) / 3)) / ∑ u ∈ Act3 L, πB u * pActB γ L u) ≤
        Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) *
          Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)) := by
      have hnum : Real.sqrt ((L : ℝ) * (∑ u ∈ U3 L, piZ γ L u * finKL (U3 L) (fullMZKer γ L u) (fullMBKer γ L u)) / 2) ≤
          Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) := by
        refine Real.sqrt_le_sqrt ?_
        have h1 := mul_le_mul_of_nonneg_left hE_kl (show (0 : ℝ) ≤ (L : ℝ) by positivity)
        linarith
      have hden : Real.exp (-(9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1))) ≤
          1 - dobrushinTV (U3 L) (markovPow (U3 L) (fullMBKer γ L) L) := by linarith
      have hdiv := div_le_div₀ (Real.sqrt_nonneg _) hnum (Real.exp_pos _) hden
      rw [Real.exp_neg, div_inv_eq_mul] at hdiv
      exact le_trans hbridge hdiv
    -- Plug `finTV (Act3 L) (piHatZ γ L) piHatB ≤ finTV (U3 L) (piZ γ L) piTildeB` into Stage 634 Theorem 4!
    have hdef_tv := (exact_jump_chains_MZ_ML_one_step_KL_identity_unconditional_jensen_dobrushin_bridge_and_zero_table_knockout.2.2.1
      L γ πB hL hγ0 hγ1 hnn hsum hstat).2.2.2.1
    have hsqrt_94 : (1 / 4 : ℝ) * Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) =
        (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) := by
      have h1 : Real.sqrt ((9 / 4 : ℝ) * ((L : ℝ) * fwdKL γ L)) =
          Real.sqrt (9 / 4) * Real.sqrt ((L : ℝ) * fwdKL γ L) := Real.sqrt_mul (by norm_num) _
      have h32 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [mul_assoc, h1, h32]; ring
    have hdef_end : ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
            Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)) := by
      have htv_act : finTV (Act3 L) (piHatZ γ L) (fun u => (πB u * pActB γ L u) / ∑ u ∈ Act3 L, πB u * pActB γ L u) ≤
          Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) *
            Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)) :=
        le_trans hpiT.2.2.2.2 htv_bnd
      have hmul := mul_le_mul_of_nonneg_left htv_act (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hrew : (1 / 4 : ℝ) * (Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) *
            Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1))) =
          (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
            Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)) := by
        rw [← mul_assoc, hsqrt_94]
      linarith
    exact ⟨hdob_le, hdef_end⟩
  refine ⟨?_, ⟨fun L γ w hL hw => cylFwdKL_base_one_b32 hL γ hw,
      fun L m γ w hm hmL hw => cylFwdKL_log_sum_step_b32 hm hmL γ hw, ?_,
      fun L m γ u hm hmL hγ1 hu => cylProjZ_klPathFull_le_b32 hm hmL hγ1 hu⟩, ?_, ⟨?_, hpart4b⟩, ?_⟩
  · intro L γ hL hγ1
    have h1 := klPathFull_stat_and_delta0_b32 hL hγ1
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
      fun u hu => ⟨klPathFull_nonneg_b32 hL hγ1 hu, klPathFull_le_log_eleven_halves_b32 hL hγ1 hu⟩⟩
  · intro L m γ w hm hmL hw
    have hk : 1 ≤ L - m := by omega
    have hsum : m + (L - m) = L := by omega
    have h := cylFwdKL_le_fwdKL_b32 m hm (L - m) hk γ w hw
    rwa [hsum] at h
  · intro L γ u hL hγ1 hu
    have hb := sPathFull_zero_lyapunov_wavelet_and_entropy_bounds_b32 hL hγ1 hu
    exact ⟨hb.1, hb.2.1, hb.2.2.1, le_trans (le_trans hb.1 hb.2.1) hb.2.2.2.1,
      le_trans (le_trans (le_trans hb.1 hb.2.1) hb.2.2.2.1) hb.2.2.2.2⟩
  · intro L γ u hL hu
    have h1 := fullMZKer_fullMBKer_one_step_KL_b32 hL γ hu
    have hne := U3_nonempty_b32 (by omega : 1 ≤ L)
    have hthm3 := universal_finite_state_pinsker_kl_data_processing_dobrushin_and_jensen_kl_overlap (U3 L) hne
    have hMB := fullMBKer_props_b32 hL γ
    have hMZ_th3 := exact_cylinder_intertwining_triangular_wavelet_annihilation_and_rank_one_perfect_sampler
    have hMZ_nn : ∀ a ∈ U3 L, ∀ b ∈ U3 L, 0 ≤ fullMZKer γ L a b := (hMZ_th3.1 L γ (fun _ => 0) hL).2.1
    have hMZ_row : ∀ a ∈ U3 L, ∑ b ∈ U3 L, fullMZKer γ L a b = 1 := (hMZ_th3.1 L γ (fun _ => 0) hL).2.2.1
    have hMZ_rank : ∀ a ∈ U3 L, ∀ b ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) L a b = piZ γ L b :=
      (hMZ_th3.2.2.2 L γ (fun _ => 0) hL).2.1
    have hdp := (hthm3.2.1 (fullMZKer γ L) (fullMBKer γ L) hMZ_nn hMB.1 hMZ_row hMB.2.1
      (fun a ha b hb h => (hMB.2.2.1 a ha b hb).1 h)).2.1 L u hu
    have hL_kl : finKL (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u) ≤ sPathFull γ L u := by
      have hcongr : finKL (U3 L) (markovPow (U3 L) (fullMZKer γ L) L u) (markovPow (U3 L) (fullMBKer γ L) L u) =
          finKL (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u) := by
        unfold finKL; exact Finset.sum_congr rfl fun w hw => by rw [hMZ_rank u hu w hw]
      rw [← hcongr]
      refine le_trans hdp ?_
      unfold sPathFull
      refine Finset.sum_le_sum fun j _ => ?_
      rw [fullMZ_iter_eq_markovPow_b32 hL γ (klPathFull γ L) j u hu]
      refine Finset.sum_le_sum fun w hw => ?_
      have hmp_nn : ∀ n : ℕ, ∀ a ∈ U3 L, ∀ b ∈ U3 L, 0 ≤ markovPow (U3 L) (fullMZKer γ L) n a b := by
        intro n; induction n with
        | zero => intro a _ b _; simp only [markovPow]; split_ifs <;> norm_num
        | succ r ihr =>
          intro a ha b hb; simp only [markovPow]
          exact Finset.sum_nonneg fun c hc => mul_nonneg (ihr a ha c hc) (hMZ_nn c hc b hb)
      exact mul_le_mul_of_nonneg_left (fullMZKer_fullMBKer_one_step_KL_b32 hL γ hw) (hmp_nn j u hu w hw)
    have hMB_pow_row : ∀ n : ℕ, ∀ a ∈ U3 L, ∑ b ∈ U3 L, markovPow (U3 L) (fullMBKer γ L) n a b = 1 := by
      intro n; induction n with
      | zero =>
        intro a ha; simp only [markovPow]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro hna; exact absurd ha hna
      | succ r ihr =>
        intro a ha; simp only [markovPow]; rw [Finset.sum_comm]
        have hc : ∀ c ∈ U3 L, ∑ b ∈ U3 L, markovPow (U3 L) (fullMBKer γ L) r a c * fullMBKer γ L c b =
            markovPow (U3 L) (fullMBKer γ L) r a c := fun c hc => by
          rw [← Finset.mul_sum, hMB.2.1 c hc, mul_one]
        rw [Finset.sum_congr rfl hc, ihr a ha]
    have hbh := bretagnolle_huber_b32 (U3 L)
      (fun w hw => le_of_lt (piZ_pos_b32 (by omega) γ hw)) (sum_U3_piZ_eq_one_b32 (by omega) γ)
      (fun w hw => hMB.2.2.2 u hu w hw) (hMB_pow_row L u hu)
    have hexp_le : Real.exp (-sPathFull γ L u) ≤
        Real.exp (-finKL (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u)) :=
      Real.exp_le_exp.2 (by linarith)
    exact ⟨h1, hL_kl, le_trans hexp_le hbh.1, le_trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hbh.2⟩
  · -- Part 5: PURE-ENTROPY ZERO-TABLE GLOBAL DESCENT KNOCKOUT (`∃ CH, ∀ L ≥ 2, shannonH γ L ≤ CH`)!
    intro γ hγ0 hγ1 ⟨CH, hCH⟩ hex_pb
    -- Step 1: `1 < h3 γ` for `γ < 1` (same 10-line MVT as Stage 634!).
    have hh3_gt1 : 1 < h3 γ := by
      have hderiv : ∀ t : ℝ, HasDerivAt h3 (-Real.log 2 * (2 : ℝ) ^ (-t) + (Real.log (3 / 2) / 3) * ((3 : ℝ) / 2) ^ t) t := by
        intro t
        have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (-x)) ((2 : ℝ) ^ (-t) * Real.log 2 * (-1)) t := by
          have h0 := ((hasDerivAt_id t).neg).const_rpow (a := (2 : ℝ)) (by norm_num)
          have hfn : (fun x : ℝ => (2 : ℝ) ^ (-id) x) = (fun x : ℝ => (2 : ℝ) ^ (-x)) := rfl
          rw [hfn] at h0; convert h0 using 1
          change (2 : ℝ) ^ (-t) * Real.log 2 * -1 = Real.log 2 * -1 * (2 : ℝ) ^ (-t); ring
        have h2 : HasDerivAt (fun x : ℝ => ((3 : ℝ) / 2) ^ x / 3) ((((3 : ℝ) / 2) ^ t * Real.log (3 / 2)) / 3) t := by
          have h0 := ((hasDerivAt_id t).const_rpow (a := ((3 : ℝ) / 2)) (by norm_num)).div_const 3
          have hfn : (fun x : ℝ => ((3 : ℝ) / 2) ^ id x / 3) = (fun x : ℝ => ((3 : ℝ) / 2) ^ x / 3) := rfl
          rw [hfn] at h0; convert h0 using 1; simp only [id_eq]; ring
        have hfun : h3 = fun x => (2 : ℝ) ^ (-x) + ((3 : ℝ) / 2) ^ x / 3 := by
          funext x; unfold h3 hGen; norm_num
        rw [hfun]; convert h1.add h2 using 1; ring
      have hderiv_neg : ∀ t : ℝ, t ≤ 1 → -Real.log 2 * (2 : ℝ) ^ (-t) + (Real.log (3 / 2) / 3) * ((3 : ℝ) / 2) ^ t < 0 := by
        intro t ht
        have h3pow : (3 : ℝ) ^ t ≤ 3 := by
          calc (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
            _ = 3 := Real.rpow_one 3
        have hrel : ((3 : ℝ) / 2) ^ t = (3 : ℝ) ^ t * (2 : ℝ) ^ (-t) := by
          rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
        have hlog_lt : Real.log (3 / 2) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
        have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
        have hw2_pos : 0 < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
        rw [hrel]
        have hfac : -Real.log 2 * (2 : ℝ) ^ (-t) + (Real.log (3 / 2) / 3) * ((3 : ℝ) ^ t * (2 : ℝ) ^ (-t)) =
            (2 : ℝ) ^ (-t) * ((Real.log (3 / 2) / 3) * (3 : ℝ) ^ t - Real.log 2) := by ring
        rw [hfac]
        have hbr : (Real.log (3 / 2) / 3) * (3 : ℝ) ^ t - Real.log 2 < 0 := by nlinarith
        exact mul_neg_of_pos_of_neg hw2_pos hbr
      have hh3_one : h3 1 = 1 := by unfold h3 hGen; norm_num
      have hcont : ContinuousOn h3 (Set.Icc γ 1) := fun t _ => (hderiv t).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h3
        (fun t => -Real.log 2 * (2 : ℝ) ^ (-t) + (Real.log (3 / 2) / 3) * ((3 : ℝ) / 2) ^ t)
        hγ1 hcont (fun t _ => hderiv t)
      rw [hh3_one, eq_div_iff (by linarith)] at hslope
      have := mul_neg_of_neg_of_pos (hderiv_neg c (le_of_lt hc.2)) (by linarith : 0 < 1 - γ)
      linarith
    have hlogh_pos : 0 < Real.log (h3 γ) := Real.log_pos hh3_gt1
    set CH' := max CH 0
    set E := Real.exp (9 * (1 + CH') + 2 * Real.exp (-1))
    have hE_pos : 0 < E := Real.exp_pos _
    set δ := min 1 (min (Real.log (h3 γ) / 40) ((Real.log (h3 γ) / (2 * E)) ^ 2))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    -- Step 2: By dyadic harmonic pigeonhole on `shannonH γ L ≤ CH`, obtain `L ≥ 2` with `L * fwdKL γ L < δ`!
    obtain ⟨L, hL, hL_fwd⟩ := bounded_shannonH_implies_inf_L_fwdKL_b32 hCH δ hδ_pos
    obtain ⟨πB, φ, hnn, hsum, hstat, hpois⟩ := hex_pb L hL
    have hp4 := hpart4b L γ πB hL hγ0 (le_of_lt hγ1) hnn hsum hstat
    set dbar := ∑ w ∈ U3 L, πB w * pbDefect L γ (perronZ γ L) w
    -- Step 3: Bound `⟨π_z, d_B⟩ ≤ (7 / 2) * (L * fwdKL γ L)` and drive `dbar < Real.log (h3 γ)`!
    have hpiZ_def : ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤ (7 / 2 : ℝ) * ((L : ℝ) * fwdKL γ L) := by
      have hsh := exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge
      have h1 := (hsh.1 L γ hL).1
      have h2 := (hsh.2.1 L γ hL).2.2.1
      have hfwd_nn := (hsh.2.1 L γ hL).1
      have hmin_ge : (2 / 7 : ℝ) ≤ harnackMin γ L := by
        have hharn := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.2.2.1
          γ L (le_of_lt hγ1) hL
        have hne := U3_nonempty_b32 (by omega : 1 ≤ L)
        unfold harnackMin; simp only [hne, ↓reduceDIte]
        exact Finset.le_inf' hne _ fun u hu => (hharn u hu).1
      have hinv : 1 / harnackMin γ L ≤ 7 / 2 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 / 7) hmin_ge
        rw [one_div]; norm_num at this; exact this
      have hcoeff : ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) ≤ 1 := by
        rw [← one_sub_p0_eq_b32]; linarith [p0_pos_b32 γ]
      have hrev_nn : 0 ≤ revKL γ L := by
        have hdef_nn := (unconditional_defect_pActB_bound_muZ_floor_five_line_L2_bridge_and_hilbert_schmidt_supercontraction.1
          L γ hL hγ0 (le_of_lt hγ1)).2.1
        have hD_nn : 0 ≤ ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u :=
          Finset.sum_nonneg fun u hu => mul_nonneg (le_of_lt (piZ_pos_b32 (by omega) γ hu)) (hdef_nn u hu).1
        have hc_pos : 0 < ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) :=
          div_pos (by positivity) (by linarith [h3_pos_b32 γ])
        nlinarith
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      calc ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u
          ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * revKL γ L := h1
        _ ≤ 1 * revKL γ L := mul_le_mul_of_nonneg_right hcoeff hrev_nn
        _ = revKL γ L := one_mul _
        _ ≤ (1 / harnackMin γ L) * fwdKL γ L := h2
        _ ≤ (7 / 2 : ℝ) * fwdKL γ L := mul_le_mul_of_nonneg_right hinv hfwd_nn
        _ ≤ (7 / 2 : ℝ) * ((L : ℝ) * fwdKL γ L) := by nlinarith
    have hdbar_lt : dbar < Real.log (h3 γ) := by
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ Real.log (h3 γ) / 40 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ3 : δ ≤ (Real.log (h3 γ) / (2 * E)) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hsq_lt : Real.sqrt ((L : ℝ) * fwdKL γ L) ≤ Real.log (h3 γ) / (2 * E) := by
        have h1 : Real.sqrt ((L : ℝ) * fwdKL γ L) ≤ Real.sqrt ((Real.log (h3 γ) / (2 * E)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hexp_le : Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)) ≤ E := by
        refine Real.exp_le_exp.2 ?_
        have hHL : shannonH γ L ≤ CH' := le_trans (hCH L hL) (le_max_left CH 0)
        linarith
      have ht2 : (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
            Real.exp (9 * ((L : ℝ) * fwdKL γ L + shannonH γ L) + 2 * Real.exp (-1)) ≤
          (3 / 16 : ℝ) * Real.log (h3 γ) := by
        have h1 := mul_le_mul hsq_lt hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
        have h2 : (Real.log (h3 γ) / (2 * E)) * E = Real.log (h3 γ) / 2 := by
          field_simp [ne_of_gt hE_pos]
        rw [h2] at h1
        nlinarith
      have ht1 : 5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) < (7 / 16 : ℝ) * Real.log (h3 γ) := by
        nlinarith
      linarith [hp4.2]
    have hlam : 1 < h3 γ * Real.exp (-dbar) := by
      have h1 : Real.exp dbar < h3 γ := by
        rw [← Real.exp_log (h3_pos_b32 γ)]; exact Real.exp_lt_exp.2 hdbar_lt
      rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos dbar)]
      exact h1
    obtain ⟨s, hs, C, hC, r, hr, _, hkq⟩ :=
      exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.2.2 hL γ dbar
        (fun u hu => perronZ_pos_b32 (by omega) γ hu) hpois hlam
    exact ⟨L, hL, s, hs, C, hC, r, hr, hkq⟩

/-! ============================================================================================
    §5. Capstone Master Theorem Unifying §§1–4
    ============================================================================================ -/

/-- **Capstone Master Theorem (`100%` Pure Theory, ZERO Finite Tables — Phase 25 Pillar 3 Crown Jewel)**:
Unifies:
1. **`§1` (`[MC3]` — Universal Finite-State Bretagnolle–Huber Overlap Inequalities)**:
   Exact `∑ min(P, Q) = 1 - TV`, `∑ max(P, Q) = 1 + TV`, quadratic `exp(-D_KL) ≤ 1 - TV^2`, and
   sharp linear `(1 / 2) exp(-D_KL) ≤ 1 - TV` (NO `2 / e` penalty);
2. **`§2` (`[MB3]` — Formal Barrier `#49`: Exact `3`-Line Telescoping Corridor Identity & Unconditional `1`-Step Foster–Lyapunov Obstruction on `M_{z, L}`)**:
   Telescoping `∏ pDblT = p_0^t z(2^t u) / z(u)`, `-1` corridor transition lower bound, exponential
   `z_L(-1)` growth, unconditional kill of 100% of ALL unbounded `v_3(u + 1)`-potentials (ALL `γ, λ, b`),
   unconditional `u_5` kill of ALL `z_L ^ β` (`β ≥ 1`, `γ ≥ 4 / 5`, `λ ≤ 1`), & general corridor kill of
   ALL unbounded monotone `f(z_L)`;
3. **`§3` (`[MC3]` + `[MD3]` — Exact Cylinder-Shift Intertwining, `6`-Line Triangular `π_z`-Wavelet Annihilation, & `4`-Line Exact Rank-`1` Perfect Sampler `M_{z, L}^L = 1 · π_z^T`)**:
   Markov structure, `π_z` stationarity, `L^∞` contraction, `m = 0 → 1` and `m → m + 1` cylinder
   intertwining, `M_{z, L}^{L - m} (Δ_m^{(z)} f) = 0`, `M_{z, L}^j f = M_{z, L}^j (P_{L - j}^{(z)} f)`,
   and exact `L`-step coalescence `M_{z, L}^L = 1 · π_z^T` (`dobrushinTV = 0`);
4. **`§4` (`[MC3]` + `[MD3]` + `[ME3]` + `[MF3]` — `10`-Line Unconditional Log-Sum Proof of `S_max(L) ≤ (L / p) D_L + (9 / 2) (H(z_L) - H(z_1))`, Bretagnolle–Huber Overlap on `M_{B, L}^L`, & PURE-ENTROPY `H(z_L) = O(1)` Zero-Table Global Descent Knockout Bridge!)**:
   Exact `E_{π_z}[kl_path] = (1 / p) E_{π_z}[kl_step]`, `Δ_0^{(z)}(kl_path) = 0`, `M_{z, L}^{L-1}(kl_path - E) = 0`,
   unconditional `kl_path ≤ log (11 / 2)`, exact cylinder log-sum monotonicity `cylFwdKL ≤ fwdKL`,
   zero-Lyapunov wavelet & entropy `S_max` bounds, Bretagnolle–Huber overlap on `M_{B, L}^L`,
   unconditional entropy-only `⟨π_B, d_B⟩` bound, AND pure-entropy (`∃ CH, ∀ L ≥ 2, shannonH γ L ≤ CH`)
   zero-table knockout into Stage 618's `kappaQ k q p → +∞`! -/
theorem formal_barrier49_bretagnolle_huber_triangular_wavelet_annihilation_and_zero_lyapunov_master :
    (∀ (S : Finset ℕ) (P Q : ℕ → ℝ),
      (∀ i ∈ S, 0 ≤ P i) → (∑ i ∈ S, P i = 1) →
      (∀ i ∈ S, 0 < Q i) → (∑ i ∈ S, Q i = 1) →
      Real.exp (-finKL S P Q) ≤ 1 - (finTV S P Q) ^ 2 ∧
      (1 / 2 : ℝ) * Real.exp (-finKL S P Q) ≤ 1 - finTV S P Q) ∧
    ((∀ (γ : ℝ) (f : ℕ → ℝ) (lam b : ℝ),
        (∀ n : ℕ, 0 ≤ f n) → (∀ M : ℝ, ∃ L : ℕ, 2 ≤ L ∧ M < f L) →
        ¬ (∀ L : ℕ, 2 ≤ L → ∀ u ∈ U3 L,
            fullMZ γ L (fun w => f (v3PlusOneCap L w)) u ≤ lam * f (v3PlusOneCap L u) + b)) ∧
      (∀ (γ β lam b : ℝ), (4 / 5 : ℝ) ≤ γ → 1 ≤ β → lam ≤ 1 →
        ¬ (∀ L : ℕ, 3 ≤ L → ∀ u ∈ U3 L,
            fullMZ γ L (fun w => (perronZ γ L w) ^ β) u ≤ lam * (perronZ γ L u) ^ β + b))) ∧
    (∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ L →
      (∀ m : ℕ, m ≤ L - 1 → ∀ u ∈ U3 L, ((fullMZ γ L)^[L - m] (waveletZ γ L m f)) u = 0) ∧
      (∀ j : ℕ, j ≤ L → ∀ u ∈ U3 L,
        ((fullMZ γ L)^[j] f) u = ((fullMZ γ L)^[j] (cylProjZ γ L (L - j) f)) u) ∧
      (∀ u ∈ U3 L, ∀ w ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) L u w = piZ γ L w) ∧
      dobrushinTV (U3 L) (markovPow (U3 L) (fullMZKer γ L) L) = 0) ∧
    ((∀ (L : ℕ) (γ : ℝ) (u : ℕ), 2 ≤ L → γ ≤ 1 → u ∈ U3 L →
        sPathFull γ L u ≤
          ((L : ℝ) / (1 - (2 : ℝ) ^ (-γ) / h3 γ)) * (∑ w ∈ U3 L, piZ γ L w * klStepTB γ L w) +
            (9 / 2 : ℝ) * (shannonH γ L - shannonH γ 1) ∧
        sPathFull γ L u ≤ (9 / 2 : ℝ) * ((L : ℝ) * fwdKL γ L + shannonH γ L) ∧
        (1 / 2 : ℝ) * Real.exp (-sPathFull γ L u) ≤
          1 - finTV (U3 L) (piZ γ L) (markovPow (U3 L) (fullMBKer γ L) L u)) ∧
      (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
        (∃ CH : ℝ, ∀ L : ℕ, 2 ≤ L → shannonH γ L ≤ CH) →
        (∀ L : ℕ, 2 ≤ L →
          ∃ πB φ : ℕ → ℝ,
            (∀ u ∈ U3 L, 0 ≤ πB u) ∧ (∑ u ∈ U3 L, πB u = 1) ∧
            (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) ∧
            (∀ u ∈ U3 L, φ u - pbKernelOp L γ (perronZ γ L) φ u ≤
              (∑ w ∈ U3 L, πB w * pbDefect L γ (perronZ γ L) w) - pbDefect L γ (perronZ γ L) u)) →
        ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) := by
  have h1 := @universal_finite_state_bretagnolle_huber_overlap_inequalities ℕ
  have h2 := formal_barrier_49_telescoping_corridor_and_foster_lyapunov_obstruction
  have h3 := exact_cylinder_intertwining_triangular_wavelet_annihilation_and_rank_one_perfect_sampler
  have h4 := zero_lyapunov_Smax_wavelet_bounds_bretagnolle_huber_overlap_and_entropy_knockout_bridge
  refine ⟨fun S P Q hP hPs hQ hQs =>
      let ht := h1 S P Q hP hPs hQ hQs
      ⟨ht.2.2.1, ht.2.2.2⟩,
    ⟨h2.2.2.2.1, h2.2.2.2.2.1.2⟩,
    fun L γ f hL =>
      ⟨(h3.2.2.1 L γ f hL).1, (h3.2.2.1 L γ f hL).2,
        (h3.2.2.2 L γ f hL).2.1, (h3.2.2.2 L γ f hL).2.2⟩,
    ⟨fun L γ u hL hγ1 hu =>
      ⟨(h4.2.2.1 L γ u hL hγ1 hu).2.2.2.1, (h4.2.2.1 L γ u hL hγ1 hu).2.2.2.2,
        (h4.2.2.2.1.1 L γ u hL hu).2.2.2⟩,
      h4.2.2.2.2⟩⟩

end FormalBarrier49BretagnolleHuberTriangularWaveletAnnihilationAndZeroLyapunovBridge

end
