module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Collatz.GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
public import Collatz.ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
public import Collatz.UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.MeanValue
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
# Universal All-`q` Phase Transition Law, Exact `3x + 1` Wavelet-`L^2` Energy Identity, `L^2(μ̂_z)` Hilbert–Schmidt Super-Contraction, Abstract KL–Dobrushin & Jensen–KL Overlap Theorem, and Unconditional End-to-End Global Descent Bridge

This module is **100% pure theory with ZERO finite tables**, building directly on spliced
Stages 594, 599, 610, 618, and 624 to formalize Pillar 3 breakthroughs `[LX3]`, `[LY3]`, `[LZ3]`,
and `[MA3]` into a complete unconditional analytic bridge:

1. **`§1` (`[LY3B]` + `[LZ3B]` — Universal All-`q` Phase Transition Law `ρ_2^{(q)}(γ)`, Exact
   `3x + 1` Wavelet-`L^2` Energy Identity, & `mod 9` Doubling Dead-Time)**:
   - Proves for ALL `q ≥ 3` and ALL `γ : ℝ`:
     `pQ q γ = 1 / (1 + q^{1 - γ})`, `rho2Q q γ = q / (1 + 2 q^{1 - γ}) = rhoShell q γ`, and the
     exact universal phase transition trichotomy
     `rho2Q q γ < 1 ↔ γ < gammaCritQ q`, `= 1 ↔ γ = gammaCritQ q`, `1 < rho2Q q γ ↔ gammaCritQ q < γ`,
     where `gammaCritQ q := 1 - log ((q - 1) / 2) / log q`.
   - Proves exact instantiations & brutal multi-`q` falsification:
     `q = 3` (`gammaCritQ 3 = 1`, Tao Wall-1 criticality AT `γ = 1`!),
     `q = 5` (`rho2Q 5 (9 / 20) < 1` vs `1 < rho2Q 5 (3 / 5)` — sharp `5x + 1` blowup!),
     `q = 7` (`rho2Q 7 (2 / 5) < 1` vs `1 < rho2Q 7 (1 / 2)`).
   - Proves the **Exact `3x + 1` Wavelet-`L^2` Energy Identity** (`∀ L ≥ 3, ∀ γ : ℝ`):
     `l2SqU3 L (shellZ γ L) = rho2Q 3 γ * l2SqU3 (L - 1) (shellZ γ (L - 1))`
     `+ (2 * (1 - pQ 3 γ) / (2 - pQ 3 γ)) * ((1 / |Act3 L|) * ∑_{u ∈ Act3 L} shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u))`,
     plus the exact `mod 9` doubling dead-time structural laws (`dbl3 L u ∉ Act3 L` for ALL
     `u ∈ Act3 L`, and `3`-step doubling dead-time for `u % 9 = 8`).

2. **`§2` (`[LX3A]` — Unconditional `d_B ≤ C_H p_{act, B}` & `Z_μ > 1/5` Floor, `5`-Line `L^2(μ̂_z)`
   Cauchy–Schwarz Bridge, Exact Hilbert–Schmidt Variance Identity, & `L^2(μ̂_z)` Super-Contraction)**:
   - Proves `exp(d_B(u)) = 1 + pActB(u) * (AM/GM - 1)` on `Act3 L`, hence unconditionally
     `0 ≤ d_B(u) ≤ ((343 / 176)^{1/3} - 1) * pActB(u) < (1 / 4) * pActB(u)` (`∀ L ≥ 2, ∀ γ ∈ [0, 1]`),
     and normalization floor `muZMass γ L ≥ (1 - p_0) / (343 / 176)^{1/3} > 1 / 5`.
   - Proves the **`5`-Line `L^2(μ̂_z)` Cauchy–Schwarz Defect Bridge** (ZERO `L^∞`, ZERO `r_L`
     outside `Act3 L`):
     `⟨π_B, d_B⟩ ≤ √(C_H / Z_μ) * √(1 + E_{μ̂_z}[g_⊥^2]) * √(⟨π_z, d_B⟩) ≤ √(5 / 4) * √(1 + E_{μ̂_z}[g_⊥^2]) * √(⟨π_z, d_B⟩)`.
   - Proves the **Exact Hilbert–Schmidt Variance Identity** (`hsSqKL γ L m = E_{v, u}[(K_m(v, u) / μ̂_z(u))^2] - E_v[(K_m 1 v)^2] ≥ 0`),
     the `L^2(μ̂_z)` mean-zero contraction `E_{μ̂_z}[(K_m h)^2] ≤ hsSqKL γ L m * E_{μ̂_z}[h^2]`, and the
     super-contraction bound `‖g_⊥‖_{L^2(μ̂_z)} ≤ ‖K_m 1 - 1‖_{L^2(μ̂_z)} / (1 - √(hsSqKL γ L m))`
     whenever `hsSqKL γ L m < 1` (ZERO matrices/SVD!).

3. **`§3` (General Finite-State Log-Sum Inequality, Pinsker, KL Data-Processing & Markov Chain Rule,
   Dobrushin/Doeblin Contraction, `5`-Line KL–Dobrushin Bridge, `[LZ3A]` Rank-`1` Pinsker Bound, &
   `[MA3]` `3`-Line Jensen–KL Overlap Theorem)**:
   - Proves for ANY finite set `S : Finset ι`:
     Log-Sum Inequality, General Finite-State Pinsker `finTV S p q ≤ √(finKL S p q / 2)`,
     1-step KL Data-Processing & `m`-step non-stationary/stationary Markov Chain Rule,
     Dobrushin contraction & Doeblin minorization `dobrushinTV S K ≤ 1 - doeblinConst S K`,
     the `5`-line KL–Dobrushin Bridge `finTV S π_P π_Q ≤ √(m * E_{π_P}[KL(P ‖ Q)] / 2) / (1 - ρ_TV(Q^m))`,
     the exact overlap identity `1 - finTV S P Q = ∑ min(P i, Q i)`, AND the
     **`[MA3]` `3`-Line Jensen–KL Overlap Theorem**:
     `Real.exp (-(finKL S μ P + finKL S μ Q + 2 * Real.exp (-1))) ≤ 1 - finTV S P Q`,
     permanently removing the `S_max < 1 / 2` Pinsker threshold!

4. **`§4` (`[LY3A]` + `[LZ3A]` + `[MA3]` — Exact `1`-Step Kernel KL Identity, Jump Chains `M_z` & `M_L`,
   Exact Finite-Sum Excursion KL Inequality, & UNCONDITIONAL End-to-End `⟨π_B, d_B⟩` / Knockout Bridge)**:
   - Proves exact `1`-step kernel KL identity `klStepTB = -d_B + 1_{Act} p_{act, T} (log(AM/GM) + klFib)`,
     `E_{π_z}[klStepTB] = -⟨π_z, d_B⟩ + (1 - p_0) (revKL + fwdKL) ≤ (1 - p_0) (9 / 2) fwdKL`.
   - Proves `jumpMZ` (`M_z`) and `jumpML` (`M_L`) are exact nonnegative row-stochastic Markov chains on
     `Act3 L` with identical support, stationary distributions `piHatZ` & `piHatB`, exact `L`-step
     Rank-`1` coalescence `M_z^L(u, v) = piHatZ v`, and UNCONDITIONAL strict positivity `0 < M_L^L(u, v)`!
   - Proves the **Exact Finite-Sum Excursion KL Inequality** (ZERO infinite series, ZERO primitivity of `2`):
     `E_{piHatZ}[D_KL(M_z ‖ M_L)] ≤ E_{π_z}[klStepTB] / (1 - p_0) ≤ (9 / 2) fwdKL`.
   - Proves the **UNCONDITIONAL End-to-End `⟨π_B, d_B⟩` Bound** (`∀ L ≥ 2, ∀ γ ∈ [0, 1]`):
     `⟨π_B, d_B⟩ ≤ 5 ⟨π_z, d_B⟩ + (3 / 8) √(L * fwdKL γ L) * exp(2 * sMaxJump γ L + 2 * exp(-1))`
     (ZERO `L^∞`, ZERO `L^2`, ZERO `S_max < 1/2`!), plus direct end-to-end zero-table global descent
     knockout via Stage 618!
-/

@[expose] public section

namespace UniversalAllQPhaseLawWaveletL2HilbertSchmidtSupercontractionAndKLDobrushinBridge

open scoped BigOperators
open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
open GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
open ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
open UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL

/-! ============================================================================================
    §0. Public Definitions & Compact Private Arithmetic / Perron Helpers
    ============================================================================================ -/

/-- Active jump fraction `p_q(γ) := 1 - 2^{-γ} / h_q(γ) = 1 / (1 + q^{1 - γ})`. -/
noncomputable def pQ (q : ℕ) (γ : ℝ) : ℝ :=
  1 - (2 : ℝ) ^ (-γ) / hGen q γ

/-- Universal all-`q` wavelet-`L^2` contraction ratio `ρ_2^{(q)}(γ) := q p_q(γ) / (2 - p_q(γ))`. -/
noncomputable def rho2Q (q : ℕ) (γ : ℝ) : ℝ :=
  (q : ℝ) * pQ q γ / (2 - pQ q γ)

/-- Universal all-`q` critical exponent `γ_crit^{(q)} := 1 - log((q - 1) / 2) / log q`. -/
noncomputable def gammaCritQ (q : ℕ) : ℝ :=
  1 - Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)

/-- Unnormalized active-branch left eigenvector `μ_z(u) := π_z(u) · p_{act, B}(u)` of `K_L`. -/
noncomputable def muZ (γ : ℝ) (L u : ℕ) : ℝ :=
  piZ γ L u * pActB γ L u

/-- Total active mass `Z_μ := ∑_{u ∈ Act_3(L)} μ_z(u)`. -/
noncomputable def muZMass (γ : ℝ) (L : ℕ) : ℝ :=
  ∑ u ∈ Act3 L, muZ γ L u

/-- Normalized probability measure `μ̂_z(u) := μ_z(u) / Z_μ` on `Act_3(L)`. -/
noncomputable def muHatZ (γ : ℝ) (L u : ℕ) : ℝ :=
  muZ γ L u / muZMass γ L

/-- Unperturbed active jump stationary distribution `π̂_z(u) := 3 z_{L-1}(oddBase_3(u)) / |U_3(L)|`. -/
noncomputable def piHatZ (γ : ℝ) (L u : ℕ) : ℝ :=
  3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)

/-- Exact 1-step kernel KL divergence `D_KL(P_T(u, ·) ‖ P_B(u, ·))` at state `u ∈ U_3(L)`. -/
noncomputable def klStepTB (γ : ℝ) (L u : ℕ) : ℝ :=
  pDblT γ L u * Real.log (pDblT γ L u / pDblB γ L u) +
    if u % 9 = 2 ∨ u % 9 = 8 then
      let A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                          (perronZ γ L (oddLift3 L u 1))
                          (perronZ γ L (oddLift3 L u 2))
      pActT γ L u * (
        (perronZ γ L (oddLift3 L u 0) / (3 * A)) *
          Real.log ((pActT γ L u * (perronZ γ L (oddLift3 L u 0) / (3 * A))) /
            (pActB γ L u / 3)) +
        (perronZ γ L (oddLift3 L u 1) / (3 * A)) *
          Real.log ((pActT γ L u * (perronZ γ L (oddLift3 L u 1) / (3 * A))) /
            (pActB γ L u / 3)) +
        (perronZ γ L (oddLift3 L u 2) / (3 * A)) *
          Real.log ((pActT γ L u * (perronZ γ L (oddLift3 L u 2) / (3 * A))) /
            (pActB γ L u / 3)))
    else 0

/-- Active-step perturbed jump Markov kernel `M_L(u, v) := μ_z(v) K_L(δ_u)(v) / μ_z(u)` on `Act_3(L)`. -/
noncomputable def jumpML (γ : ℝ) (L u v : ℕ) : ℝ :=
  muZ γ L v * opKL γ L (fun w => if w = u then 1 else 0) v / muZ γ L u

/-- Active-step unperturbed jump Markov kernel `M_z(u, v) := π̂_z(v) R_0(δ_u)(v) / π̂_z(u)` on `Act_3(L)`. -/
noncomputable def jumpMZ (γ : ℝ) (L u v : ℕ) : ℝ :=
  piHatZ γ L v * opR0 γ L (fun w => if w = u then 1 else 0) v / piHatZ γ L u

/-- Exact Hilbert–Schmidt squared norm `‖Π_⊥ K_L^m Π_⊥‖_{HS(μ̂_z)}^2` on `L^2_⊥(μ̂_z)`. -/
noncomputable def hsSqKL (γ : ℝ) (L m : ℕ) : ℝ :=
  ∑ v ∈ Act3 L, ∑ u ∈ Act3 L, muHatZ γ L v * muHatZ γ L u *
    ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u -
      (opKL γ L)^[m] (fun _ => 1) v) ^ 2

/-- Finite-state total variation distance `TV(p, q) := (1/2) ∑_{i ∈ S} |p i - q i|`. -/
noncomputable def finTV {ι : Type*} (S : Finset ι) (p q : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ S, |p i - q i|

/-- Finite-state Kullback–Leibler divergence `D_KL(p ‖ q) := ∑_{i ∈ S} p i log(p i / q i)`. -/
noncomputable def finKL {ι : Type*} (S : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ S, if p i = 0 then 0 else p i * Real.log (p i / q i)

/-- Finite-state Markov pushforward `(μ^T K)(v) := ∑_{u ∈ S} μ u * K u v`. -/
noncomputable def markovPush {ι : Type*} (S : Finset ι) (K : ι → ι → ℝ) (μ : ι → ℝ) (v : ι) : ℝ :=
  ∑ u ∈ S, μ u * K u v

/-- Finite-state `m`-step Markov kernel power `K^m` on `S`. -/
noncomputable def markovPow {ι : Type*} [DecidableEq ι] (S : Finset ι) (K : ι → ι → ℝ) :
    ℕ → ι → ι → ℝ
  | 0, u, v => if u = v then 1 else 0
  | m + 1, u, v => ∑ w ∈ S, markovPow S K m u w * K w v

/-- Finite-state Dobrushin ergodicity coefficient `ρ_TV(K) := max_{u, v ∈ S} TV(K(u, ·), K(v, ·))`. -/
noncomputable def dobrushinTV {ι : Type*} (S : Finset ι) (K : ι → ι → ℝ) : ℝ :=
  if h : (S ×ˢ S).Nonempty then
    (S ×ˢ S).sup' h (fun p => finTV S (K p.1) (K p.2))
  else 0

/-- Finite-state Doeblin minorization constant `c_Doeb(K) := ∑_{v ∈ S} min_{u ∈ S} K(u, v)`. -/
noncomputable def doeblinConst {ι : Type*} (S : Finset ι) (K : ι → ι → ℝ) : ℝ :=
  ∑ v ∈ S, if h : S.Nonempty then S.inf' h (fun u => K u v) else 0

/-- Non-stationary `L`-step maximum jump-KL transient `S_max(L, γ)` along `M_z^j`. -/
noncomputable def sMaxJump (γ : ℝ) (L : ℕ) : ℝ :=
  if h : (Act3 L).Nonempty then
    (Act3 L).sup' h (fun u =>
      ∑ j ∈ Finset.range L, ∑ w ∈ Act3 L,
        markovPow (Act3 L) (jumpMZ γ L) j u w * finKL (Act3 L) (jumpMZ γ L w) (jumpML γ L w))
  else 0

/-! ### Private Arithmetic, `U_3(L)` / `Act_3(L)`, and Perron Helpers -/

private lemma pow_three_pos_b31 (k : ℕ) : 0 < 3 ^ k := by positivity

private lemma pow_three_succ_pred_b31 {k : ℕ} (hk : 1 ≤ k) : 3 ^ k = 3 * 3 ^ (k - 1) := by
  have h : k = 1 + (k - 1) := by omega
  conv_lhs => rw [h, pow_add]
  norm_num

private lemma mem_U3_iff_b31 {k u : ℕ} : u ∈ U3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 := by
  simp [U3, Um]

private lemma mem_Act3_iff_b31 {k u : ℕ} :
    u ∈ Act3 k ↔ u < 3 ^ k ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  simp only [Act3, Finset.mem_filter, mem_U3_iff_b31]
  constructor
  · rintro ⟨⟨hu, _⟩, h9⟩; exact ⟨hu, h9⟩
  · rintro ⟨hu, h9⟩; exact ⟨⟨hu, by omega⟩, h9⟩

private lemma card_U3_eq_b31 {k : ℕ} (hk : 1 ≤ k) : (U3 k).card = 2 * 3 ^ (k - 1) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b31 hk
  have hmul : ((Finset.range (3 ^ k)).filter (fun u => u % 3 = 0)).card = 3 ^ (k - 1) := by
    rw [← Finset.card_range (3 ^ (k - 1))]
    refine Finset.card_bij (fun u _ => u / 3) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨3 * j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (3 ^ k))
    (p := fun u => u % 3 = 0)
  rw [Finset.card_range, hmul] at hpart
  have hU : U3 k = (Finset.range (3 ^ k)).filter (fun u => ¬ u % 3 = 0) := by
    ext u; simp [U3, Um]
  rw [hU]; omega

private lemma card_U3_pos_b31 {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < ((U3 k).card : ℝ) := by
  rw [card_U3_eq_b31 hk]; positivity

private lemma mem_U3_dbl3_b31 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) :
    dbl3 k u ∈ U3 k := by
  rw [mem_U3_iff_b31] at hu ⊢
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b31 hk
  refine ⟨Nat.mod_lt _ (pow_three_pos_b31 k), ?_⟩
  unfold dbl3
  have hmod : (2 * u) % (3 ^ k) % 3 = (2 * u) % 3 :=
    Nat.mod_mod_of_dvd (2 * u) ⟨3 ^ (k - 1), h3k⟩
  rw [hmod]; omega

private lemma pow_three_odd_b31 (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma half3_lt_b31 {k u : ℕ} (hu : u < 3 ^ k) : half3 k u < 3 ^ k := by
  unfold half3 halfModOdd
  split_ifs <;> omega

private lemma dbl3_half3_b31 {k u : ℕ} (hu : u < 3 ^ k) :
    dbl3 k (half3 k u) = u := by
  unfold dbl3 half3 halfModOdd
  have hodd := pow_three_odd_b31 k
  split_ifs with he
  · have h1 : 2 * (u / 2) = u := by omega
    rw [h1, Nat.mod_eq_of_lt hu]
  · have h1 : 2 * ((u + 3 ^ k) / 2) = u + 3 ^ k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma half3_dbl3_b31 {k u : ℕ} (hu : u < 3 ^ k) :
    half3 k (dbl3 k u) = u := by
  unfold dbl3 half3 halfModOdd
  have hodd := pow_three_odd_b31 k
  by_cases hlt : 2 * u < 3 ^ k
  · rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega
  · have hlt2 : 2 * u - 3 ^ k < 3 ^ k := by omega
    have hmod : (2 * u) % 3 ^ k = 2 * u - 3 ^ k := by
      have h1 : 2 * u = (2 * u - 3 ^ k) + 3 ^ k := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    split_ifs <;> omega

private lemma mem_U3_half3_b31 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) :
    half3 k u ∈ U3 k := by
  rw [mem_U3_iff_b31] at hu ⊢
  refine ⟨half3_lt_b31 hu.1, ?_⟩
  intro hz
  have h1 := dbl3_half3_b31 hu.1
  have h3d : 3 ∣ 3 ^ k := ⟨3 ^ (k - 1), pow_three_succ_pred_b31 hk⟩
  have h2 : (2 * half3 k u) % 3 = u % 3 := by
    calc (2 * half3 k u) % 3
        = (dbl3 k (half3 k u)) % 3 := (Nat.mod_mod_of_dvd _ h3d).symm
      _ = u % 3 := by rw [h1]
  have hzero : (2 * half3 k u) % 3 = 0 := by omega
  exact hu.2 (h2.symm.trans hzero)

private lemma sum_U3_dbl3_b31 {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ U3 k, f (dbl3 k u) = ∑ u ∈ U3 k, f u := by
  refine Finset.sum_bij (fun u _ => dbl3 k u) (fun u hu => mem_U3_dbl3_b31 hk hu) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    have := congrArg (half3 k) hab
    rwa [half3_dbl3_b31 (mem_U3_iff_b31.1 ha).1, half3_dbl3_b31 (mem_U3_iff_b31.1 hb).1] at this
  · intro v hv
    exact ⟨half3 k v, mem_U3_half3_b31 hk hv, dbl3_half3_b31 (mem_U3_iff_b31.1 hv).1⟩

private lemma oddBase3_mem_U3_b31 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    oddBase3 k u ∈ U3 (k - 1) := by
  rw [mem_Act3_iff_b31] at hu
  rw [mem_U3_iff_b31]
  refine ⟨Nat.mod_lt _ (pow_three_pos_b31 _), ?_⟩
  have h3p : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := pow_three_succ_pred_b31 (by omega)
  have hmod : oddBase3 k u % 3 = ((2 * u - 1) / 3) % 3 := by
    unfold oddBase3
    exact Nat.mod_mod_of_dvd _ ⟨3 ^ (k - 2), h3p⟩
  rw [hmod]
  omega

private lemma parentAct3_mem_Act3_b31 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 k) :
    parentAct3 k v ∈ Act3 k := by
  have h3k : 3 ^ k = 9 * 3 ^ (k - 2) := by
    have h1 : k = 2 + (k - 2) := by omega
    conv_lhs => rw [h1, pow_add]; norm_num
  have hv' := mem_U3_iff_b31.1 hv
  have h3v1_mem : (3 * v + 1) % 3 ^ k ∈ U3 k := by
    rw [mem_U3_iff_b31]
    refine ⟨Nat.mod_lt _ (pow_three_pos_b31 k), ?_⟩
    have hmod : (3 * v + 1) % 3 ^ k % 3 = (3 * v + 1) % 3 :=
      Nat.mod_mod_of_dvd _ ⟨3 ^ (k - 1), pow_three_succ_pred_b31 (by omega)⟩
    rw [hmod]; omega
  have hpa_U := mem_U3_half3_b31 (by omega) h3v1_mem
  have hdbl : dbl3 k (parentAct3 k v) = (3 * v + 1) % 3 ^ k :=
    dbl3_half3_b31 (Nat.mod_lt _ (pow_three_pos_b31 k))
  have hmod9 : (2 * parentAct3 k v) % 9 = (3 * v + 1) % 9 := by
    have h1 : (2 * parentAct3 k v) % 3 ^ k % 9 = (2 * parentAct3 k v) % 9 :=
      Nat.mod_mod_of_dvd _ ⟨3 ^ (k - 2), h3k⟩
    have h2 : (3 * v + 1) % 3 ^ k % 9 = (3 * v + 1) % 9 :=
      Nat.mod_mod_of_dvd _ ⟨3 ^ (k - 2), h3k⟩
    rw [← h1, ← h2]
    exact congrArg (· % 9) hdbl
  rw [mem_Act3_iff_b31]
  refine ⟨(mem_U3_iff_b31.1 hpa_U).1, ?_⟩
  omega

private lemma parentAct3_mod_eq_b31 {k v : ℕ} (hk : 2 ≤ k) :
    parentAct3 k (v % 3 ^ (k - 1)) = parentAct3 k v := by
  unfold parentAct3
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b31 (by omega)
  have h : (3 * (v % 3 ^ (k - 1)) + 1) % 3 ^ k = (3 * v + 1) % 3 ^ k := by
    have hq : v = 3 ^ (k - 1) * (v / 3 ^ (k - 1)) + v % 3 ^ (k - 1) := (Nat.div_add_mod v _).symm
    conv_rhs => rw [hq]
    rw [show 3 * (3 ^ (k - 1) * (v / 3 ^ (k - 1)) + v % 3 ^ (k - 1)) + 1 =
      3 ^ k * (v / 3 ^ (k - 1)) + (3 * (v % 3 ^ (k - 1)) + 1) by rw [h3k]; ring]
    rw [Nat.mul_add_mod]
  rw [h]

private lemma oddBase3_parentAct3_b31 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 (k - 1)) :
    oddBase3 k (parentAct3 k v) = v := by
  have hv' := mem_U3_iff_b31.1 hv
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b31 (by omega)
  have h3v1_lt : 3 * v + 1 < 3 ^ k := by omega
  have h3v1_mem : (3 * v + 1) % 3 ^ k ∈ U3 k := by
    rw [mem_U3_iff_b31, Nat.mod_eq_of_lt h3v1_lt]
    exact ⟨h3v1_lt, by omega⟩
  have hdbl : dbl3 k (parentAct3 k v) = 3 * v + 1 := by
    rw [show 3 * v + 1 = (3 * v + 1) % 3 ^ k from (Nat.mod_eq_of_lt h3v1_lt).symm]
    exact dbl3_half3_b31 (Nat.mod_lt _ (pow_three_pos_b31 k))
  have hpa_lt : parentAct3 k v < 3 ^ k := (mem_U3_iff_b31.1 (mem_U3_half3_b31 (by omega) h3v1_mem)).1
  have hpa_pos : 1 ≤ parentAct3 k v := by
    by_contra h0
    have hz : parentAct3 k v = 0 := by omega
    rw [hz] at hdbl
    simp [dbl3] at hdbl
  unfold dbl3 at hdbl
  unfold oddBase3
  have hcase : 2 * parentAct3 k v = 3 * v + 1 ∨ 2 * parentAct3 k v = 3 ^ k + (3 * v + 1) := by
    by_cases hlt : 2 * parentAct3 k v < 3 ^ k
    · left; rwa [Nat.mod_eq_of_lt hlt] at hdbl
    · right
      have hlt2 : 2 * parentAct3 k v - 3 ^ k < 3 ^ k := by omega
      have hmod : (2 * parentAct3 k v) % 3 ^ k = 2 * parentAct3 k v - 3 ^ k := by
        have h1 : 2 * parentAct3 k v = (2 * parentAct3 k v - 3 ^ k) + 3 ^ k := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod] at hdbl
      omega
  rcases hcase with h0 | h1
  · rw [show 2 * parentAct3 k v - 1 = 3 * v by omega,
      Nat.mul_div_right _ (by norm_num), Nat.mod_eq_of_lt hv'.1]
  · rw [show 2 * parentAct3 k v - 1 = 3 * (3 ^ (k - 1) + v) by rw [h1, h3k]; omega,
      Nat.mul_div_right _ (by norm_num), Nat.add_mod_left, Nat.mod_eq_of_lt hv'.1]

private lemma parentAct3_oddBase3_b31 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    parentAct3 k (oddBase3 k u) = u := by
  have hu' := mem_Act3_iff_b31.1 hu
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b31 (by omega)
  have hu_U : u ∈ U3 k := (Finset.mem_filter.1 hu).1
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
  exact half3_dbl3_b31 hu'.1

private lemma sum_Act3_oddBase3_b31 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ Act3 k, f (oddBase3 k u) = ∑ v ∈ U3 (k - 1), f v := by
  refine Finset.sum_bij (fun u _ => oddBase3 k u) (fun u hu => oddBase3_mem_U3_b31 hk hu) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    have := congrArg (parentAct3 k) hab
    rwa [parentAct3_oddBase3_b31 hk ha, parentAct3_oddBase3_b31 hk hb] at this
  · intro v hv
    have hv_U3k : v ∈ U3 k := by
      rw [mem_U3_iff_b31] at hv ⊢
      have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b31 (by omega)
      exact ⟨by omega, hv.2⟩
    exact ⟨parentAct3 k v, parentAct3_mem_Act3_b31 hk hv_U3k, oddBase3_parentAct3_b31 hk hv⟩

private lemma card_Act3_eq_b31 {k : ℕ} (hk : 2 ≤ k) : (Act3 k).card = (U3 (k - 1)).card := by
  have h := sum_Act3_oddBase3_b31 hk (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private lemma card_U3_eq_three_mul_Act3_b31 {k : ℕ} (hk : 2 ≤ k) :
    ((U3 k).card : ℝ) = 3 * ((Act3 k).card : ℝ) := by
  rw [card_Act3_eq_b31 hk, card_U3_eq_b31 (by omega), card_U3_eq_b31 (by omega)]
  have hpow : 3 ^ (k - 1) = 3 * 3 ^ (k - 1 - 1) := pow_three_succ_pred_b31 (by omega)
  rw [hpow]
  push_cast
  ring

private lemma hGen_pos_b31 {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) : 0 < hGen q γ := by
  unfold hGen
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h1 : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < ((q : ℝ) / 2) ^ γ / (q : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (div_pos hq_pos (by norm_num)) _) hq_pos
  linarith

private lemma h3_pos_b31 (γ : ℝ) : 0 < h3 γ := hGen_pos_b31 (by omega) γ

private lemma perronZ_pos_b31 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < perronZ γ L u :=
  universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.1
    L γ hL u hu

private lemma perronZ_eigen_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    Aunif3 L γ (perronZ γ L) u = h3 γ * perronZ γ L u :=
  (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).1 u hu

private lemma perronZ_mean_one_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, perronZ γ L u = 1 :=
  (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).2.1

private lemma perronZ_sum_eq_card_b31 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    ∑ u ∈ U3 L, perronZ γ L u = ((U3 L).card : ℝ) := by
  by_cases hL2 : 2 ≤ L
  · have hm := perronZ_mean_one_b31 hL2 γ
    have hc : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 hL)
    field_simp [hc] at hm
    linarith
  · have hL1 : L = 1 := by omega
    subst hL1
    have hU1 : U3 1 = {1, 2} := by decide
    rw [hU1]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.card_pair (by decide : (1 : ℕ) ≠ 2),
      perronZ]
    have hpos : 0 < (2 : ℝ) ^ (-γ) + h3 γ := by
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-γ), h3_pos_b31 γ]
    have hne : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt hpos
    norm_num
    field_simp [hne]

private lemma coarseProj_perronZ_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {v : ℕ} (hv : v ∈ U3 (L - 1)) :
    coarseProj L (perronZ γ L) v = perronZ γ (L - 1) v :=
  (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).2.2.1 v hv

private lemma arithMean3_oddLift3_perronZ_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ Act3 L) :
    arithMean3 (perronZ γ L (oddLift3 L u 0))
               (perronZ γ L (oddLift3 L u 1))
               (perronZ γ L (oddLift3 L u 2)) = perronZ γ (L - 1) (oddBase3 L u) := by
  have hv := oddBase3_mem_U3_b31 hL hu
  have hcp := coarseProj_perronZ_b31 hL γ hv
  unfold coarseProj at hcp
  have hv_mod : oddBase3 L u % 3 ^ (L - 1) = oddBase3 L u :=
    Nat.mod_eq_of_lt (mem_U3_iff_b31.1 hv).1
  rw [hv_mod, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hcp
  unfold arithMean3 oddLift3
  linarith

private lemma perronZ_step_rec_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    h3 γ * perronZ γ L u =
      (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) +
        if u % 9 = 2 ∨ u % 9 = 8 then
          ((3 : ℝ) / 2) ^ γ * perronZ γ (L - 1) (oddBase3 L u)
        else 0 := by
  have heig := (perronZ_eigen_b31 hL γ hu).symm
  rw [heig]
  unfold Aunif3
  split_ifs with hact
  · have huA : u ∈ Act3 L := mem_Act3_iff_b31.2 ⟨(mem_U3_iff_b31.1 hu).1, hact⟩
    have hm := arithMean3_oddLift3_perronZ_b31 hL γ huA
    unfold arithMean3 at hm
    have hsum : ∑ j ∈ Finset.range 3, perronZ γ L (oddLift3 L u j) =
        3 * perronZ γ (L - 1) (oddBase3 L u) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      linarith
    rw [hsum]; ring
  · ring

private lemma p0_bounds_unit_b31 {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-γ) / h3 γ ∧ (2 : ℝ) ^ (-γ) / h3 γ ≤ 3 / 4 := by
  have hw2_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have hh3_pos : 0 < h3 γ := h3_pos_b31 γ
  have h3pow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ γ := Real.one_le_rpow (by norm_num) hγ0
  have h3pow_le : (3 : ℝ) ^ γ ≤ 3 := by
    calc (3 : ℝ) ^ γ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
      _ = 3 := Real.rpow_one 3
  have hrel : ((3 : ℝ) / 2) ^ γ = (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
  have hh3_eq : h3 γ = (2 : ℝ) ^ (-γ) * (1 + (3 : ℝ) ^ γ / 3) := by
    unfold h3 hGen; norm_num; rw [hrel]; ring
  rw [hh3_eq, div_mul_eq_div_div, div_self (ne_of_gt hw2_pos)]
  have hden_pos : 0 < 1 + (3 : ℝ) ^ γ / 3 := by linarith
  constructor
  · rw [le_div_iff₀ hden_pos]; linarith
  · rw [div_le_iff₀ hden_pos]; linarith

/-! ============================================================================================
    §1. Universal All-`q` Phase Transition Law `ρ_2^{(q)}(γ)`, Exact `3x + 1` Wavelet-`L^2`
        Energy Identity, & `mod 9` Doubling Dead-Time (`[LY3B]` + `[LZ3B]`)
    ============================================================================================ -/

private lemma pQ_formula_b31 {q : ℕ} (hq : 3 ≤ q) (γ : ℝ) :
    pQ q γ = 1 / (1 + (q : ℝ) ^ (1 - γ)) ∧ 0 < pQ q γ ∧ pQ q γ < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hw2_pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hq_pos _
  have hq_g_pos : (0 : ℝ) < (q : ℝ) ^ γ := Real.rpow_pos_of_pos hq_pos _
  have hrel : ((q : ℝ) / 2) ^ γ = (q : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
    rw [Real.div_rpow (le_of_lt hq_pos) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
  have hq_ratio : (q : ℝ) ^ γ / (q : ℝ) = ((q : ℝ) ^ (1 - γ))⁻¹ := by
    rw [Real.rpow_sub hq_pos, Real.rpow_one, inv_div]
  have hh_eq : hGen q γ = (2 : ℝ) ^ (-γ) * (1 + ((q : ℝ) ^ (1 - γ))⁻¹) := by
    unfold hGen; rw [hrel, mul_div_right_comm, hq_ratio]; ring
  have hden_pos : 0 < 1 + (q : ℝ) ^ (1 - γ) := by linarith
  have hp_eq : pQ q γ = 1 / (1 + (q : ℝ) ^ (1 - γ)) := by
    unfold pQ
    rw [hh_eq]
    have hw2_ne : (2 : ℝ) ^ (-γ) ≠ 0 := ne_of_gt hw2_pos
    have hq_ne : (q : ℝ) ^ (1 - γ) ≠ 0 := ne_of_gt hq_pow_pos
    have h1_ne : 1 + ((q : ℝ) ^ (1 - γ))⁻¹ ≠ 0 := by positivity
    have h2_ne : 1 + (q : ℝ) ^ (1 - γ) ≠ 0 := ne_of_gt hden_pos
    field_simp [hw2_ne, hq_ne, h1_ne, h2_ne]
    ring
  refine ⟨hp_eq, ?_, ?_⟩
  · rw [hp_eq]; positivity
  · rw [hp_eq, div_lt_one hden_pos]; linarith

private lemma rho2Q_formula_and_trichotomy_b31 {q : ℕ} (hq : 3 ≤ q) (γ : ℝ) :
    rho2Q q γ = (q : ℝ) / (1 + 2 * (q : ℝ) ^ (1 - γ)) ∧
    rho2Q q γ = rhoShell q γ ∧
    0 < rho2Q q γ ∧
    (rho2Q q γ < 1 ↔ γ < gammaCritQ q) ∧
    (rho2Q q γ = 1 ↔ γ = gammaCritQ q) ∧
    (1 < rho2Q q γ ↔ gammaCritQ q < γ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlog_q_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hqm1_pos : 0 < ((q : ℝ) - 1) / 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pow_pos : 0 < (q : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hq_pos _
  have hden_pos : 0 < 1 + 2 * (q : ℝ) ^ (1 - γ) := by linarith
  have hp := pQ_formula_b31 hq γ
  have hrho_eq : rho2Q q γ = (q : ℝ) / (1 + 2 * (q : ℝ) ^ (1 - γ)) := by
    unfold rho2Q
    rw [hp.1]
    have h1 : 1 + (q : ℝ) ^ (1 - γ) ≠ 0 := by linarith
    have h2 : 1 + 2 * (q : ℝ) ^ (1 - γ) ≠ 0 := ne_of_gt hden_pos
    have hsub : 2 - 1 / (1 + (q : ℝ) ^ (1 - γ)) = (1 + 2 * (q : ℝ) ^ (1 - γ)) / (1 + (q : ℝ) ^ (1 - γ)) := by
      field_simp [h1]; ring
    rw [hsub]
    field_simp [h1, h2]
  have hrho_shell : rho2Q q γ = rhoShell q γ := by
    have hs := exact_three_adic_haar_wavelet_bidiagonalization_fvar_and_rho_shell_law.2.2.2.2.2.2.2.1
      q hq γ
    rw [hrho_eq, hs]
    have hq_g_pos : 0 < (q : ℝ) ^ γ := Real.rpow_pos_of_pos hq_pos _
    have hpow1 : (q : ℝ) ^ (γ + 1) = (q : ℝ) ^ γ * (q : ℝ) := by
      rw [Real.rpow_add hq_pos, Real.rpow_one]
    have hpow2 : (q : ℝ) ^ (1 - γ) = (q : ℝ) / (q : ℝ) ^ γ := by
      rw [Real.rpow_sub hq_pos, Real.rpow_one]
    rw [hpow1, hpow2]
    have hqg_ne : (q : ℝ) ^ γ ≠ 0 := ne_of_gt hq_g_pos
    have hd1 : 2 * (q : ℝ) + (q : ℝ) ^ γ ≠ 0 := by linarith
    have hd2 : 1 + 2 * ((q : ℝ) / (q : ℝ) ^ γ) ≠ 0 := by positivity
    field_simp [hqg_ne, hd1, hd2]
    ring
  have hcrit_pow : (q : ℝ) ^ (1 - gammaCritQ q) = ((q : ℝ) - 1) / 2 := by
    unfold gammaCritQ
    rw [show 1 - (1 - Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)) =
      Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ) by ring]
    rw [Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ (ne_of_gt hlog_q_pos),
      Real.exp_log hqm1_pos]
  have hlt : rho2Q q γ < 1 ↔ γ < gammaCritQ q := by
    rw [hrho_eq, div_lt_one hden_pos]
    constructor
    · intro h
      have hgt : ((q : ℝ) - 1) / 2 < (q : ℝ) ^ (1 - γ) := by linarith
      rw [← hcrit_pow] at hgt
      have hexp : 1 - gammaCritQ q < 1 - γ := (Real.rpow_lt_rpow_left_iff hq_gt1).1 hgt
      linarith
    · intro h
      have hexp : 1 - gammaCritQ q < 1 - γ := by linarith
      have hgt : (q : ℝ) ^ (1 - gammaCritQ q) < (q : ℝ) ^ (1 - γ) :=
        Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hexp
      rw [hcrit_pow] at hgt
      linarith
  have hgt_iff : 1 < rho2Q q γ ↔ gammaCritQ q < γ := by
    rw [hrho_eq, one_lt_div hden_pos]
    constructor
    · intro h
      have hlt' : (q : ℝ) ^ (1 - γ) < ((q : ℝ) - 1) / 2 := by linarith
      rw [← hcrit_pow] at hlt'
      have hexp : 1 - γ < 1 - gammaCritQ q := (Real.rpow_lt_rpow_left_iff hq_gt1).1 hlt'
      linarith
    · intro h
      have hexp : 1 - γ < 1 - gammaCritQ q := by linarith
      have hlt' : (q : ℝ) ^ (1 - γ) < (q : ℝ) ^ (1 - gammaCritQ q) :=
        Real.rpow_lt_rpow_of_exponent_lt hq_gt1 hexp
      rw [hcrit_pow] at hlt'
      linarith
  have heq : rho2Q q γ = 1 ↔ γ = gammaCritQ q := by
    constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact ne_of_lt (hlt.2 h1) h
      · exact ne_of_gt (hgt_iff.2 h1) h
    · intro h
      subst h
      rw [hrho_eq, hcrit_pow]
      have hne : 1 + 2 * (((q : ℝ) - 1) / 2) ≠ 0 := by linarith
      field_simp [hne]
      ring
  exact ⟨hrho_eq, hrho_shell, by rw [hrho_eq]; positivity, hlt, heq, hgt_iff⟩

private lemma shellZ_rec_b31 {L : ℕ} (hL : 3 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    shellZ γ L u =
      (1 - pQ 3 γ) * shellZ γ L (dbl3 L u) +
        if u % 9 = 2 ∨ u % 9 = 8 then
          3 * pQ 3 γ * shellZ γ (L - 1) (oddBase3 L u)
        else 0 := by
  have hu' := mem_U3_iff_b31.1 hu
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b31 (by omega)
  have h3Lm1 : 3 ^ (L - 1) = 3 * 3 ^ (L - 2) := pow_three_succ_pred_b31 (by omega)
  have h9_dvd : 9 ∣ 3 ^ (L - 1) := by
    refine ⟨3 ^ (L - 3), ?_⟩
    have h : L - 1 = 2 + (L - 3) := by omega
    rw [h, pow_add]; norm_num
  have humod_U : u % 3 ^ (L - 1) ∈ U3 (L - 1) := by
    rw [mem_U3_iff_b31]
    refine ⟨Nat.mod_lt _ (pow_three_pos_b31 _), ?_⟩
    have hm : u % 3 ^ (L - 1) % 3 = u % 3 := Nat.mod_mod_of_dvd u ⟨3 ^ (L - 2), h3Lm1⟩
    rw [hm]; exact hu'.2
  have hdbl_mod : dbl3 L u % 3 ^ (L - 1) = dbl3 (L - 1) (u % 3 ^ (L - 1)) := by
    unfold dbl3
    have h1 : (2 * u) % 3 ^ L % 3 ^ (L - 1) = (2 * u) % 3 ^ (L - 1) :=
      Nat.mod_mod_of_dvd _ ⟨3, by rw [h3L]; ring⟩
    rw [h1]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmod9 : (u % 3 ^ (L - 1)) % 9 = u % 9 := Nat.mod_mod_of_dvd u h9_dvd
  have hrecL := perronZ_step_rec_b31 (by omega : 2 ≤ L) γ hu
  have hrecLm1 := perronZ_step_rec_b31 (by omega : 2 ≤ L - 1) γ humod_U
  have hh3_pos : 0 < h3 γ := h3_pos_b31 γ
  have hh3_ne : h3 γ ≠ 0 := ne_of_gt hh3_pos
  have hp_def : pQ 3 γ = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
    unfold pQ h3 hGen
    norm_num
    field_simp [hh3_ne]
    ring
  have h1mp : 1 - pQ 3 γ = (2 : ℝ) ^ (-γ) / h3 γ := by
    unfold pQ h3; ring
  have hsub : h3 γ * shellZ γ L u =
      (2 : ℝ) ^ (-γ) * shellZ γ L (dbl3 L u) +
        if u % 9 = 2 ∨ u % 9 = 8 then
          ((3 : ℝ) / 2) ^ γ * shellZ γ (L - 1) (oddBase3 L u)
        else 0 := by
    unfold shellZ
    rw [show L - 1 - 1 = L - 2 by omega] at hrecLm1 ⊢
    rw [mul_sub, hrecL, hrecLm1, ← hdbl_mod, hmod9]
    split_ifs with hact
    · have hob : oddBase3 L u % 3 ^ (L - 2) = oddBase3 (L - 1) (u % 3 ^ (L - 1)) := by
        unfold oddBase3
        rw [show L - 1 - 1 = L - 2 by omega]
        have h1 : ((2 * u - 1) / 3) % 3 ^ (L - 1) % 3 ^ (L - 2) =
            ((2 * u - 1) / 3) % 3 ^ (L - 2) :=
          Nat.mod_mod_of_dvd _ ⟨3, by rw [h3Lm1]; ring⟩
        rw [h1]
        set q := u / 3 ^ (L - 1)
        set r := u % 3 ^ (L - 1)
        have hu_eq : u = 3 ^ (L - 1) * q + r := (Nat.div_add_mod u _).symm
        have hr_pos : 1 ≤ 2 * r := by omega
        have h2u : 2 * u - 1 = 3 * (2 * q * 3 ^ (L - 2)) + (2 * r - 1) := by
          have : 2 * u = 3 * (2 * q * 3 ^ (L - 2)) + 2 * r := by
            rw [hu_eq, h3Lm1]; ring
          omega
        rw [h2u, Nat.mul_add_div (by norm_num : 0 < 3),
          show 2 * q * 3 ^ (L - 2) = 3 ^ (L - 2) * (2 * q) by ring, Nat.mul_add_mod]
      rw [hob]; ring
    · ring
  have hdiv := congrArg (· / h3 γ) hsub
  simp only [mul_div_cancel_left₀ _ hh3_ne] at hdiv
  rw [hdiv, h1mp, hp_def]
  split_ifs
  · field_simp [hh3_ne]
  · field_simp [hh3_ne]; ring

private lemma wavelet_l2_exact_identity_b31 {L : ℕ} (hL : 3 ≤ L) (γ : ℝ) :
    l2SqU3 L (shellZ γ L) =
      rho2Q 3 γ * l2SqU3 (L - 1) (shellZ γ (L - 1)) +
        (2 * (1 - pQ 3 γ) / (2 - pQ 3 γ)) *
          ((1 / ((Act3 L).card : ℝ)) *
            ∑ u ∈ Act3 L, shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u)) := by
  set p := pQ 3 γ
  have hp := pQ_formula_b31 (by omega : 3 ≤ 3) γ
  have hp_pos : 0 < p := hp.2.1
  have hp_lt1 : p < 1 := hp.2.2
  have hsq_pt : ∀ u ∈ U3 L,
      (shellZ γ L u) ^ 2 =
        (1 - p) ^ 2 * (shellZ γ L (dbl3 L u)) ^ 2 +
          if u % 9 = 2 ∨ u % 9 = 8 then
            9 * p ^ 2 * (shellZ γ (L - 1) (oddBase3 L u)) ^ 2 +
              6 * (1 - p) * p * (shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u))
          else 0 := by
    intro u hu
    rw [shellZ_rec_b31 hL γ hu]
    split_ifs <;> ring
  have hsum : ∑ u ∈ U3 L, (shellZ γ L u) ^ 2 =
      (1 - p) ^ 2 * (∑ u ∈ U3 L, (shellZ γ L u) ^ 2) +
        9 * p ^ 2 * (∑ v ∈ U3 (L - 1), (shellZ γ (L - 1) v) ^ 2) +
        6 * (1 - p) * p *
          (∑ u ∈ Act3 L, shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u)) := by
    have hfilt : ∑ u ∈ U3 L, (if u % 9 = 2 ∨ u % 9 = 8 then
          9 * p ^ 2 * (shellZ γ (L - 1) (oddBase3 L u)) ^ 2 +
            6 * (1 - p) * p * (shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u))
        else 0) =
        9 * p ^ 2 * (∑ v ∈ U3 (L - 1), (shellZ γ (L - 1) v) ^ 2) +
          6 * (1 - p) * p *
            (∑ u ∈ Act3 L, shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u)) := by
      have hf1 : ∑ u ∈ U3 L, (if u % 9 = 2 ∨ u % 9 = 8 then
            9 * p ^ 2 * (shellZ γ (L - 1) (oddBase3 L u)) ^ 2 +
              6 * (1 - p) * p * (shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u))
          else 0) =
          ∑ u ∈ Act3 L, (9 * p ^ 2 * (shellZ γ (L - 1) (oddBase3 L u)) ^ 2 +
              6 * (1 - p) * p * (shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u))) := by
        unfold Act3; rw [← Finset.sum_filter]
      rw [hf1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_Act3_oddBase3_b31 (by omega) (fun v => (shellZ γ (L - 1) v) ^ 2)]
    calc ∑ u ∈ U3 L, (shellZ γ L u) ^ 2
        = ∑ u ∈ U3 L, ((1 - p) ^ 2 * (shellZ γ L (dbl3 L u)) ^ 2 +
            if u % 9 = 2 ∨ u % 9 = 8 then
              9 * p ^ 2 * (shellZ γ (L - 1) (oddBase3 L u)) ^ 2 +
                6 * (1 - p) * p * (shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u))
            else 0) := Finset.sum_congr rfl hsq_pt
      _ = (1 - p) ^ 2 * (∑ u ∈ U3 L, (shellZ γ L (dbl3 L u)) ^ 2) +
            ∑ u ∈ U3 L, (if u % 9 = 2 ∨ u % 9 = 8 then
              9 * p ^ 2 * (shellZ γ (L - 1) (oddBase3 L u)) ^ 2 +
                6 * (1 - p) * p * (shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u))
            else 0) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (1 - p) ^ 2 * (∑ u ∈ U3 L, (shellZ γ L u) ^ 2) +
            9 * p ^ 2 * (∑ v ∈ U3 (L - 1), (shellZ γ (L - 1) v) ^ 2) +
            6 * (1 - p) * p *
              (∑ u ∈ Act3 L, shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u)) := by
          rw [sum_U3_dbl3_b31 (by omega) (fun u => (shellZ γ L u) ^ 2), hfilt]; ring
  have hcard_rel : ((U3 L).card : ℝ) = 3 * ((Act3 L).card : ℝ) :=
    card_U3_eq_three_mul_Act3_b31 (by omega)
  have hcard_act : ((Act3 L).card : ℝ) = ((U3 (L - 1)).card : ℝ) := by
    exact_mod_cast card_Act3_eq_b31 (by omega)
  have hcardA_pos : 0 < ((Act3 L).card : ℝ) := by
    rw [hcard_act]; exact card_U3_pos_b31 (by omega)
  have hcardU_ne : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 (by omega))
  have hcardA_ne : ((Act3 L).card : ℝ) ≠ 0 := ne_of_gt hcardA_pos
  have hcardP_ne : ((U3 (L - 1)).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 (by omega))
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have h2mp_ne : 2 - p ≠ 0 := by linarith
  set A := ∑ u ∈ U3 L, (shellZ γ L u) ^ 2
  set B := ∑ v ∈ U3 (L - 1), (shellZ γ (L - 1) v) ^ 2
  set C := ∑ u ∈ Act3 L, shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u)
  have hsub : p * (2 - p) * A = 9 * p ^ 2 * B + 6 * (1 - p) * p * C := by
    have h1 : p * (2 - p) = 1 - (1 - p) ^ 2 := by ring
    rw [h1]; linarith
  unfold l2SqU3 rho2Q
  change (1 / ((U3 L).card : ℝ)) * A =
    ((3 : ℕ) : ℝ) * p / (2 - p) * ((1 / ((U3 (L - 1)).card : ℝ)) * B) +
      2 * (1 - p) / (2 - p) * ((1 / ((Act3 L).card : ℝ)) * C)
  have h3cast : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3cast]
  have hdiv : p * (2 - p) * ((1 / ((U3 L).card : ℝ)) * A) =
      p * (2 - p) * (3 * p / (2 - p) * ((1 / ((U3 (L - 1)).card : ℝ)) * B) +
        2 * (1 - p) / (2 - p) * ((1 / ((Act3 L).card : ℝ)) * C)) := by
    have hL1 : p * (2 - p) * ((1 / ((U3 L).card : ℝ)) * A) =
        (9 * p ^ 2 * B + 6 * (1 - p) * p * C) / (3 * ((Act3 L).card : ℝ)) := by
      rw [← hcard_rel]
      have : p * (2 - p) * ((1 / ((U3 L).card : ℝ)) * A) = (p * (2 - p) * A) / ((U3 L).card : ℝ) := by ring
      rw [this, hsub]
    rw [hL1, ← hcard_act]
    field_simp [h2mp_ne, hcardA_ne]
    ring
  exact mul_left_cancel₀ (mul_ne_zero hp_ne h2mp_ne) hdiv

/-- **Theorem 1 (`[LY3B]` + `[LZ3B]` — Universal All-`q` Phase Transition Law `ρ_2^{(q)}(γ)`, Exact
Instantiations & Brutal `5x + 1`/`7x + 1` Falsification, Exact `3x + 1` Wavelet-`L^2` Energy
Identity, & `mod 9` Doubling Dead-Time)**:
1. For ALL `q ≥ 3` and ALL `γ : ℝ`:
   - `pQ q γ = 1 / (1 + q^{1 - γ}) ∈ (0, 1)`,
   - `rho2Q q γ = q / (1 + 2 q^{1 - γ}) = rhoShell q γ > 0`,
   - Exact phase transition trichotomy: `rho2Q q γ < 1 ↔ γ < gammaCritQ q`,
     `rho2Q q γ = 1 ↔ γ = gammaCritQ q`, and `1 < rho2Q q γ ↔ gammaCritQ q < γ`.
2. Exact instantiations & multi-`q` falsification:
   - `q = 3`: `gammaCritQ 3 = 1` (subcritical for ALL `γ < 1`, Tao Wall-1 criticality AT `γ = 1`!),
   - `q = 5`: `gammaCritQ 5 = 1 - log 2 / log 5`, `rho2Q 5 (9 / 20) < 1`, `1 < rho2Q 5 (3 / 5)`,
   - `q = 7`: `gammaCritQ 7 = 1 - log 3 / log 7`, `rho2Q 7 (2 / 5) < 1`, `1 < rho2Q 7 (1 / 2)`.
3. Exact `3x + 1` Wavelet-`L^2` Energy Identity (`∀ L ≥ 3, ∀ γ : ℝ`):
   `l2SqU3 L (shellZ γ L) = rho2Q 3 γ * l2SqU3 (L - 1) (shellZ γ (L - 1))`
   `+ (2 * (1 - pQ 3 γ) / (2 - pQ 3 γ)) * ((1 / |Act3 L|) * ∑_{u ∈ Act3 L} shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u))`,
   so nonpositive cross-covariance forces `l2SqU3 L (shellZ γ L) ≤ rho2Q 3 γ * l2SqU3 (L - 1) (shellZ γ (L - 1))`.
4. Exact `mod 9` Doubling Dead-Time (`∀ L ≥ 2, ∀ u ∈ Act3 L`):
   `dbl3 L u ∉ Act3 L`, and whenever `u % 9 = 8`, `dbl3 L u ∉ Act3 L ∧ dbl3 L (dbl3 L u) ∉ Act3 L ∧ dbl3 L (dbl3 L (dbl3 L u)) ∉ Act3 L`. -/
theorem universal_all_q_phase_transition_law_exact_wavelet_l2_identity_and_mod9_dead_time :
    (∀ (q : ℕ) (γ : ℝ), 3 ≤ q →
      pQ q γ = 1 / (1 + (q : ℝ) ^ (1 - γ)) ∧
      0 < pQ q γ ∧ pQ q γ < 1 ∧
      rho2Q q γ = (q : ℝ) / (1 + 2 * (q : ℝ) ^ (1 - γ)) ∧
      rho2Q q γ = rhoShell q γ ∧
      0 < rho2Q q γ ∧
      (rho2Q q γ < 1 ↔ γ < gammaCritQ q) ∧
      (rho2Q q γ = 1 ↔ γ = gammaCritQ q) ∧
      (1 < rho2Q q γ ↔ gammaCritQ q < γ)) ∧
    (gammaCritQ 3 = 1 ∧
      gammaCritQ 5 = 1 - Real.log 2 / Real.log 5 ∧
      rho2Q 5 (9 / 20) < 1 ∧ 1 < rho2Q 5 (3 / 5) ∧
      gammaCritQ 7 = 1 - Real.log 3 / Real.log 7 ∧
      rho2Q 7 (2 / 5) < 1 ∧ 1 < rho2Q 7 (1 / 2)) ∧
    (∀ (L : ℕ) (γ : ℝ), 3 ≤ L →
      l2SqU3 L (shellZ γ L) =
        rho2Q 3 γ * l2SqU3 (L - 1) (shellZ γ (L - 1)) +
          (2 * (1 - pQ 3 γ) / (2 - pQ 3 γ)) *
            ((1 / ((Act3 L).card : ℝ)) *
              ∑ u ∈ Act3 L, shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u)) ∧
      (∑ u ∈ Act3 L, shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u) ≤ 0 →
        l2SqU3 L (shellZ γ L) ≤ rho2Q 3 γ * l2SqU3 (L - 1) (shellZ γ (L - 1)))) ∧
    (∀ (L u : ℕ), 2 ≤ L → u ∈ Act3 L →
      dbl3 L u ∉ Act3 L ∧
      (u % 9 = 8 →
        dbl3 L u ∉ Act3 L ∧
        dbl3 L (dbl3 L u) ∉ Act3 L ∧
        dbl3 L (dbl3 L (dbl3 L u)) ∉ Act3 L)) ∧
    (∀ γ : ℝ,
      let p0 := (2 : ℝ) ^ (-γ) / h3 γ
      perronZ γ 1 1 = 2 * p0 / (1 + p0) ∧
      perronZ γ 1 2 = 2 / (1 + p0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q γ hq
    have hp := pQ_formula_b31 hq γ
    have hr := rho2Q_formula_and_trichotomy_b31 hq γ
    exact ⟨hp.1, hp.2.1, hp.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  · have hgc3 : gammaCritQ 3 = 1 := by
      unfold gammaCritQ; norm_num
    have hgc5 : gammaCritQ 5 = 1 - Real.log 2 / Real.log 5 := by
      unfold gammaCritQ; norm_num
    have hgc7 : gammaCritQ 7 = 1 - Real.log 3 / Real.log 7 := by
      unfold gammaCritQ; norm_num
    have h5_sub : rho2Q 5 (9 / 20) < 1 := by
      rw [(rho2Q_formula_and_trichotomy_b31 (by omega : 3 ≤ 5) (9 / 20)).1]
      push_cast
      have hden : 0 < 1 + 2 * (5 : ℝ) ^ (1 - (9 / 20 : ℝ)) := by positivity
      rw [div_lt_one hden]
      have hpow : (2 : ℝ) < (5 : ℝ) ^ (1 - (9 / 20 : ℝ)) := by
        have h1 : (2 : ℝ) ^ (20 : ℝ) < ((5 : ℝ) ^ ((11 : ℝ) / 20)) ^ (20 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
        have h2 : (2 : ℝ) < (5 : ℝ) ^ ((11 : ℝ) / 20) := by
          by_contra hle
          have hle' : (5 : ℝ) ^ ((11 : ℝ) / 20) ≤ 2 := le_of_not_gt hle
          have h3' := Real.rpow_le_rpow (by positivity) hle' (by norm_num : (0 : ℝ) ≤ 20)
          linarith
        have h11 : 1 - (9 / 20 : ℝ) = 11 / 20 := by norm_num
        rwa [h11]
      linarith
    have h5_sup : 1 < rho2Q 5 (3 / 5) := by
      rw [(rho2Q_formula_and_trichotomy_b31 (by omega : 3 ≤ 5) (3 / 5)).1]
      push_cast
      have hden : 0 < 1 + 2 * (5 : ℝ) ^ (1 - (3 / 5 : ℝ)) := by positivity
      rw [one_lt_div hden]
      have hpow : (5 : ℝ) ^ (1 - (3 / 5 : ℝ)) < 2 := by
        have h1 : ((5 : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℝ) < (2 : ℝ) ^ (5 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
        have h2 : (5 : ℝ) ^ ((2 : ℝ) / 5) < 2 := by
          by_contra hle
          have hle' : (2 : ℝ) ≤ (5 : ℝ) ^ ((2 : ℝ) / 5) := le_of_not_gt hle
          have h3' := Real.rpow_le_rpow (by norm_num) hle' (by norm_num : (0 : ℝ) ≤ 5)
          linarith
        have h25 : 1 - (3 / 5 : ℝ) = 2 / 5 := by norm_num
        rwa [h25]
      linarith
    have h7_sub : rho2Q 7 (2 / 5) < 1 := by
      rw [(rho2Q_formula_and_trichotomy_b31 (by omega : 3 ≤ 7) (2 / 5)).1]
      push_cast
      have hden : 0 < 1 + 2 * (7 : ℝ) ^ (1 - (2 / 5 : ℝ)) := by positivity
      rw [div_lt_one hden]
      have hpow : (3 : ℝ) < (7 : ℝ) ^ (1 - (2 / 5 : ℝ)) := by
        have h1 : (3 : ℝ) ^ (5 : ℝ) < ((7 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
        have h2 : (3 : ℝ) < (7 : ℝ) ^ ((3 : ℝ) / 5) := by
          by_contra hle
          have hle' : (7 : ℝ) ^ ((3 : ℝ) / 5) ≤ 3 := le_of_not_gt hle
          have h3' := Real.rpow_le_rpow (by positivity) hle' (by norm_num : (0 : ℝ) ≤ 5)
          linarith
        have h35 : 1 - (2 / 5 : ℝ) = 3 / 5 := by norm_num
        rwa [h35]
      linarith
    have h7_sup : 1 < rho2Q 7 (1 / 2) := by
      rw [(rho2Q_formula_and_trichotomy_b31 (by omega : 3 ≤ 7) (1 / 2)).1]
      push_cast
      have hden : 0 < 1 + 2 * (7 : ℝ) ^ (1 - (1 / 2 : ℝ)) := by positivity
      rw [one_lt_div hden]
      have hpow : (7 : ℝ) ^ (1 - (1 / 2 : ℝ)) < 3 := by
        have h1 : ((7 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) < (3 : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
        have h2 : (7 : ℝ) ^ ((1 : ℝ) / 2) < 3 := by
          by_contra hle
          have hle' : (3 : ℝ) ≤ (7 : ℝ) ^ ((1 : ℝ) / 2) := le_of_not_gt hle
          have h3' := Real.rpow_le_rpow (by norm_num) hle' (by norm_num : (0 : ℝ) ≤ 2)
          linarith
        have h12 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
        rwa [h12]
      linarith
    exact ⟨hgc3, hgc5, h5_sub, h5_sup, hgc7, h7_sub, h7_sup⟩
  · intro L γ hL
    have hid := wavelet_l2_exact_identity_b31 hL γ
    refine ⟨hid, fun hcov => ?_⟩
    rw [hid]
    have hp := pQ_formula_b31 (by omega : 3 ≤ 3) γ
    have hc1 : 0 ≤ 2 * (1 - pQ 3 γ) / (2 - pQ 3 γ) := by
      apply div_nonneg <;> linarith [hp.2.1, hp.2.2]
    have hc2 : 0 ≤ (1 : ℝ) / ((Act3 L).card : ℝ) := by positivity
    have hterm : (2 * (1 - pQ 3 γ) / (2 - pQ 3 γ)) *
        ((1 / ((Act3 L).card : ℝ)) *
          ∑ u ∈ Act3 L, shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc1 (mul_nonpos_of_nonneg_of_nonpos hc2 hcov)
    linarith
  · intro L u hL hu
    have h9dvd : 9 ∣ 3 ^ L := by
      refine ⟨3 ^ (L - 2), ?_⟩
      have h : L = 2 + (L - 2) := by omega
      rw [h, pow_add]; norm_num
    have hdbl_mod9 : ∀ x : ℕ, dbl3 L x % 9 = (2 * x) % 9 := fun x => by
      unfold dbl3
      exact Nat.mod_mod_of_dvd (2 * x) h9dvd
    have hu9 := (mem_Act3_iff_b31.1 hu).2
    have h1 : dbl3 L u ∉ Act3 L := by
      intro hmem
      have hm := (mem_Act3_iff_b31.1 hmem).2
      rw [hdbl_mod9] at hm
      omega
    refine ⟨h1, fun hu8 => ⟨h1, ?_, ?_⟩⟩
    · intro hmem
      have hm := (mem_Act3_iff_b31.1 hmem).2
      have h2m : dbl3 L (dbl3 L u) % 9 = 5 := by
        rw [hdbl_mod9, Nat.mul_mod, hdbl_mod9]; omega
      omega
    · intro hmem
      have hm := (mem_Act3_iff_b31.1 hmem).2
      have h2m : dbl3 L (dbl3 L u) % 9 = 5 := by
        rw [hdbl_mod9, Nat.mul_mod, hdbl_mod9]; omega
      have h3m : dbl3 L (dbl3 L (dbl3 L u)) % 9 = 1 := by
        rw [hdbl_mod9, Nat.mul_mod, h2m]
      omega
  · intro γ
    dsimp only
    have hh_pos := h3_pos_b31 γ
    have hh_ne : h3 γ ≠ 0 := ne_of_gt hh_pos
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
    have hsum_ne : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := by linarith
    have h1p_ne : 1 + (2 : ℝ) ^ (-γ) / h3 γ ≠ 0 := by positivity
    unfold perronZ
    norm_num
    constructor
    · field_simp [hh_ne, hsum_ne, h1p_ne]; ring
    · field_simp [hh_ne, hsum_ne, h1p_ne]; ring

/-! ============================================================================================
    §2. Unconditional `d_B ≤ C_H p_{act, B}` & `Z_μ > 1/5` Floor, `5`-Line `L^2(μ̂_z)`
        Cauchy–Schwarz Bridge, Exact Hilbert–Schmidt Variance Identity, & Super-Contraction
    ============================================================================================ -/

private lemma geomMean3_pos_b31 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < geomMean3 a b c := by
  unfold geomMean3
  exact Real.rpow_pos_of_pos (mul_pos (mul_pos ha hb) hc) _

private lemma geomMean3_le_arithMean3_b31 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    geomMean3 a b c ≤ arithMean3 a b c := by
  set x := a ^ ((1 : ℝ) / 3)
  set y := b ^ ((1 : ℝ) / 3)
  set z := c ^ ((1 : ℝ) / 3)
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hy : 0 < y := Real.rpow_pos_of_pos hb _
  have hz : 0 < z := Real.rpow_pos_of_pos hc _
  have hcube : ∀ t : ℝ, 0 < t → (t ^ ((1 : ℝ) / 3)) ^ 3 = t := fun t ht => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht)]
    norm_num
  have hgm : geomMean3 a b c = x * y * z := by
    unfold geomMean3
    rw [Real.mul_rpow (le_of_lt (mul_pos ha hb)) (le_of_lt hc),
      Real.mul_rpow (le_of_lt ha) (le_of_lt hb)]
  have ham : arithMean3 a b c = (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
    unfold arithMean3
    rw [hcube a ha, hcube b hb, hcube c hc]
  rw [hgm, ham]
  have hident : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by ring
  have hnn : 0 ≤ x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) := by
    rw [hident]; positivity
  linarith

private lemma mem_U3_oddLift3_b31 {L u : ℕ} (j : ℕ) (hL : 2 ≤ L)
    (hu : u ∈ Act3 L) (hj : j < 3) : oddLift3 L u j ∈ U3 L := by
  have hv := mem_U3_iff_b31.1 (oddBase3_mem_U3_b31 hL hu)
  have h3L := pow_three_succ_pred_b31 (by omega : 1 ≤ L)
  have h3p := pow_three_succ_pred_b31 (by omega : 1 ≤ L - 1)
  rw [mem_U3_iff_b31]
  unfold oddLift3
  refine ⟨by rw [h3L]; nlinarith [hv.1], ?_⟩
  rw [h3p, show oddBase3 L u + j * (3 * 3 ^ (L - 1 - 1)) =
    oddBase3 L u + 3 * (j * 3 ^ (L - 1 - 1)) by ring, Nat.add_mul_mod_self_left]
  exact hv.2

private lemma am_div_gm_harnack_bound_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {u : ℕ} (hu : u ∈ Act3 L) :
    let A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                        (perronZ γ L (oddLift3 L u 1))
                        (perronZ γ L (oddLift3 L u 2))
    let G := geomMean3 (perronZ γ L (oddLift3 L u 0))
                       (perronZ γ L (oddLift3 L u 1))
                       (perronZ γ L (oddLift3 L u 2))
    0 < A ∧ 0 < G ∧ 1 ≤ A / G ∧ A / G ≤ (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
  dsimp only
  set z0 := perronZ γ L (oddLift3 L u 0)
  set z1 := perronZ γ L (oddLift3 L u 1)
  set z2 := perronZ γ L (oddLift3 L u 2)
  set A := arithMean3 z0 z1 z2
  set G := geomMean3 z0 z1 z2
  have hz0 : 0 < z0 := perronZ_pos_b31 (by omega) γ (mem_U3_oddLift3_b31 0 hL hu (by omega))
  have hz1 : 0 < z1 := perronZ_pos_b31 (by omega) γ (mem_U3_oddLift3_b31 1 hL hu (by omega))
  have hz2 : 0 < z2 := perronZ_pos_b31 (by omega) γ (mem_U3_oddLift3_b31 2 hL hu (by omega))
  have hA_pos : 0 < A := by unfold A arithMean3; linarith
  have hG_pos : 0 < G := geomMean3_pos_b31 hz0 hz1 hz2
  have hG_le_A : G ≤ A := geomMean3_le_arithMean3_b31 hz0 hz1 hz2
  refine ⟨hA_pos, hG_pos, (one_le_div hG_pos).2 hG_le_A, ?_⟩
  have hharn := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope
  have hA_eq : A = perronZ γ (L - 1) (oddBase3 L u) := arithMean3_oddLift3_perronZ_b31 hL γ hu
  have hmod_lift : ∀ j < 3, oddLift3 L u j % 3 ^ (L - 1) = oddBase3 L u := fun j _ => by
    unfold oddLift3
    have hlt := (mem_U3_iff_b31.1 (oddBase3_mem_U3_b31 hL hu)).1
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hfr_b : ∀ j < 3, (2 / 7 : ℝ) ≤ perronZ γ L (oddLift3 L u j) / A ∧
      perronZ γ L (oddLift3 L u j) / A ≤ 11 / 7 := fun j hj => by
    have hmem := mem_U3_oddLift3_b31 j hL hu hj
    have hbd := hharn.2.2.1 γ L hγ1 hL (oddLift3 L u j) hmem
    have hfr_eq : fiberRatio γ L (oddLift3 L u j) = perronZ γ L (oddLift3 L u j) / A := by
      unfold fiberRatio; rw [hmod_lift j hj, hA_eq]
    rwa [hfr_eq] at hbd
  set t0 := z0 / A
  set t1 := z1 / A
  set t2 := z2 / A
  have ht0 := hfr_b 0 (by omega)
  have ht1 := hfr_b 1 (by omega)
  have ht2 := hfr_b 2 (by omega)
  have htsum : t0 + t1 + t2 = 3 := by
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hsum : z0 + z1 + z2 = 3 * A := by unfold A arithMean3; ring
    dsimp only [t0, t1, t2]
    field_simp [hA_ne]
    linarith
  have hprod_ge : (176 / 343 : ℝ) ≤ t0 * t1 * t2 := by
    have hpair : ∀ x y w : ℝ, 2 / 7 ≤ x → x ≤ 11 / 7 → 2 / 7 ≤ y → y ≤ 11 / 7 →
        2 / 7 ≤ w → w ≤ 11 / 7 → x + y + w = 3 → (176 / 343 : ℝ) ≤ x * y * w := by
      intro x y w hx0 hx1 hy0 hy1 hw0 hw1 hs
      by_cases hw8 : w ≤ 8 / 7
      · have hhi : (11 / 7 : ℝ) * (10 / 7 - w) ≤ x * y := by
          have : 0 ≤ (11 / 7 - x) * (11 / 7 - y) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        have hmul : (11 / 7 : ℝ) * (10 / 7 - w) * w ≤ x * y * w :=
          mul_le_mul_of_nonneg_right hhi (by linarith)
        have hfac : (11 / 7 : ℝ) * (10 / 7 - w) * w - 176 / 343 =
            (11 / 7 : ℝ) * (w - 2 / 7) * (8 / 7 - w) := by ring
        have hpos : 0 ≤ (11 / 7 : ℝ) * (w - 2 / 7) * (8 / 7 - w) := by nlinarith
        linarith
      · have hlo : (2 / 7 : ℝ) * (19 / 7 - w) ≤ x * y := by
          have : 0 ≤ (x - 2 / 7) * (y - 2 / 7) := mul_nonneg (by linarith) (by linarith)
          nlinarith
        have hmul : (2 / 7 : ℝ) * (19 / 7 - w) * w ≤ x * y * w :=
          mul_le_mul_of_nonneg_right hlo (by linarith)
        have hfac : (2 / 7 : ℝ) * (19 / 7 - w) * w - 176 / 343 =
            (2 / 7 : ℝ) * (w - 8 / 7) * (11 / 7 - w) := by ring
        have hpos : 0 ≤ (2 / 7 : ℝ) * (w - 8 / 7) * (11 / 7 - w) := by nlinarith
        linarith
    exact hpair t0 t1 t2 ht0.1 ht0.2 ht1.1 ht1.2 ht2.1 ht2.2 htsum
  have hcube_le : (A / G) ^ (3 : ℝ) ≤ 343 / 176 := by
    have hG3 : G ^ (3 : ℝ) = z0 * z1 * z2 := by
      unfold G geomMean3
      rw [← Real.rpow_mul (le_of_lt (mul_pos (mul_pos hz0 hz1) hz2))]
      norm_num
    rw [Real.div_rpow (le_of_lt hA_pos) (le_of_lt hG_pos), hG3]
    have hA3 : A ^ (3 : ℝ) = A * A * A := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hA3]
    have hprod_eq : z0 * z1 * z2 = (t0 * t1 * t2) * (A * A * A) := by
      dsimp only [t0, t1, t2]
      have hA_ne : A ≠ 0 := ne_of_gt hA_pos
      field_simp [hA_ne]
    rw [hprod_eq]
    have hposA3 : 0 < A * A * A := mul_pos (mul_pos hA_pos hA_pos) hA_pos
    have hposT : 0 < t0 * t1 * t2 := by linarith
    rw [div_le_iff₀ (mul_pos hposT hposA3)]
    nlinarith
  have h13 : ((A / G) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) ≤ (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) hcube_le (by norm_num)
  rw [← Real.rpow_mul (by positivity)] at h13
  norm_num at h13
  exact h13

private lemma pbDefect_exp_and_pActB_bound_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {u : ℕ} (hu : u ∈ U3 L) :
    0 ≤ pbDefect L γ (perronZ γ L) u ∧
    pbDefect L γ (perronZ γ L) u ≤ ((343 / 176 : ℝ) ^ ((1 : ℝ) / 3) - 1) * pActB γ L u ∧
    (u ∈ Act3 L →
      let A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                          (perronZ γ L (oddLift3 L u 1))
                          (perronZ γ L (oddLift3 L u 2))
      let G := geomMean3 (perronZ γ L (oddLift3 L u 0))
                         (perronZ γ L (oddLift3 L u 1))
                         (perronZ γ L (oddLift3 L u 2))
      Real.exp (pbDefect L γ (perronZ γ L) u) = 1 + pActB γ L u * (A / G - 1) ∧
      0 < pActB γ L u ∧ pActB γ L u < 1) := by
  have heig : ∀ w ∈ U3 L, bellmanOp L γ arithMean3 (perronZ γ L) w = h3 γ * perronZ γ L w := fun w hw => by
    have h := perronZ_eigen_b31 hL γ hw
    unfold bellmanOp
    unfold Aunif3 at h
    rw [← h]
    split_ifs with hact
    · unfold arithMean3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    · rfl
  have hpb := exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.1 hL γ
    (fun w hw => perronZ_pos_b31 (by omega) γ hw) heig
  have hd_nn : 0 ≤ pbDefect L γ (perronZ γ L) u := hpb.1 u hu
  have htot_pos : 0 < bellmanOp L γ geomMean3 (perronZ γ L) u := by
    unfold bellmanOp
    have h1 : 0 < (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (perronZ_pos_b31 (by omega) γ (mem_U3_dbl3_b31 (by omega) hu))
    split_ifs with hact
    · have huA : u ∈ Act3 L := mem_Act3_iff_b31.2 ⟨(mem_U3_iff_b31.1 hu).1, hact⟩
      have h2 : 0 < ((3 : ℝ) / 2) ^ γ * geomMean3 (perronZ γ L (oddLift3 L u 0))
          (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2)) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (am_div_gm_harnack_bound_b31 hL hγ1 huA).2.1
      linarith
    · linarith
  have hact_part : u ∈ Act3 L →
      let A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                          (perronZ γ L (oddLift3 L u 1))
                          (perronZ γ L (oddLift3 L u 2))
      let G := geomMean3 (perronZ γ L (oddLift3 L u 0))
                         (perronZ γ L (oddLift3 L u 1))
                         (perronZ γ L (oddLift3 L u 2))
      Real.exp (pbDefect L γ (perronZ γ L) u) = 1 + pActB γ L u * (A / G - 1) ∧
      0 < pActB γ L u ∧ pActB γ L u < 1 := by
    intro huA
    dsimp only
    set A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                        (perronZ γ L (oddLift3 L u 1))
                        (perronZ γ L (oddLift3 L u 2))
    set G := geomMean3 (perronZ γ L (oddLift3 L u 0))
                       (perronZ γ L (oddLift3 L u 1))
                       (perronZ γ L (oddLift3 L u 2))
    have hAG := am_div_gm_harnack_bound_b31 hL hγ1 huA
    have hcond := (mem_Act3_iff_b31.1 huA).2
    have hdb_pos : 0 < pbDoubleWeight L γ (perronZ γ L) u :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (perronZ_pos_b31 (by omega) γ (mem_U3_dbl3_b31 (by omega) hu))
    have hact_w : pbActWeight L γ (perronZ γ L) u = ((3 : ℝ) / 2) ^ γ * G := by
      unfold pbActWeight; simp only [hcond, ↓reduceIte]; rfl
    have hact_pos : 0 < pbActWeight L γ (perronZ γ L) u := by
      rw [hact_w]; exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hAG.2.1
    have htot_eq : bellmanOp L γ geomMean3 (perronZ γ L) u =
        pbDoubleWeight L γ (perronZ γ L) u + pbActWeight L γ (perronZ γ L) u := by
      unfold bellmanOp pbDoubleWeight pbActWeight; simp only [hcond, ↓reduceIte]
    have hnum_eq : h3 γ * perronZ γ L u =
        pbDoubleWeight L γ (perronZ γ L) u + ((3 : ℝ) / 2) ^ γ * A := by
      rw [← heig u hu]; unfold bellmanOp pbDoubleWeight; simp only [hcond, ↓reduceIte]; rfl
    have hexp_d : Real.exp (pbDefect L γ (perronZ γ L) u) =
        (h3 γ * perronZ γ L u) / bellmanOp L γ geomMean3 (perronZ γ L) u := by
      unfold pbDefect
      rw [Real.exp_sub, Real.exp_log (h3_pos_b31 γ),
        Real.exp_log (div_pos htot_pos (perronZ_pos_b31 (by omega) γ hu)), div_div_eq_mul_div]
    refine ⟨?_, ?_, ?_⟩
    · rw [hexp_d, hnum_eq, htot_eq]
      unfold pActB
      rw [htot_eq, hact_w]
      have hG_ne : G ≠ 0 := ne_of_gt hAG.2.1
      have hden_ne : pbDoubleWeight L γ (perronZ γ L) u + ((3 : ℝ) / 2) ^ γ * G ≠ 0 := by
        rw [← hact_w, ← htot_eq]; exact ne_of_gt htot_pos
      field_simp [hG_ne, hden_ne]
      ring
    · unfold pActB; exact div_pos hact_pos htot_pos
    · unfold pActB; rw [div_lt_one htot_pos, htot_eq]; linarith
  refine ⟨hd_nn, ?_, hact_part⟩
  by_cases hcond : u % 9 = 2 ∨ u % 9 = 8
  · have huA : u ∈ Act3 L := mem_Act3_iff_b31.2 ⟨(mem_U3_iff_b31.1 hu).1, hcond⟩
    have hpart := hact_part huA
    have hAG := am_div_gm_harnack_bound_b31 hL hγ1 huA
    have hlog := Real.log_le_sub_one_of_pos (Real.exp_pos (pbDefect L γ (perronZ γ L) u))
    rw [Real.log_exp, hpart.1] at hlog
    have hmul : pActB γ L u * (arithMean3 (perronZ γ L (oddLift3 L u 0))
        (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2)) /
      geomMean3 (perronZ γ L (oddLift3 L u 0))
        (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2)) - 1) ≤
      ((343 / 176 : ℝ) ^ ((1 : ℝ) / 3) - 1) * pActB γ L u := by
      have hle : arithMean3 (perronZ γ L (oddLift3 L u 0))
          (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2)) /
        geomMean3 (perronZ γ L (oddLift3 L u 0))
          (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2)) - 1 ≤
        (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) - 1 := by linarith [hAG.2.2.2]
      nlinarith [hpart.2.1]
    linarith
  · have hd0 : pbDefect L γ (perronZ γ L) u = 0 := hpb.2.1 u hu hcond
    have hp0 : pActB γ L u = 0 := by
      unfold pActB pbActWeight; simp only [hcond, ↓reduceIte, zero_div]
    rw [hd0, hp0, mul_zero]

private lemma cH_lt_quarter_b31 :
    (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) - 1 < 1 / 4 := by
  have h1 : ((343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) < (5 / 4 : ℝ) ^ (3 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) < 5 / 4 := by
    by_contra hle
    have hle' : (5 / 4 : ℝ) ≤ (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := le_of_not_gt hle
    have h3' := Real.rpow_le_rpow (by norm_num) hle' (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  linarith

private lemma piZ_pActT_eq_one_sub_p0_mul_piHatZ_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ)
    {u : ℕ} (hu : u ∈ Act3 L) :
    piZ γ L u * pActT γ L u = (1 - (2 : ℝ) ^ (-γ) / h3 γ) * piHatZ γ L u := by
  have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
  have hcond := (mem_Act3_iff_b31.1 hu).2
  have hz_ne : perronZ γ L u ≠ 0 := ne_of_gt (perronZ_pos_b31 (by omega) γ huU)
  have hh_ne : h3 γ ≠ 0 := ne_of_gt (h3_pos_b31 γ)
  have hcard_ne : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 (by omega))
  have h1mp0 : 1 - (2 : ℝ) ^ (-γ) / h3 γ = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
    unfold h3 hGen; norm_num; field_simp [hh_ne]; ring
  unfold piZ pActT piHatZ
  simp only [hcond, ↓reduceIte]
  rw [arithMean3_oddLift3_perronZ_b31 hL γ hu, h1mp0]
  field_simp [hz_ne, hh_ne, hcard_ne]

private lemma sum_Act3_piHatZ_eq_one_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    ∑ u ∈ Act3 L, piHatZ γ L u = 1 := by
  unfold piHatZ
  rw [← Finset.sum_div, ← Finset.mul_sum,
    sum_Act3_oddBase3_b31 hL (fun v => perronZ γ (L - 1) v),
    perronZ_sum_eq_card_b31 (by omega) γ,
    card_U3_eq_three_mul_Act3_b31 hL, card_Act3_eq_b31 hL]
  have hc : ((U3 (L - 1)).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 (by omega))
  field_simp [hc]

private lemma piHatZ_pos_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ Act3 L) :
    0 < piHatZ γ L u := by
  unfold piHatZ
  exact div_pos (mul_pos (by norm_num) (perronZ_pos_b31 (by omega) γ (oddBase3_mem_U3_b31 hL hu)))
    (card_U3_pos_b31 (by omega))

private lemma muZ_pos_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {u : ℕ} (hu : u ∈ Act3 L) : 0 < muZ γ L u := by
  unfold muZ piZ
  have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
  have hpB := (pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu
  exact mul_pos (div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega))) hpB.2.1

private lemma pActB_ge_pActT_div_harnack_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {u : ℕ} (hu : u ∈ Act3 L) :
    pActT γ L u / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) ≤ pActB γ L u := by
  have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
  have hcond := (mem_Act3_iff_b31.1 hu).2
  have hAG := am_div_gm_harnack_bound_b31 hL hγ1 hu
  set A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                      (perronZ γ L (oddLift3 L u 1))
                      (perronZ γ L (oddLift3 L u 2))
  set G := geomMean3 (perronZ γ L (oddLift3 L u 0))
                     (perronZ γ L (oddLift3 L u 1))
                     (perronZ γ L (oddLift3 L u 2))
  have htot_pos : 0 < bellmanOp L γ geomMean3 (perronZ γ L) u := by
    have hp := (pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu
    unfold pActB pbActWeight at hp
    simp only [hcond, ↓reduceIte] at hp
    have hnum : 0 < ((3 : ℝ) / 2) ^ γ * G := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hAG.2.1
    exact (div_pos_iff_of_pos_left hnum).1 hp.2.1
  have hexp_ge1 : 1 ≤ (h3 γ * perronZ γ L u) / bellmanOp L γ geomMean3 (perronZ γ L) u := by
    have hd := (pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).1
    have he := Real.one_le_exp hd
    unfold pbDefect at he
    rwa [Real.exp_sub, Real.exp_log (h3_pos_b31 γ),
      Real.exp_log (div_pos htot_pos (perronZ_pos_b31 (by omega) γ huU)), div_div_eq_mul_div] at he
  have hrat : pActB γ L u = (G / A) * ((h3 γ * perronZ γ L u) / bellmanOp L γ geomMean3 (perronZ γ L) u) *
      pActT γ L u := by
    unfold pActB pActT pbActWeight
    simp only [hcond, ↓reduceIte]
    change (((3 : ℝ) / 2) ^ γ * G) / bellmanOp L γ geomMean3 (perronZ γ L) u =
      (G / A) * ((h3 γ * perronZ γ L u) / bellmanOp L γ geomMean3 (perronZ γ L) u) *
        (((3 : ℝ) / 2) ^ γ * A / (h3 γ * perronZ γ L u))
    have hA_ne : A ≠ 0 := ne_of_gt hAG.1
    have htot_ne : bellmanOp L γ geomMean3 (perronZ γ L) u ≠ 0 := ne_of_gt htot_pos
    have hhz_ne : h3 γ * perronZ γ L u ≠ 0 :=
      ne_of_gt (mul_pos (h3_pos_b31 γ) (perronZ_pos_b31 (by omega) γ huU))
    field_simp [hA_ne, htot_ne, hhz_ne]
    rw [mul_assoc, mul_div_cancel_right₀ _ hhz_ne]
  have hpT_nn : 0 ≤ pActT γ L u := by
    unfold pActT; simp only [hcond, ↓reduceIte]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt hAG.1))
      (mul_nonneg (le_of_lt (h3_pos_b31 γ)) (le_of_lt (perronZ_pos_b31 (by omega) γ huU)))
  have hinv_le : 1 / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) ≤ G / A := by
    have hpos : 0 < A / G := div_pos hAG.1 hAG.2.1
    have h1 := one_div_le_one_div_of_le hpos hAG.2.2.2
    rwa [one_div_div] at h1
  rw [hrat]
  calc pActT γ L u / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)
      = (1 / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) * pActT γ L u := by ring
    _ ≤ (G / A) * pActT γ L u := mul_le_mul_of_nonneg_right hinv_le hpT_nn
    _ ≤ (G / A) * ((h3 γ * perronZ γ L u) / bellmanOp L γ geomMean3 (perronZ γ L) u) * pActT γ L u := by
        have hGA_nn : 0 ≤ G / A := le_of_lt (div_pos hAG.2.1 hAG.1)
        nlinarith [mul_nonneg hGA_nn hpT_nn]

private lemma muZMass_floor_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 - (2 : ℝ) ^ (-γ) / h3 γ) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) ≤ muZMass γ L ∧
    (1 / 5 : ℝ) < muZMass γ L ∧
    muZMass γ L ≤ 1 := by
  have hsum_ge : ∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) ≤
      muZMass γ L := by
    unfold muZMass muZ
    refine Finset.sum_le_sum fun u hu => ?_
    have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
    have hpi_nn : 0 ≤ piZ γ L u :=
      le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega)))
    exact mul_le_mul_of_nonneg_left (pActB_ge_pActT_div_harnack_b31 hL hγ1 hu) hpi_nn
  have hlhs_eq : ∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) =
      (1 - (2 : ℝ) ^ (-γ) / h3 γ) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hterm : ∀ u ∈ Act3 L,
        piZ γ L u * (pActT γ L u / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) =
        ((1 - (2 : ℝ) ^ (-γ) / h3 γ) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) * piHatZ γ L u := fun u hu => by
      have h := piZ_pActT_eq_one_sub_p0_mul_piHatZ_b31 hL γ hu
      calc piZ γ L u * (pActT γ L u / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3))
          = (piZ γ L u * pActT γ L u) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by ring
        _ = ((1 - (2 : ℝ) ^ (-γ) / h3 γ) * piHatZ γ L u) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by rw [h]
        _ = ((1 - (2 : ℝ) ^ (-γ) / h3 γ) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) * piHatZ γ L u := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Act3_piHatZ_eq_one_b31 hL γ, mul_one]
  rw [hlhs_eq] at hsum_ge
  have hp0 := p0_bounds_unit_b31 hγ0 hγ1
  have h1mp0 : (1 / 4 : ℝ) ≤ 1 - (2 : ℝ) ^ (-γ) / h3 γ := by linarith [hp0.2]
  have hcr : (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) < 5 / 4 := by linarith [cH_lt_quarter_b31]
  have hcr_pos : 0 < (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hgt_fifth : (1 / 5 : ℝ) < (1 - (2 : ℝ) ^ (-γ) / h3 γ) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [lt_div_iff₀ hcr_pos]; linarith
  have hle_one : muZMass γ L ≤ 1 := by
    unfold muZMass muZ
    calc ∑ u ∈ Act3 L, piZ γ L u * pActB γ L u
        ≤ ∑ u ∈ Act3 L, piZ γ L u := by
          refine Finset.sum_le_sum fun u hu => ?_
          have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
          have hpi_nn : 0 ≤ piZ γ L u :=
            le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega)))
          have hp_lt := (pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu
          nlinarith [hp_lt.2.2]
      _ ≤ ∑ u ∈ U3 L, piZ γ L u := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => ?_
          exact le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ hu) (card_U3_pos_b31 (by omega)))
      _ = 1 := by
          unfold piZ
          rw [← Finset.sum_div, perronZ_sum_eq_card_b31 (by omega) γ,
            div_self (ne_of_gt (card_U3_pos_b31 (by omega)))]
  exact ⟨hsum_ge, lt_of_lt_of_le hgt_fifth hsum_ge, hle_one⟩

private lemma muHatZ_prob_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∀ u ∈ Act3 L, 0 < muHatZ γ L u) ∧ ∑ u ∈ Act3 L, muHatZ γ L u = 1 := by
  have hm := (muZMass_floor_b31 hL hγ0 hγ1).2.1
  have hm_pos : 0 < muZMass γ L := by linarith
  refine ⟨fun u hu => div_pos (muZ_pos_b31 hL hγ1 hu) hm_pos, ?_⟩
  unfold muHatZ
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hm_pos)

private lemma opKL_linear_sum_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ) {v : ℕ} (hv : v ∈ U3 L) :
    opKL γ L f v = ∑ u ∈ Act3 L, opKL γ L (fun w => if w = u then 1 else 0) v * f u := by
  have hmem_iter : ∀ n : ℕ, (half3 L)^[n] v ∈ U3 L := fun n => by
    induction n with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact mem_U3_half3_b31 (by omega) ih
  have hA1_sum : ∀ w ∈ U3 L,
      opA1Q γ L f w = ∑ u ∈ Act3 L, opA1Q γ L (fun x => if x = u then 1 else 0) w * f u := by
    intro w hw
    have hpa : parentAct3 L w ∈ Act3 L := parentAct3_mem_Act3_b31 hL hw
    unfold opA1Q
    have hterm : ∀ u ∈ Act3 L,
        (((3 : ℝ) / 2) ^ γ / (3 * h3 γ)) *
          (geomMean3 (perronZ γ L (w % 3 ^ (L - 1) + 0 * 3 ^ (L - 1)))
                     (perronZ γ L (w % 3 ^ (L - 1) + 1 * 3 ^ (L - 1)))
                     (perronZ γ L (w % 3 ^ (L - 1) + 2 * 3 ^ (L - 1))) / perronZ γ L w) *
          Real.exp (pbDefect L γ (perronZ γ L) (parentAct3 L w)) *
          (if parentAct3 L w = u then (1 : ℝ) else 0) * f u =
        if u = parentAct3 L w then
          (((3 : ℝ) / 2) ^ γ / (3 * h3 γ)) *
            (geomMean3 (perronZ γ L (w % 3 ^ (L - 1) + 0 * 3 ^ (L - 1)))
                       (perronZ γ L (w % 3 ^ (L - 1) + 1 * 3 ^ (L - 1)))
                       (perronZ γ L (w % 3 ^ (L - 1) + 2 * 3 ^ (L - 1))) / perronZ γ L w) *
            Real.exp (pbDefect L γ (perronZ γ L) (parentAct3 L w)) * f (parentAct3 L w)
        else 0 := fun u _ => by
      by_cases h : u = parentAct3 L w
      · subst h; simp
      · have h' : parentAct3 L w ≠ u := Ne.symm h
        simp [h, h']
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Act3 L) (parentAct3 L w)]
    simp [hpa]
  unfold opKL
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set c0 : ℕ → ℝ := fun w => ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L w))
  set orbProd : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, c0 ((half3 L)^[j] v)
  have h1 : ∑ n ∈ Finset.range P, orbProd n * opA1Q γ L f ((half3 L)^[n] v) =
      ∑ u ∈ Act3 L, (∑ n ∈ Finset.range P, orbProd n *
        opA1Q γ L (fun x => if x = u then 1 else 0) ((half3 L)^[n] v)) * f u := by
    have hstep : ∀ n ∈ Finset.range P,
        orbProd n * opA1Q γ L f ((half3 L)^[n] v) =
        ∑ u ∈ Act3 L, (orbProd n * opA1Q γ L (fun x => if x = u then 1 else 0) ((half3 L)^[n] v)) * f u := by
      intro n _
      rw [hA1_sum _ (hmem_iter n), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

private lemma opKL_iter_linear_sum_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∀ (f : ℕ → ℝ) (v : ℕ), v ∈ U3 L →
      (opKL γ L)^[m] f v =
        ∑ u ∈ Act3 L, (opKL γ L)^[m] (fun w => if w = u then 1 else 0) v * f u := by
  induction m with
  | zero => omega
  | succ k ih =>
    intro f v hv
    cases k with
    | zero =>
      exact opKL_linear_sum_b31 hL γ f hv
    | succ r =>
      have hk1 : 1 ≤ r + 1 := by omega
      rw [Function.iterate_succ_apply', opKL_linear_sum_b31 hL γ ((opKL γ L)^[r + 1] f) hv]
      have hterm : ∀ w ∈ Act3 L,
          opKL γ L (fun x => if x = w then 1 else 0) v * (opKL γ L)^[r + 1] f w =
          ∑ u ∈ Act3 L, (opKL γ L (fun x => if x = w then 1 else 0) v *
            (opKL γ L)^[r + 1] (fun x => if x = u then 1 else 0) w) * f u := by
        intro w hw
        rw [ih hk1 f w (Finset.mem_filter.1 hw).1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      calc ∑ i ∈ Act3 L, opKL γ L (fun x => if x = i then 1 else 0) v *
              (opKL γ L)^[r + 1] (fun x => if x = u then 1 else 0) i
          = opKL γ L ((opKL γ L)^[r + 1] (fun x => if x = u then 1 else 0)) v :=
            (opKL_linear_sum_b31 hL γ ((opKL γ L)^[r + 1] (fun x => if x = u then 1 else 0)) hv).symm
        _ = (opKL γ L)^[r + 1 + 1] (fun w => if w = u then 1 else 0) v :=
            congrFun (Function.iterate_succ_apply' (opKL γ L) (r + 1) _).symm v

private lemma opKL_iter_const_mul_b31 {L : ℕ} (hL : 2 ≤ L) (γ c : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (f : ℕ → ℝ) {v : ℕ} (hv : v ∈ U3 L) :
    (opKL γ L)^[m] (fun u => c * f u) v = c * (opKL γ L)^[m] f v := by
  rw [opKL_iter_linear_sum_b31 hL γ m hm (fun u => c * f u) v hv,
    opKL_iter_linear_sum_b31 hL γ m hm f v hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by ring

private lemma opKL_iter_add_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (f g : ℕ → ℝ) {v : ℕ} (hv : v ∈ U3 L) :
    (opKL γ L)^[m] (fun u => f u + g u) v = (opKL γ L)^[m] f v + (opKL γ L)^[m] g v := by
  rw [opKL_iter_linear_sum_b31 hL γ m hm (fun u => f u + g u) v hv,
    opKL_iter_linear_sum_b31 hL γ m hm f v hv,
    opKL_iter_linear_sum_b31 hL γ m hm g v hv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => by ring

private lemma opKL_muHatZ_left_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : ℕ → ℝ) :
    ∑ v ∈ Act3 L, muHatZ γ L v * opKL γ L f v = ∑ u ∈ Act3 L, muHatZ γ L u * f u := by
  have hleft := (exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.2.1
    L γ hL hγ0 hγ1).2.1 f
  unfold muHatZ muZ
  have h1 : ∑ v ∈ Act3 L, piZ γ L v * pActB γ L v / muZMass γ L * opKL γ L f v =
      (∑ v ∈ Act3 L, (piZ γ L v * pActB γ L v) * opKL γ L f v) / muZMass γ L := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun v _ => by ring
  have h2 : ∑ u ∈ Act3 L, piZ γ L u * pActB γ L u / muZMass γ L * f u =
      (∑ u ∈ Act3 L, (piZ γ L u * pActB γ L u) * f u) / muZMass γ L := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u _ => by ring
  rw [h1, h2, hleft]

private lemma piB_act_mass_pos_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {πB : ℕ → ℝ} (hnn : ∀ u ∈ U3 L, 0 ≤ πB u) (hsum : ∑ u ∈ U3 L, πB u = 1)
    (hstat : ∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) :
    0 < ∑ u ∈ Act3 L, πB u * pActB γ L u := by
  have hterm_nn : ∀ u ∈ Act3 L, 0 ≤ πB u * pActB γ L u := fun u hu => by
    have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
    exact mul_nonneg (hnn u huU) (le_of_lt ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu).2.1)
  have hnn_sum : 0 ≤ ∑ u ∈ Act3 L, πB u * pActB γ L u := Finset.sum_nonneg hterm_nn
  rcases lt_or_eq_of_le hnn_sum with hpos | hzero
  · exact hpos
  · exfalso
    have hall0 : ∀ u ∈ Act3 L, πB u * pActB γ L u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).1 hzero.symm
    have hpi0_act : ∀ u ∈ Act3 L, πB u = 0 := fun u hu => by
      have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
      have hp_pos : 0 < pActB γ L u := ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu).2.1
      rcases mul_eq_zero.1 (hall0 u hu) with h1 | h2
      · exact h1
      · linarith
    have hfix := ((exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.2.1
      L γ hL hγ0 hγ1).2.2 πB hnn hsum hstat).1
    have hpi0_all : ∀ v ∈ U3 L, πB v = 0 := fun v hv => by
      have h1 := hfix 1 v hv
      simp only [Function.iterate_one] at h1
      rw [opKL_linear_sum_b31 hL γ (fun u => πB u / piZ γ L u) hv] at h1
      have hsum0 : ∑ u ∈ Act3 L, opKL γ L (fun w => if w = u then 1 else 0) v * (πB u / piZ γ L u) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [hpi0_act u hu, zero_div, mul_zero]
      rw [hsum0] at h1
      have hpiv_pos : 0 < piZ γ L v := div_pos (perronZ_pos_b31 (by omega) γ hv) (card_U3_pos_b31 (by omega))
      exact (div_eq_zero_iff.1 h1.symm).resolve_right (ne_of_gt hpiv_pos)
    have h01 : (0 : ℝ) = 1 := by
      rw [← hsum]
      exact (Finset.sum_eq_zero hpi0_all).symm
    norm_num at h01

private lemma hsSqKL_variance_and_contraction_b31 {L : ℕ} (hL : 2 ≤ L)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ hsSqKL γ L m ∧
    hsSqKL γ L m =
      (∑ v ∈ Act3 L, ∑ u ∈ Act3 L, muHatZ γ L v * muHatZ γ L u *
        ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u) ^ 2) -
      (∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v) ^ 2) ∧
    (∀ h : ℕ → ℝ, ∑ u ∈ Act3 L, muHatZ γ L u * h u = 0 →
      ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] h v) ^ 2 ≤
        hsSqKL γ L m * ∑ u ∈ Act3 L, muHatZ γ L u * (h u) ^ 2) := by
  have hmu := muHatZ_prob_b31 hL hγ0 hγ1
  have hhs_nn : 0 ≤ hsSqKL γ L m := by
    unfold hsSqKL
    refine Finset.sum_nonneg fun v hv => Finset.sum_nonneg fun u hu => ?_
    exact mul_nonneg (mul_nonneg (le_of_lt (hmu.1 v hv)) (le_of_lt (hmu.1 u hu))) (sq_nonneg _)
  have hrow_sum : ∀ v ∈ Act3 L,
      ∑ u ∈ Act3 L, muHatZ γ L u *
        ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u) =
      (opKL γ L)^[m] (fun _ => 1) v := fun v hv => by
    rw [opKL_iter_linear_sum_b31 hL γ m hm (fun _ => 1) v (Finset.mem_filter.1 hv).1]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [mul_div_cancel₀ _ (ne_of_gt (hmu.1 u hu)), mul_one]
  have hvar : hsSqKL γ L m =
      (∑ v ∈ Act3 L, ∑ u ∈ Act3 L, muHatZ γ L v * muHatZ γ L u *
        ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u) ^ 2) -
      (∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v) ^ 2) := by
    unfold hsSqKL
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    set c := (opKL γ L)^[m] (fun _ => 1) v
    have hinner : ∑ u ∈ Act3 L, muHatZ γ L v * muHatZ γ L u *
          ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c) ^ 2 =
        (∑ u ∈ Act3 L, muHatZ γ L v * muHatZ γ L u *
          ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u) ^ 2) -
        2 * muHatZ γ L v * c *
          (∑ u ∈ Act3 L, muHatZ γ L u *
            ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u)) +
        muHatZ γ L v * c ^ 2 * (∑ u ∈ Act3 L, muHatZ γ L u) := by
      have hexp : ∀ u ∈ Act3 L,
          muHatZ γ L v * muHatZ γ L u *
            ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c) ^ 2 =
          (muHatZ γ L v * muHatZ γ L u *
            ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u) ^ 2 -
          (2 * muHatZ γ L v * c) *
            (muHatZ γ L u * ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u))) +
          (muHatZ γ L v * c ^ 2) * muHatZ γ L u := fun u _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hinner, hrow_sum v hv, hmu.2]
    ring
  refine ⟨hhs_nn, hvar, ?_⟩
  intro h hh0
  have hpt : ∀ v ∈ Act3 L,
      ((opKL γ L)^[m] h v) ^ 2 ≤
        (∑ u ∈ Act3 L, muHatZ γ L u *
          ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u -
            (opKL γ L)^[m] (fun _ => 1) v) ^ 2) *
        (∑ u ∈ Act3 L, muHatZ γ L u * (h u) ^ 2) := by
    intro v hv
    set c := (opKL γ L)^[m] (fun _ => 1) v
    have hrepr : (opKL γ L)^[m] h v =
        ∑ u ∈ Act3 L,
          (Real.sqrt (muHatZ γ L u) *
            ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c)) *
          (Real.sqrt (muHatZ γ L u) * h u) := by
      rw [opKL_iter_linear_sum_b31 hL γ m hm h v (Finset.mem_filter.1 hv).1]
      have h1 : ∑ u ∈ Act3 L,
            (Real.sqrt (muHatZ γ L u) *
              ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c)) *
            (Real.sqrt (muHatZ γ L u) * h u) =
          (∑ u ∈ Act3 L, (opKL γ L)^[m] (fun w => if w = u then 1 else 0) v * h u) -
            c * (∑ u ∈ Act3 L, muHatZ γ L u * h u) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hmu_pos := hmu.1 u hu
        have hsq : Real.sqrt (muHatZ γ L u) * Real.sqrt (muHatZ γ L u) = muHatZ γ L u :=
          Real.mul_self_sqrt (le_of_lt hmu_pos)
        calc (Real.sqrt (muHatZ γ L u) *
              ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c)) *
            (Real.sqrt (muHatZ γ L u) * h u)
            = (Real.sqrt (muHatZ γ L u) * Real.sqrt (muHatZ γ L u)) *
              ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c) * h u := by ring
          _ = muHatZ γ L u *
              ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c) * h u := by rw [hsq]
          _ = (opKL γ L)^[m] (fun w => if w = u then 1 else 0) v * h u - c * (muHatZ γ L u * h u) := by
              have hne := ne_of_gt hmu_pos
              field_simp [hne]
      rw [h1, hh0, mul_zero, sub_zero]
    rw [hrepr]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Act3 L)
      (fun u => Real.sqrt (muHatZ γ L u) *
        ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c))
      (fun u => Real.sqrt (muHatZ γ L u) * h u)
    have hA : ∑ u ∈ Act3 L,
          (Real.sqrt (muHatZ γ L u) *
            ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c)) ^ 2 =
        ∑ u ∈ Act3 L, muHatZ γ L u *
          ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u - c) ^ 2 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hmu.1 u hu))]
    have hB : ∑ u ∈ Act3 L, (Real.sqrt (muHatZ γ L u) * h u) ^ 2 =
        ∑ u ∈ Act3 L, muHatZ γ L u * (h u) ^ 2 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hmu.1 u hu))]
    rwa [hA, hB] at hcs
  calc ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] h v) ^ 2
      ≤ ∑ v ∈ Act3 L, muHatZ γ L v *
          ((∑ u ∈ Act3 L, muHatZ γ L u *
            ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u -
              (opKL γ L)^[m] (fun _ => 1) v) ^ 2) *
          (∑ u ∈ Act3 L, muHatZ γ L u * (h u) ^ 2)) :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt v hv) (le_of_lt (hmu.1 v hv))
    _ = (∑ v ∈ Act3 L, muHatZ γ L v *
          ∑ u ∈ Act3 L, muHatZ γ L u *
            ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u -
              (opKL γ L)^[m] (fun _ => 1) v) ^ 2) *
        (∑ u ∈ Act3 L, muHatZ γ L u * (h u) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
    _ = hsSqKL γ L m * ∑ u ∈ Act3 L, muHatZ γ L u * (h u) ^ 2 := by
          congr 1
          unfold hsSqKL
          refine Finset.sum_congr rfl fun v _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring

/-- **Theorem 2 (`[LX3A]` — Unconditional `d_B ≤ C_H p_{act, B}` & `Z_μ > 1 / 5` Floor,
`5`-Line `L^2(μ̂_z)` Cauchy–Schwarz Defect Bridge, Exact Hilbert–Schmidt Variance Identity, &
`L^2(μ̂_z)` Super-Contraction Bound on `‖g_⊥‖_{L^2(μ̂_z)}`)**:
For EVERY `L ≥ 2` and EVERY `γ ∈ [0, 1]`:
1. **Unconditional `d_B ≤ C_H p_{act, B}` & `Z_μ > 1/5` Floor**:
   - Exact active-branch identity `exp(d_B(u)) = 1 + p_{act, B}(u) · (AM/GM - 1)`,
   - `0 ≤ d_B(u) ≤ ((343 / 176)^{1/3} - 1) · p_{act, B}(u)` with `(343 / 176)^{1/3} - 1 < 1 / 4`,
   - `muZMass γ L ≥ (1 - 2^{-γ} / h_3(γ)) / (343 / 176)^{1/3} > 1 / 5`,
   - `muHatZ` is a strictly positive probability distribution on `Act3 L` invariant on the left under `opKL`.
2. **`5`-Line `L^2(μ̂_z)` Cauchy–Schwarz Defect Bridge (ZERO `L^∞`, ZERO `r_L` outside `Act3 L`)**:
   For ANY probability distribution `π_B` on `U_3(L)` with `Z_B := ∑_{Act3 L} π_B · p_{act, B} > 0`,
   setting `g(u) := (π_B u / piZ γ L u) / (Z_B / muZMass γ L)` and `g_⊥(u) := g(u) - 1`:
   - `E_{μ̂_z}[g_⊥] = 0` and `E_{μ̂_z}[g^2] = 1 + E_{μ̂_z}[g_⊥^2]`,
   - `⟨π_B, d_B⟩ ≤ √(C_H / muZMass γ L) · √(1 + E_{μ̂_z}[g_⊥^2]) · √(⟨π_z, d_B⟩)`
     `≤ √(5 / 4) · √(1 + E_{μ̂_z}[g_⊥^2]) · √(⟨π_z, d_B⟩)`.
3. **Exact Hilbert–Schmidt Variance Identity & `L^2(μ̂_z)` Super-Contraction (ZERO matrices/SVD!)**:
   For EVERY `m ≥ 1`:
   - `0 ≤ hsSqKL γ L m = E_{v, u ~ μ̂_z}[(K_m(v, u) / μ̂_z(u))^2] - E_{v ~ μ̂_z}[(K_m 1 v)^2]`,
   - `∀ h` with `E_{μ̂_z}[h] = 0`, `E_{μ̂_z}[(K_m h)^2] ≤ hsSqKL γ L m · E_{μ̂_z}[h^2]`,
   - For EVERY stationary `π_B` of `pbKernelTrans γ L`: `0 < Z_B`, and whenever `hsSqKL γ L m < 1`:
     `√(E_{μ̂_z}[g_⊥^2]) ≤ √(E_{μ̂_z}[(K_m 1 - 1)^2]) / (1 - √(hsSqKL γ L m))`! -/
theorem unconditional_defect_pActB_bound_muZ_floor_five_line_L2_bridge_and_hilbert_schmidt_supercontraction :
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      ((343 / 176 : ℝ) ^ ((1 : ℝ) / 3) - 1 < 1 / 4) ∧
      (∀ u ∈ U3 L, 0 ≤ pbDefect L γ (perronZ γ L) u ∧
        pbDefect L γ (perronZ γ L) u ≤ ((343 / 176 : ℝ) ^ ((1 : ℝ) / 3) - 1) * pActB γ L u) ∧
      (∀ u ∈ Act3 L,
        let A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                            (perronZ γ L (oddLift3 L u 1))
                            (perronZ γ L (oddLift3 L u 2))
        let G := geomMean3 (perronZ γ L (oddLift3 L u 0))
                           (perronZ γ L (oddLift3 L u 1))
                           (perronZ γ L (oddLift3 L u 2))
        Real.exp (pbDefect L γ (perronZ γ L) u) = 1 + pActB γ L u * (A / G - 1)) ∧
      ((1 - (2 : ℝ) ^ (-γ) / h3 γ) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) ≤ muZMass γ L ∧
        (1 / 5 : ℝ) < muZMass γ L ∧ muZMass γ L ≤ 1) ∧
      ((∀ u ∈ Act3 L, 0 < muHatZ γ L u) ∧ ∑ u ∈ Act3 L, muHatZ γ L u = 1 ∧
        ∀ f : ℕ → ℝ, ∑ v ∈ Act3 L, muHatZ γ L v * opKL γ L f v =
          ∑ u ∈ Act3 L, muHatZ γ L u * f u)) ∧
    (∀ (L : ℕ) (γ : ℝ) (πB : ℕ → ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      (∀ u ∈ U3 L, 0 ≤ πB u) → (∑ u ∈ U3 L, πB u = 1) →
      let ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
      0 < ZB →
      let cr := ZB / muZMass γ L
      let gPerp := fun u => (πB u / piZ γ L u) / cr - 1
      let CH := (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) - 1
      (∑ u ∈ Act3 L, muHatZ γ L u * gPerp u = 0) ∧
      (∑ u ∈ Act3 L, muHatZ γ L u * ((πB u / piZ γ L u) / cr) ^ 2 =
        1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) ∧
      (∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        Real.sqrt (CH / muZMass γ L) *
          Real.sqrt (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) *
          Real.sqrt (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u)) ∧
      (∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        Real.sqrt (5 / 4) *
          Real.sqrt (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) *
          Real.sqrt (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u))) ∧
    (∀ (L m : ℕ) (γ : ℝ), 2 ≤ L → 1 ≤ m → 0 ≤ γ → γ ≤ 1 →
      0 ≤ hsSqKL γ L m ∧
      hsSqKL γ L m =
        (∑ v ∈ Act3 L, ∑ u ∈ Act3 L, muHatZ γ L v * muHatZ γ L u *
          ((opKL γ L)^[m] (fun w => if w = u then 1 else 0) v / muHatZ γ L u) ^ 2) -
        (∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v) ^ 2) ∧
      (∀ h : ℕ → ℝ, ∑ u ∈ Act3 L, muHatZ γ L u * h u = 0 →
        ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] h v) ^ 2 ≤
          hsSqKL γ L m * ∑ u ∈ Act3 L, muHatZ γ L u * (h u) ^ 2) ∧
      (∀ πB : ℕ → ℝ, (∀ u ∈ U3 L, 0 ≤ πB u) → (∑ u ∈ U3 L, πB u = 1) →
        (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) →
        let ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
        0 < ZB ∧
        (hsSqKL γ L m < 1 →
          let cr := ZB / muZMass γ L
          let gPerp := fun u => (πB u / piZ γ L u) / cr - 1
          Real.sqrt (∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) ≤
            Real.sqrt (∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v - 1) ^ 2) /
              (1 - Real.sqrt (hsSqKL γ L m))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L γ hL hγ0 hγ1
    have hfl := muZMass_floor_b31 hL hγ0 hγ1
    have hmu := muHatZ_prob_b31 hL hγ0 hγ1
    exact ⟨cH_lt_quarter_b31,
      fun u hu => ⟨(pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu).1,
        (pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu).2.1⟩,
      fun u hu => ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 (Finset.mem_filter.1 hu).1).2.2 hu).1,
      hfl,
      ⟨hmu.1, hmu.2, fun f => opKL_muHatZ_left_b31 hL hγ0 hγ1 f⟩⟩
  · intro L γ πB hL hγ0 hγ1 hnn hsum ZB hZB cr gPerp CH
    have hfl := muZMass_floor_b31 hL hγ0 hγ1
    have hmu := muHatZ_prob_b31 hL hγ0 hγ1
    have hm_pos : 0 < muZMass γ L := by linarith [hfl.2.1]
    have hcr_pos : 0 < cr := div_pos hZB hm_pos
    have hCH_pos : 0 < CH := by
      dsimp only [CH]
      have h1 : (1 : ℝ) < (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_lt_rpow (by norm_num) (by norm_num)
      linarith
    have hmean_g : ∑ u ∈ Act3 L, muHatZ γ L u * ((πB u / piZ γ L u) / cr) = 1 := by
      have hterm : ∀ u ∈ Act3 L,
          muHatZ γ L u * ((πB u / piZ γ L u) / cr) = (πB u * pActB γ L u) / ZB := fun u hu => by
        have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
        have hpiz_ne : piZ γ L u ≠ 0 :=
          ne_of_gt (div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega)))
        have hm_ne : muZMass γ L ≠ 0 := ne_of_gt hm_pos
        have hZB_ne : ZB ≠ 0 := ne_of_gt hZB
        unfold muHatZ muZ
        dsimp only [cr]
        field_simp [hpiz_ne, hm_ne, hZB_ne]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      exact div_self (ne_of_gt hZB)
    have hmean0 : ∑ u ∈ Act3 L, muHatZ γ L u * gPerp u = 0 := by
      have h1 : ∀ u ∈ Act3 L,
          muHatZ γ L u * gPerp u =
          muHatZ γ L u * ((πB u / piZ γ L u) / cr) - muHatZ γ L u := fun u _ => by
        dsimp only [gPerp]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hmean_g, hmu.2, sub_self]
    have hpyth : ∑ u ∈ Act3 L, muHatZ γ L u * ((πB u / piZ γ L u) / cr) ^ 2 =
        1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2 := by
      have h1 : ∀ u ∈ Act3 L,
          muHatZ γ L u * ((πB u / piZ γ L u) / cr) ^ 2 =
          muHatZ γ L u + 2 * (muHatZ γ L u * gPerp u) + muHatZ γ L u * (gPerp u) ^ 2 := fun u _ => by
        dsimp only [gPerp]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hmu.2, hmean0]
      ring
    have hZB_le1 : ZB ≤ 1 := by
      dsimp only [ZB]
      calc ∑ u ∈ Act3 L, πB u * pActB γ L u
          ≤ ∑ u ∈ Act3 L, πB u := by
            refine Finset.sum_le_sum fun u hu => ?_
            have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
            have hp := (pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu
            nlinarith [hnn u huU, hp.2.2]
        _ ≤ ∑ u ∈ U3 L, πB u :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => hnn u hu
        _ = 1 := hsum
    have hcs_main : ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        Real.sqrt (CH / muZMass γ L) *
          Real.sqrt (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) *
          Real.sqrt (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) := by
      have hact_only : ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u =
          ∑ u ∈ Act3 L, πB u * pbDefect L γ (perronZ γ L) u := by
        unfold Act3
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u hu => ?_
        split_ifs with hact
        · rfl
        · have hd := (pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu)
          have hp0 : pActB γ L u = 0 := by
            unfold pActB pbActWeight; simp only [hact, ↓reduceIte, zero_div]
          have hd0 : pbDefect L γ (perronZ γ L) u = 0 := by
            have hle := hd.2.1; rw [hp0, mul_zero] at hle; linarith [hd.1]
          rw [hd0, mul_zero]
      have hact_z : ∑ u ∈ Act3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤
          ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => ?_
        exact mul_nonneg (le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ hu) (card_U3_pos_b31 (by omega))))
          (pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu).1
      rw [hact_only]
      have hterm_le : ∀ u ∈ Act3 L,
          πB u * pbDefect L γ (perronZ γ L) u ≤
            (Real.sqrt (muZ γ L u) * (πB u / piZ γ L u)) *
            (Real.sqrt (CH) * Real.sqrt (piZ γ L u * pbDefect L γ (perronZ γ L) u)) := fun u hu => by
        have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
        have hpiz_pos : 0 < piZ γ L u :=
          div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega))
        have hbd := pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU
        have hpB_pos : 0 < pActB γ L u := (hbd.2.2 hu).2.1
        have hd_nn : 0 ≤ pbDefect L γ (perronZ γ L) u := hbd.1
        have hsq_d : pbDefect L γ (perronZ γ L) u ≤
            Real.sqrt (CH * pActB γ L u) * Real.sqrt (pbDefect L γ (perronZ γ L) u) := by
          have h1 : Real.sqrt (pbDefect L γ (perronZ γ L) u) ≤ Real.sqrt (CH * pActB γ L u) :=
            Real.sqrt_le_sqrt hbd.2.1
          calc pbDefect L γ (perronZ γ L) u
              = Real.sqrt (pbDefect L γ (perronZ γ L) u) * Real.sqrt (pbDefect L γ (perronZ γ L) u) :=
                (Real.mul_self_sqrt hd_nn).symm
            _ ≤ Real.sqrt (CH * pActB γ L u) * Real.sqrt (pbDefect L γ (perronZ γ L) u) :=
                mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        have hrhs : (Real.sqrt (muZ γ L u) * (πB u / piZ γ L u)) *
            (Real.sqrt CH * Real.sqrt (piZ γ L u * pbDefect L γ (perronZ γ L) u)) =
            πB u * (Real.sqrt (CH * pActB γ L u) * Real.sqrt (pbDefect L γ (perronZ γ L) u)) := by
          unfold muZ
          rw [Real.sqrt_mul (le_of_lt hpiz_pos), Real.sqrt_mul (le_of_lt hCH_pos),
            Real.sqrt_mul (le_of_lt hpiz_pos)]
          have hsqp : Real.sqrt (piZ γ L u) * Real.sqrt (piZ γ L u) = piZ γ L u :=
            Real.mul_self_sqrt (le_of_lt hpiz_pos)
          have hpiz_ne : piZ γ L u ≠ 0 := ne_of_gt hpiz_pos
          calc (Real.sqrt (piZ γ L u) * Real.sqrt (pActB γ L u) * (πB u / piZ γ L u)) *
                (Real.sqrt CH * (Real.sqrt (piZ γ L u) * Real.sqrt (pbDefect L γ (perronZ γ L) u)))
              = (Real.sqrt (piZ γ L u) * Real.sqrt (piZ γ L u)) / piZ γ L u *
                πB u * (Real.sqrt CH * Real.sqrt (pActB γ L u) *
                  Real.sqrt (pbDefect L γ (perronZ γ L) u)) := by ring
            _ = πB u * (Real.sqrt CH * Real.sqrt (pActB γ L u) *
                  Real.sqrt (pbDefect L γ (perronZ γ L) u)) := by
                rw [hsqp, div_self hpiz_ne, one_mul]
        rw [hrhs]
        exact mul_le_mul_of_nonneg_left hsq_d (hnn u huU)
      have hsum_le := Finset.sum_le_sum hterm_le
      have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Act3 L)
        (fun u => Real.sqrt (muZ γ L u) * (πB u / piZ γ L u))
        (fun u => Real.sqrt CH * Real.sqrt (piZ γ L u * pbDefect L γ (perronZ γ L) u))
      have hsum_nn : 0 ≤ ∑ u ∈ Act3 L,
          (Real.sqrt (muZ γ L u) * (πB u / piZ γ L u)) *
          (Real.sqrt CH * Real.sqrt (piZ γ L u * pbDefect L γ (perronZ γ L) u)) := by
        refine Finset.sum_nonneg fun u hu => ?_
        have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
        have hpiz_pos : 0 < piZ γ L u :=
          div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega))
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (hnn u huU) (le_of_lt hpiz_pos)))
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hA_eq : ∑ u ∈ Act3 L, (Real.sqrt (muZ γ L u) * (πB u / piZ γ L u)) ^ 2 =
          (ZB ^ 2 / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) := by
        rw [← hpyth, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [mul_pow, Real.sq_sqrt (le_of_lt (muZ_pos_b31 hL hγ1 hu))]
        unfold muHatZ
        dsimp only [cr]
        have hm_ne : muZMass γ L ≠ 0 := ne_of_gt hm_pos
        have hZB_ne : ZB ≠ 0 := ne_of_gt hZB
        field_simp [hm_ne, hZB_ne]
      have hB_eq : ∑ u ∈ Act3 L,
            (Real.sqrt CH * Real.sqrt (piZ γ L u * pbDefect L γ (perronZ γ L) u)) ^ 2 =
          CH * ∑ u ∈ Act3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
        have hpi_nn : 0 ≤ piZ γ L u * pbDefect L γ (perronZ γ L) u :=
          mul_nonneg (le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega))))
            (pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).1
        rw [mul_pow, Real.sq_sqrt (le_of_lt hCH_pos), Real.sq_sqrt hpi_nn]
      rw [hA_eq, hB_eq] at hcs_sq
      have hsqrt_cs := Real.sqrt_le_sqrt hcs_sq
      rw [Real.sqrt_sq hsum_nn] at hsqrt_cs
      have hB_le : CH * ∑ u ∈ Act3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤
          CH * ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u :=
        mul_le_mul_of_nonneg_left hact_z (le_of_lt hCH_pos)
      have hZB2_le : ZB ^ 2 ≤ 1 := by nlinarith
      have hV_nn : 0 ≤ 1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2 := by
        have : 0 ≤ ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2 :=
          Finset.sum_nonneg fun u hu => mul_nonneg (le_of_lt (hmu.1 u hu)) (sq_nonneg _)
        linarith
      have hD_nn : 0 ≤ ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u :=
        Finset.sum_nonneg fun u hu =>
          mul_nonneg (le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ hu) (card_U3_pos_b31 (by omega))))
            (pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu).1
      have hprod_le :
          ((ZB ^ 2 / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2)) *
            (CH * ∑ u ∈ Act3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) ≤
          (CH / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) *
            (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) := by
        have h1 : (ZB ^ 2 / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) ≤
            (1 / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hZB2_le (le_of_lt hm_pos)) hV_nn
        have h2 : ((ZB ^ 2 / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2)) *
              (CH * ∑ u ∈ Act3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) ≤
            ((1 / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2)) *
              (CH * ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) :=
          mul_le_mul h1 hB_le (mul_nonneg (le_of_lt hCH_pos) (Finset.sum_nonneg fun u hu =>
            mul_nonneg (le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ (Finset.mem_filter.1 hu).1)
              (card_U3_pos_b31 (by omega))))
              (pbDefect_exp_and_pActB_bound_b31 hL hγ1 (Finset.mem_filter.1 hu).1).1))
            (mul_nonneg (div_nonneg (by norm_num) (le_of_lt hm_pos)) hV_nn)
        calc ((ZB ^ 2 / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2)) *
              (CH * ∑ u ∈ Act3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u)
            ≤ ((1 / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2)) *
              (CH * ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) := h2
          _ = (CH / muZMass γ L) * (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) *
              (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) := by ring
      have hsq_fin := le_trans hsum_le (le_trans hsqrt_cs (Real.sqrt_le_sqrt hprod_le))
      rw [Real.sqrt_mul (mul_nonneg (div_nonneg (le_of_lt hCH_pos) (le_of_lt hm_pos)) hV_nn),
        Real.sqrt_mul (div_nonneg (le_of_lt hCH_pos) (le_of_lt hm_pos))] at hsq_fin
      exact hsq_fin
    refine ⟨hmean0, hpyth, hcs_main, ?_⟩
    have hrat_le : CH / muZMass γ L ≤ 5 / 4 := by
      have hcH_lt : CH < 1 / 4 := cH_lt_quarter_b31
      rw [div_le_iff₀ hm_pos]
      linarith [hfl.2.1]
    have hsq_le : Real.sqrt (CH / muZMass γ L) ≤ Real.sqrt (5 / 4) := Real.sqrt_le_sqrt hrat_le
    calc ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u
        ≤ Real.sqrt (CH / muZMass γ L) *
            Real.sqrt (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) *
            Real.sqrt (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) := hcs_main
      _ ≤ Real.sqrt (5 / 4) *
            Real.sqrt (1 + ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2) *
            Real.sqrt (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
  · intro L m γ hL hm hγ0 hγ1
    have hhs := hsSqKL_variance_and_contraction_b31 hL hγ0 hγ1 hm
    refine ⟨hhs.1, hhs.2.1, hhs.2.2, ?_⟩
    intro πB hnn hsum hstat
    dsimp only
    have hZB : 0 < ∑ u ∈ Act3 L, πB u * pActB γ L u := piB_act_mass_pos_b31 hL hγ0 hγ1 hnn hsum hstat
    refine ⟨hZB, fun hhs_lt1 => ?_⟩
    set ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
    set cr := ZB / muZMass γ L
    set g := fun u => (πB u / piZ γ L u) / cr
    set gPerp := fun u => g u - 1
    have hfl := muZMass_floor_b31 hL hγ0 hγ1
    have hmu := muHatZ_prob_b31 hL hγ0 hγ1
    have hm_pos : 0 < muZMass γ L := by linarith [hfl.2.1]
    have hcr_pos : 0 < cr := div_pos hZB hm_pos
    have hcr_ne : cr ≠ 0 := ne_of_gt hcr_pos
    have hmean0 : ∑ u ∈ Act3 L, muHatZ γ L u * gPerp u = 0 := by
      have hmean_g : ∑ u ∈ Act3 L, muHatZ γ L u * g u = 1 := by
        have hterm : ∀ u ∈ Act3 L, muHatZ γ L u * g u = (πB u * pActB γ L u) / ZB := fun u hu => by
          have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
          have hpiz_ne : piZ γ L u ≠ 0 :=
            ne_of_gt (div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega)))
          have hm_ne : muZMass γ L ≠ 0 := ne_of_gt hm_pos
          have hZB_ne : ZB ≠ 0 := ne_of_gt hZB
          unfold muHatZ muZ
          dsimp only [g, cr]
          field_simp [hpiz_ne, hm_ne, hZB_ne]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
        exact div_self (ne_of_gt hZB)
      have h1 : ∀ u ∈ Act3 L, muHatZ γ L u * gPerp u = muHatZ γ L u * g u - muHatZ γ L u :=
        fun u _ => by dsimp only [gPerp]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hmean_g, hmu.2, sub_self]
    have hfix := ((exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.2.1
      L γ hL hγ0 hγ1).2.2 πB hnn hsum hstat).1 m
    have hg_fix : ∀ v ∈ U3 L, (opKL γ L)^[m] g v = g v := fun v hv => by
      have hfun : g = fun u => cr⁻¹ * (πB u / piZ γ L u) := by
        funext u; dsimp only [g]; rw [div_eq_inv_mul]
      rw [hfun, opKL_iter_const_mul_b31 hL γ cr⁻¹ m hm (fun u => πB u / piZ γ L u) hv, hfix v hv]
    have hdecomp : ∀ v ∈ Act3 L,
        gPerp v = ((opKL γ L)^[m] (fun _ => 1) v - 1) + (opKL γ L)^[m] gPerp v := fun v hv => by
      have hvU : v ∈ U3 L := (Finset.mem_filter.1 hv).1
      have hsum_fn : g = fun u => (1 : ℝ) + gPerp u := by
        funext u; dsimp only [gPerp]; ring
      have h1 : (opKL γ L)^[m] g v = (opKL γ L)^[m] (fun _ => 1) v + (opKL γ L)^[m] gPerp v := by
        conv_lhs => rw [hsum_fn]
        exact opKL_iter_add_b31 hL γ m hm (fun _ => 1) gPerp hvU
      rw [hg_fix v hvU] at h1
      dsimp only [gPerp]
      linarith
    -- Weighted `L^2(μ̂_z)` triangle inequality: `‖a + b‖ ≤ ‖a‖ + ‖b‖`!
    set normG := Real.sqrt (∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2)
    set normS := Real.sqrt (∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v - 1) ^ 2)
    set normK := Real.sqrt (∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] gPerp v) ^ 2)
    have htri : normG ≤ normS + normK := by
      have hG_nn : 0 ≤ ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2 :=
        Finset.sum_nonneg fun u hu => mul_nonneg (le_of_lt (hmu.1 u hu)) (sq_nonneg _)
      have hS_nn : 0 ≤ ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v - 1) ^ 2 :=
        Finset.sum_nonneg fun v hv => mul_nonneg (le_of_lt (hmu.1 v hv)) (sq_nonneg _)
      have hK_nn : 0 ≤ ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] gPerp v) ^ 2 :=
        Finset.sum_nonneg fun v hv => mul_nonneg (le_of_lt (hmu.1 v hv)) (sq_nonneg _)
      have hsq_le : ∑ u ∈ Act3 L, muHatZ γ L u * (gPerp u) ^ 2 ≤ (normS + normK) ^ 2 := by
        have hexp : ∑ v ∈ Act3 L, muHatZ γ L v * (gPerp v) ^ 2 =
            (∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v - 1) ^ 2) +
            (∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] gPerp v) ^ 2) +
            2 * ∑ v ∈ Act3 L,
              (Real.sqrt (muHatZ γ L v) * ((opKL γ L)^[m] (fun _ => 1) v - 1)) *
              (Real.sqrt (muHatZ γ L v) * (opKL γ L)^[m] gPerp v) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [hdecomp v hv]
          have hsq : Real.sqrt (muHatZ γ L v) * Real.sqrt (muHatZ γ L v) = muHatZ γ L v :=
            Real.mul_self_sqrt (le_of_lt (hmu.1 v hv))
          calc muHatZ γ L v * (((opKL γ L)^[m] (fun _ => 1) v - 1) + (opKL γ L)^[m] gPerp v) ^ 2
              = muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v - 1) ^ 2 +
                muHatZ γ L v * ((opKL γ L)^[m] gPerp v) ^ 2 +
                2 * muHatZ γ L v * (((opKL γ L)^[m] (fun _ => 1) v - 1) * (opKL γ L)^[m] gPerp v) := by ring
            _ = muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v - 1) ^ 2 +
                muHatZ γ L v * ((opKL γ L)^[m] gPerp v) ^ 2 +
                2 * ((Real.sqrt (muHatZ γ L v) * ((opKL γ L)^[m] (fun _ => 1) v - 1)) *
                  (Real.sqrt (muHatZ γ L v) * (opKL γ L)^[m] gPerp v)) := by
                have : 2 * ((Real.sqrt (muHatZ γ L v) * ((opKL γ L)^[m] (fun _ => 1) v - 1)) *
                    (Real.sqrt (muHatZ γ L v) * (opKL γ L)^[m] gPerp v)) =
                    2 * (Real.sqrt (muHatZ γ L v) * Real.sqrt (muHatZ γ L v)) *
                    (((opKL γ L)^[m] (fun _ => 1) v - 1) * (opKL γ L)^[m] gPerp v) := by ring
                rw [this, hsq]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Act3 L)
          (fun v => Real.sqrt (muHatZ γ L v) * ((opKL γ L)^[m] (fun _ => 1) v - 1))
          (fun v => Real.sqrt (muHatZ γ L v) * (opKL γ L)^[m] gPerp v)
        have hS_eq : ∑ v ∈ Act3 L, (Real.sqrt (muHatZ γ L v) * ((opKL γ L)^[m] (fun _ => 1) v - 1)) ^ 2 =
            ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v - 1) ^ 2 := by
          refine Finset.sum_congr rfl fun v hv => by rw [mul_pow, Real.sq_sqrt (le_of_lt (hmu.1 v hv))]
        have hK_eq : ∑ v ∈ Act3 L, (Real.sqrt (muHatZ γ L v) * (opKL γ L)^[m] gPerp v) ^ 2 =
            ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] gPerp v) ^ 2 := by
          refine Finset.sum_congr rfl fun v hv => by rw [mul_pow, Real.sq_sqrt (le_of_lt (hmu.1 v hv))]
        rw [hS_eq, hK_eq] at hcs
        have hcross_le : ∑ v ∈ Act3 L,
              (Real.sqrt (muHatZ γ L v) * ((opKL γ L)^[m] (fun _ => 1) v - 1)) *
              (Real.sqrt (muHatZ γ L v) * (opKL γ L)^[m] gPerp v) ≤ normS * normK := by
          have h1 := Real.sqrt_le_sqrt hcs
          rw [Real.sqrt_mul hS_nn] at h1
          exact le_trans (le_abs_self _) (by rwa [Real.sqrt_sq_eq_abs] at h1)
        rw [hexp]
        have hsqS : normS ^ 2 = ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] (fun _ => 1) v - 1) ^ 2 :=
          Real.sq_sqrt hS_nn
        have hsqK : normK ^ 2 = ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] gPerp v) ^ 2 :=
          Real.sq_sqrt hK_nn
        nlinarith
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
    have hK_le : normK ≤ Real.sqrt (hsSqKL γ L m) * normG := by
      have hcon := hhs.2.2 gPerp hmean0
      have h1 := Real.sqrt_le_sqrt hcon
      rwa [Real.sqrt_mul hhs.1] at h1
    have hden_pos : 0 < 1 - Real.sqrt (hsSqKL γ L m) := by
      have h1 : Real.sqrt (hsSqKL γ L m) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      linarith
    rw [le_div_iff₀ hden_pos]
    nlinarith

/-! ============================================================================================
    §3. General Finite-State Log-Sum Inequality, Pinsker, KL Data-Processing & Markov Chain Rule,
        Dobrushin/Doeblin Contraction, `5`-Line KL–Dobrushin Bridge, & `[MA3]` `3`-Line
        Jensen–KL Overlap Theorem
    ============================================================================================ -/

private lemma fin_log_sum_ineq_b31 {ι : Type*} (S : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hsupp : ∀ i ∈ S, 0 < p i → 0 < q i) (hP : 0 < ∑ i ∈ S, p i) :
    0 < ∑ i ∈ S, q i ∧
    (∑ i ∈ S, p i) * Real.log ((∑ i ∈ S, p i) / (∑ i ∈ S, q i)) ≤ finKL S p q := by
  set P := ∑ i ∈ S, p i
  set Q := ∑ i ∈ S, q i
  have hQ : 0 < Q := by
    by_contra hle
    have hQ0 : Q = 0 := le_antisymm (le_of_not_gt hle) (Finset.sum_nonneg hq)
    have hq0 : ∀ i ∈ S, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).1 hQ0
    have hp0 : ∀ i ∈ S, p i = 0 := fun i hi => by
      rcases lt_or_eq_of_le (hp i hi) with hpos | heq
      · linarith [hsupp i hi hpos, hq0 i hi]
      · exact heq.symm
    have hP0 : P = 0 := Finset.sum_eq_zero hp0
    linarith
  refine ⟨hQ, ?_⟩
  have hterm : ∀ i ∈ S,
      p i * Real.log (P / Q) - (if p i = 0 then 0 else p i * Real.log (p i / q i)) ≤
        (P / Q) * q i - p i := by
    intro i hi
    by_cases hpi : p i = 0
    · simp only [hpi, ↓reduceIte, zero_mul, sub_zero]
      exact mul_nonneg (div_nonneg (le_of_lt hP) (le_of_lt hQ)) (hq i hi)
    · simp only [hpi, ↓reduceIte]
      have hpi_pos : 0 < p i := lt_of_le_of_ne (hp i hi) (Ne.symm hpi)
      have hqi_pos : 0 < q i := hsupp i hi hpi_pos
      have hrat_pos : 0 < (P / Q) / (p i / q i) :=
        div_pos (div_pos hP hQ) (div_pos hpi_pos hqi_pos)
      have hlog := Real.log_le_sub_one_of_pos hrat_pos
      rw [Real.log_div (ne_of_gt (div_pos hP hQ)) (ne_of_gt (div_pos hpi_pos hqi_pos))] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpi_pos)
      have hrhs : p i * ((P / Q) / (p i / q i) - 1) = (P / Q) * q i - p i := by
        have hp_ne : p i ≠ 0 := ne_of_gt hpi_pos
        have hq_ne : q i ≠ 0 := ne_of_gt hqi_pos
        have hQ_ne : Q ≠ 0 := ne_of_gt hQ
        field_simp [hp_ne, hq_ne, hQ_ne]
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hPQ : P / Q * Q - P = 0 := by rw [div_mul_cancel₀ _ (ne_of_gt hQ), sub_self]
  unfold finKL
  linarith

private lemma finKL_nonneg_b31 {ι : Type*} (S : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hsp : ∑ i ∈ S, p i = 1) (hsq : ∑ i ∈ S, q i = 1)
    (hsupp : ∀ i ∈ S, 0 < p i → 0 < q i) :
    0 ≤ finKL S p q := by
  have h := (fin_log_sum_ineq_b31 S hp hq hsupp (by linarith)).2
  rw [hsp, hsq, div_one, Real.log_one, mul_zero] at h
  exact h

private lemma neg_log_one_sub_ge_two_sq_b31 {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    2 * b ^ 2 ≤ Real.log (1 / (1 - b)) := by
  by_cases hbz : b = 0
  · subst hbz; norm_num
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    let φ : ℝ → ℝ := fun x => -Real.log (1 - x) - 2 * x ^ 2
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) b,
        HasDerivAt φ ((1 - 2 * x) ^ 2 / (1 - x)) x := by
      intro x hx
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      have h1mx_ne : 1 - x ≠ 0 := ne_of_gt h1mx
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        have hfun : (fun y : ℝ => 1 - y) = (fun _ : ℝ => (1 : ℝ)) - id := rfl
        rw [hfun]
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
        ring
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
        hsub.log h1mx_ne
      have hsq : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)) using 1
        ring
      convert hlog.neg.sub hsq using 1
      field_simp [h1mx_ne]
      ring
    have hcont : ContinuousOn φ (Set.Icc 0 b) := fun x hx =>
      (hderiv x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo 0 b) := fun x hx =>
      (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun x => (1 - 2 * x) ^ 2 / (1 - x))
      hb_pos hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hderiv_nn : 0 ≤ (1 - 2 * c) ^ 2 / (1 - c) :=
      div_nonneg (sq_nonneg _) (by linarith [hc.2])
    have hphi0 : φ 0 = 0 := by dsimp only [φ]; norm_num
    have hphib_nn : 0 ≤ φ b := by
      rw [hphi0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hb_pos)] at hslope
      have : 0 ≤ (1 - 2 * c) ^ 2 / (1 - c) * b := mul_nonneg hderiv_nn (le_of_lt hb_pos)
      linarith
    have hlog_eq : Real.log (1 / (1 - b)) = -Real.log (1 - b) := by
      rw [one_div, Real.log_inv]
    rw [hlog_eq]
    dsimp only [φ] at hphib_nn
    linarith

private lemma binary_pinsker_b31 {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs1 : 0 < a → 0 < b) (hs2 : a < 1 → b < 1) :
    2 * (a - b) ^ 2 ≤
      (if a = 0 then 0 else a * Real.log (a / b)) +
      (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
  by_cases ha_z : a = 0
  · subst ha_z
    have hb_lt1 : b < 1 := hs2 (by norm_num)
    simp only [↓reduceIte, zero_add, sub_zero, one_ne_zero, one_mul, zero_sub, neg_sq]
    exact neg_log_one_sub_ge_two_sq_b31 hb0 hb_lt1
  · by_cases ha_o : a = 1
    · subst ha_o
      have hb_pos : 0 < b := hs1 (by norm_num)
      simp only [one_ne_zero, ↓reduceIte, one_mul, sub_self, add_zero]
      have h := neg_log_one_sub_ge_two_sq_b31 (b := 1 - b) (by linarith) (by linarith)
      rwa [show 1 - (1 - b) = b by ring] at h
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_z)
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_o
      have hb_pos : 0 < b := hs1 ha_pos
      have hb_lt1 : b < 1 := hs2 ha_lt1
      have h1ma_ne : 1 - a ≠ 0 := by linarith
      simp only [ha_z, h1ma_ne, ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        rw [div_self (ne_of_gt ha_pos), div_self h1ma_ne, Real.log_one]
        norm_num
      · let ψ : ℝ → ℝ := fun x =>
          a * Real.log (a / x) + (1 - a) * Real.log ((1 - a) / (1 - x)) - 2 * (a - x) ^ 2
        have hderiv : ∀ x : ℝ, 0 < x → x < 1 →
            HasDerivAt ψ ((x - a) * (2 * x - 1) ^ 2 / (x * (1 - x))) x := by
          intro x hx0 hx1
          have hx_ne : x ≠ 0 := ne_of_gt hx0
          have h1mx_ne : 1 - x ≠ 0 := by linarith
          have ha_ne : a ≠ 0 := ne_of_gt ha_pos
          have hd1 : HasDerivAt (fun y : ℝ => a / y) (-(a / x ^ 2)) x := by
            have hinv := hasDerivAt_inv hx_ne
            convert hinv.const_mul a using 1
            · funext y; rw [div_eq_mul_inv]
            · ring
          have hl1 : HasDerivAt (fun y : ℝ => Real.log (a / y)) (-(1 / x)) x := by
            convert hd1.log (ne_of_gt (div_pos ha_pos hx0)) using 1
            field_simp [hx_ne, ha_ne]
          have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
            have hfun : (fun y : ℝ => 1 - y) = (fun _ : ℝ => (1 : ℝ)) - id := rfl
            rw [hfun]
            convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
            ring
          have hd2 : HasDerivAt (fun y : ℝ => (1 - a) / (1 - y)) ((1 - a) / (1 - x) ^ 2) x := by
            convert (hasDerivAt_const x (1 - a)).div hsub h1mx_ne using 1
            ring
          have hl2 : HasDerivAt (fun y : ℝ => Real.log ((1 - a) / (1 - y))) (1 / (1 - x)) x := by
            convert hd2.log (ne_of_gt (div_pos (by linarith) (by linarith))) using 1
            field_simp [h1mx_ne, h1ma_ne]
          have hsq : HasDerivAt (fun y : ℝ => 2 * (a - y) ^ 2) (-4 * (a - x)) x := by
            have hax : HasDerivAt (fun y : ℝ => a - y) (-1) x := by
              have hfun : (fun y : ℝ => a - y) = (fun _ : ℝ => a) - id := rfl
              rw [hfun]
              convert (hasDerivAt_const x a).sub (hasDerivAt_id x) using 1
              ring
            have hp := hax.pow 2
            convert hp.const_mul (2 : ℝ) using 1
            ring
          convert ((hl1.const_mul a).add (hl2.const_mul (1 - a))).sub hsq using 1
          field_simp [hx_ne, h1mx_ne]
          ring
        have hpsia : ψ a = 0 := by
          dsimp only [ψ]
          rw [div_self (ne_of_gt ha_pos), div_self h1ma_ne, Real.log_one]
          ring
        have hpsib_nn : 0 ≤ ψ b := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have hcont : ContinuousOn ψ (Set.Icc a b) := fun x hx =>
              (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
              (fun x => (x - a) * (2 * x - 1) ^ 2 / (x * (1 - x)))
              hlt hcont (fun x hx => hderiv x (by linarith [hx.1]) (by linarith [hx.2]))
            have hd_nn : 0 ≤ (c - a) * (2 * c - 1) ^ 2 / (c * (1 - c)) :=
              div_nonneg (mul_nonneg (by linarith [hc.1]) (sq_nonneg _))
                (mul_nonneg (by linarith [hc.1]) (by linarith [hc.2]))
            rw [hpsia, sub_zero, eq_div_iff (by linarith)] at hslope
            have : 0 ≤ (c - a) * (2 * c - 1) ^ 2 / (c * (1 - c)) * (b - a) :=
              mul_nonneg hd_nn (by linarith)
            linarith
          · have hcont : ContinuousOn ψ (Set.Icc b a) := fun x hx =>
              (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
              (fun x => (x - a) * (2 * x - 1) ^ 2 / (x * (1 - x)))
              hgt hcont (fun x hx => hderiv x (by linarith [hx.1]) (by linarith [hx.2]))
            have hd_np : (c - a) * (2 * c - 1) ^ 2 / (c * (1 - c)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hc.2]) (sq_nonneg _))
                (mul_nonneg (by linarith [hc.1]) (by linarith [hc.2]))
            rw [hpsia, zero_sub, eq_div_iff (by linarith)] at hslope
            have : (c - a) * (2 * c - 1) ^ 2 / (c * (1 - c)) * (a - b) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hd_np (by linarith)
            linarith
        dsimp only [ψ] at hpsib_nn
        linarith

private lemma fin_pinsker_b31 {ι : Type*} (S : Finset ι) {p q : ι → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (hsp : ∑ i ∈ S, p i = 1) (hsq : ∑ i ∈ S, q i = 1)
    (hsupp : ∀ i ∈ S, 0 < p i → 0 < q i) :
    finTV S p q ≤ Real.sqrt (finKL S p q / 2) := by
  let A := S.filter (fun i => q i ≤ p i)
  let B := S.filter (fun i => ¬ q i ≤ p i)
  have hsplit : ∀ f : ι → ℝ, ∑ i ∈ S, f i = (∑ i ∈ A, f i) + (∑ i ∈ B, f i) := fun f =>
    (Finset.sum_filter_add_sum_filter_not S (fun i => q i ≤ p i) f).symm
  set a := ∑ i ∈ A, p i
  set b := ∑ i ∈ A, q i
  have hBp : ∑ i ∈ B, p i = 1 - a := by
    have := hsplit p; linarith
  have hBq : ∑ i ∈ B, q i = 1 - b := by
    have := hsplit q; linarith
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i hi => hp i (Finset.mem_filter.1 hi).1
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i hi => hq i (Finset.mem_filter.1 hi).1
  have ha1 : a ≤ 1 := by
    have : 0 ≤ ∑ i ∈ B, p i := Finset.sum_nonneg fun i hi => hp i (Finset.mem_filter.1 hi).1
    linarith
  have hb1 : b ≤ 1 := by
    have : 0 ≤ ∑ i ∈ B, q i := Finset.sum_nonneg fun i hi => hq i (Finset.mem_filter.1 hi).1
    linarith
  have htv_eq : finTV S p q = a - b := by
    unfold finTV
    rw [hsplit (fun i => |p i - q i|)]
    have hA_abs : ∑ i ∈ A, |p i - q i| = a - b := by
      have h1 : ∀ i ∈ A, |p i - q i| = p i - q i := fun i hi =>
        abs_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 hi).2)
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have hB_abs : ∑ i ∈ B, |p i - q i| = a - b := by
      have h1 : ∀ i ∈ B, |p i - q i| = q i - p i := fun i hi => by
        have hlt : p i < q i := lt_of_not_ge (Finset.mem_filter.1 hi).2
        rw [abs_of_neg (by linarith)]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hBq, hBp]; ring
    rw [hA_abs, hB_abs]; ring
  have htv_nn : 0 ≤ finTV S p q := by
    unfold finTV; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hkl_A : (if a = 0 then 0 else a * Real.log (a / b)) ≤ finKL A p q := by
    by_cases haz : a = 0
    · simp only [haz, ↓reduceIte]
      unfold finKL
      have hpA0 : ∀ i ∈ A, p i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hp i (Finset.mem_filter.1 hi).1)).1 haz
      rw [Finset.sum_eq_zero fun i hi => by simp [hpA0 i hi]]
    · simp only [haz, ↓reduceIte]
      have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haz)
      exact (fin_log_sum_ineq_b31 A
        (fun i hi => hp i (Finset.mem_filter.1 hi).1)
        (fun i hi => hq i (Finset.mem_filter.1 hi).1)
        (fun i hi hpi => hsupp i (Finset.mem_filter.1 hi).1 hpi) ha_pos).2
  have hkl_B : (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) ≤ finKL B p q := by
    by_cases h1az : 1 - a = 0
    · simp only [h1az, ↓reduceIte]
      unfold finKL
      have hBp0 : ∑ i ∈ B, p i = 0 := by linarith
      have hpB0 : ∀ i ∈ B, p i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hp i (Finset.mem_filter.1 hi).1)).1 hBp0
      rw [Finset.sum_eq_zero fun i hi => by simp [hpB0 i hi]]
    · simp only [h1az, ↓reduceIte]
      have hBp_pos : 0 < ∑ i ∈ B, p i := by
        have h1 : 0 ≤ 1 - a := by linarith
        have h2 : 0 < 1 - a := lt_of_le_of_ne h1 (Ne.symm h1az)
        linarith
      have h := (fin_log_sum_ineq_b31 B
        (fun i hi => hp i (Finset.mem_filter.1 hi).1)
        (fun i hi => hq i (Finset.mem_filter.1 hi).1)
        (fun i hi hpi => hsupp i (Finset.mem_filter.1 hi).1 hpi) hBp_pos).2
      rwa [hBp, hBq] at h
  have hs1 : 0 < a → 0 < b := fun hap =>
    (fin_log_sum_ineq_b31 A
      (fun i hi => hp i (Finset.mem_filter.1 hi).1)
      (fun i hi => hq i (Finset.mem_filter.1 hi).1)
      (fun i hi hpi => hsupp i (Finset.mem_filter.1 hi).1 hpi) hap).1
  have hs2 : a < 1 → b < 1 := fun halt => by
    have hBp_pos : 0 < ∑ i ∈ B, p i := by linarith
    have hBq_pos := (fin_log_sum_ineq_b31 B
      (fun i hi => hp i (Finset.mem_filter.1 hi).1)
      (fun i hi => hq i (Finset.mem_filter.1 hi).1)
      (fun i hi hpi => hsupp i (Finset.mem_filter.1 hi).1 hpi) hBp_pos).1
    linarith
  have hbin := binary_pinsker_b31 ha0 ha1 hb0 hb1 hs1 hs2
  have hkl_split : finKL S p q = finKL A p q + finKL B p q := hsplit _
  have hsq_le : (finTV S p q) ^ 2 ≤ finKL S p q / 2 := by
    rw [htv_eq, hkl_split]; linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq htv_nn] at hsqrt

private lemma finKL_markovPush_le_b31 {ι : Type*} (S : Finset ι) {P Q : ι → ι → ℝ} {μ ν : ι → ℝ}
    (hP_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ P u v) (hQ_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ Q u v)
    (hP_row : ∀ u ∈ S, ∑ v ∈ S, P u v = 1)
    (hPQ_supp : ∀ u ∈ S, ∀ v ∈ S, 0 < P u v → 0 < Q u v)
    (hμ_nn : ∀ u ∈ S, 0 ≤ μ u) (hν_nn : ∀ u ∈ S, 0 ≤ ν u)
    (hμν_supp : ∀ u ∈ S, 0 < μ u → 0 < ν u) :
    finKL S (markovPush S P μ) (markovPush S Q ν) ≤
      finKL S μ ν + ∑ u ∈ S, μ u * finKL S (P u) (Q u) := by
  have hpt : ∀ v ∈ S,
      (if markovPush S P μ v = 0 then 0
        else markovPush S P μ v * Real.log (markovPush S P μ v / markovPush S Q ν v)) ≤
      ∑ u ∈ S, if μ u * P u v = 0 then 0
        else (μ u * P u v) * Real.log ((μ u * P u v) / (ν u * Q u v)) := by
    intro v hv
    by_cases h0 : markovPush S P μ v = 0
    · simp only [h0, ↓reduceIte]
      have hall0 : ∀ u ∈ S, μ u * P u v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u hu => mul_nonneg (hμ_nn u hu) (hP_nn u hu v hv))).1 h0
      rw [Finset.sum_eq_zero fun u hu => by simp [hall0 u hu]]
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < ∑ u ∈ S, μ u * P u v :=
        lt_of_le_of_ne (Finset.sum_nonneg fun u hu => mul_nonneg (hμ_nn u hu) (hP_nn u hu v hv))
          (Ne.symm h0)
      have hls := (fin_log_sum_ineq_b31 S
        (fun u hu => mul_nonneg (hμ_nn u hu) (hP_nn u hu v hv))
        (fun u hu => mul_nonneg (hν_nn u hu) (hQ_nn u hu v hv))
        (fun u hu hup => by
          have hμp : 0 < μ u := by
            by_contra hle
            have h0' : μ u = 0 := le_antisymm (le_of_not_gt hle) (hμ_nn u hu)
            rw [h0', zero_mul] at hup; linarith
          have hPp : 0 < P u v := by
            by_contra hle
            have h0' : P u v = 0 := le_antisymm (le_of_not_gt hle) (hP_nn u hu v hv)
            rw [h0', mul_zero] at hup; linarith
          exact mul_pos (hμν_supp u hu hμp) (hPQ_supp u hu v hv hPp))
        hpos).2
      exact hls
  calc finKL S (markovPush S P μ) (markovPush S Q ν)
      ≤ ∑ v ∈ S, ∑ u ∈ S, if μ u * P u v = 0 then 0
          else (μ u * P u v) * Real.log ((μ u * P u v) / (ν u * Q u v)) := Finset.sum_le_sum hpt
    _ = ∑ u ∈ S, ∑ v ∈ S, if μ u * P u v = 0 then 0
          else (μ u * P u v) * Real.log ((μ u * P u v) / (ν u * Q u v)) := Finset.sum_comm
    _ = finKL S μ ν + ∑ u ∈ S, μ u * finKL S (P u) (Q u) := by
        unfold finKL
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        by_cases hμz : μ u = 0
        · simp only [hμz, zero_mul, ↓reduceIte, Finset.sum_const_zero, add_zero]
        · have hμp : 0 < μ u := lt_of_le_of_ne (hμ_nn u hu) (Ne.symm hμz)
          have hνp : 0 < ν u := hμν_supp u hu hμp
          simp only [hμz, ↓reduceIte]
          have hinner : ∀ v ∈ S,
              (if μ u * P u v = 0 then 0
                else μ u * P u v * Real.log (μ u * P u v / (ν u * Q u v))) =
              P u v * (μ u * Real.log (μ u / ν u)) +
                μ u * (if P u v = 0 then 0 else P u v * Real.log (P u v / Q u v)) := fun v hv => by
            by_cases hPz : P u v = 0
            · simp [hPz]
            · have hPp : 0 < P u v := lt_of_le_of_ne (hP_nn u hu v hv) (Ne.symm hPz)
              have hQp : 0 < Q u v := hPQ_supp u hu v hv hPp
              have hmul_ne : μ u * P u v ≠ 0 := mul_ne_zero hμz hPz
              simp only [hmul_ne, hPz, ↓reduceIte]
              have hrat : μ u * P u v / (ν u * Q u v) = (μ u / ν u) * (P u v / Q u v) := by ring
              rw [hrat, Real.log_mul (ne_of_gt (div_pos hμp hνp)) (ne_of_gt (div_pos hPp hQp))]
              ring
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul,
            hP_row u hu, one_mul, ← Finset.mul_sum]

private lemma markovPow_stochastic_b31 {ι : Type*} [DecidableEq ι] (S : Finset ι) {K : ι → ι → ℝ}
    (hK_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ K u v) (hK_row : ∀ u ∈ S, ∑ v ∈ S, K u v = 1) (m : ℕ) :
    (∀ u ∈ S, ∀ v ∈ S, 0 ≤ markovPow S K m u v) ∧
    (∀ u ∈ S, ∑ v ∈ S, markovPow S K m u v = 1) := by
  induction m with
  | zero =>
    refine ⟨fun u _ v _ => by unfold markovPow; split_ifs <;> norm_num, fun u hu => ?_⟩
    unfold markovPow
    rw [Finset.sum_ite_eq S u (fun _ => (1 : ℝ))]
    simp [hu]
  | succ k ih =>
    refine ⟨fun u hu v hv => ?_, fun u hu => ?_⟩
    · unfold markovPow
      exact Finset.sum_nonneg fun w hw => mul_nonneg (ih.1 u hu w hw) (hK_nn w hw v hv)
    · unfold markovPow
      rw [Finset.sum_comm]
      have h1 : ∀ w ∈ S, ∑ v ∈ S, markovPow S K k u w * K w v = markovPow S K k u w := fun w hw => by
        rw [← Finset.mul_sum, hK_row w hw, mul_one]
      rw [Finset.sum_congr rfl h1]
      exact ih.2 u hu

private lemma markovPow_supp_preserve_b31 {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {P Q : ι → ι → ℝ}
    (hP_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ P u v) (hQ_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ Q u v)
    (hsupp : ∀ u ∈ S, ∀ v ∈ S, 0 < P u v → 0 < Q u v) (m : ℕ) :
    ∀ u ∈ S, ∀ v ∈ S, 0 < markovPow S P m u v → 0 < markovPow S Q m u v := by
  induction m with
  | zero =>
    intro u _ v _ h
    unfold markovPow at h ⊢
    exact h
  | succ k ih =>
    intro u hu v hv hpos
    unfold markovPow at hpos ⊢
    have hex : ∃ w ∈ S, 0 < markovPow S P k u w * P w v := by
      by_contra hall
      have hle : ∀ w ∈ S, markovPow S P k u w * P w v ≤ 0 := fun w hw =>
        le_of_not_gt fun h => hall ⟨w, hw, h⟩
      have hsum_le : ∑ w ∈ S, markovPow S P k u w * P w v ≤ 0 :=
        Finset.sum_nonpos hle
      linarith
    obtain ⟨w0, hw0, hw_pos⟩ := hex
    have hP_k_nn : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ markovPow S P k x y := by
      clear ih hpos hw_pos
      induction k with
      | zero => intro x _ y _; unfold markovPow; split_ifs <;> norm_num
      | succ r ihr => intro x hx y hy; unfold markovPow; exact Finset.sum_nonneg fun z hz => mul_nonneg (ihr x hx z hz) (hP_nn z hz y hy)
    have hQ_k_nn : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ markovPow S Q k x y := by
      clear ih hpos hw_pos hP_k_nn
      induction k with
      | zero => intro x _ y _; unfold markovPow; split_ifs <;> norm_num
      | succ r ihr => intro x hx y hy; unfold markovPow; exact Finset.sum_nonneg fun z hz => mul_nonneg (ihr x hx z hz) (hQ_nn z hz y hy)
    have h1 : 0 < markovPow S P k u w0 := by
      by_contra hle
      have h0 : markovPow S P k u w0 = 0 := le_antisymm (le_of_not_gt hle) (hP_k_nn u hu w0 hw0)
      rw [h0, zero_mul] at hw_pos; linarith
    have h2 : 0 < P w0 v := by
      by_contra hle
      have h0 : P w0 v = 0 := le_antisymm (le_of_not_gt hle) (hP_nn w0 hw0 v hv)
      rw [h0, mul_zero] at hw_pos; linarith
    have hq_pos : 0 < markovPow S Q k u w0 * Q w0 v :=
      mul_pos (ih u hu w0 hw0 h1) (hsupp w0 hw0 v hv h2)
    have hle_sum : markovPow S Q k u w0 * Q w0 v ≤ ∑ w ∈ S, markovPow S Q k u w * Q w v :=
      Finset.single_le_sum (fun w hw => mul_nonneg (hQ_k_nn u hu w hw) (hQ_nn w hw v hv)) hw0
    linarith

private lemma markovPush_markovPow_succ_b31 {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (K : ι → ι → ℝ) (μ : ι → ℝ) (m : ℕ) (v : ι) :
    markovPush S (markovPow S K (m + 1)) μ v =
      markovPush S K (markovPush S (markovPow S K m) μ) v := by
  change ∑ u ∈ S, μ u * ∑ w ∈ S, markovPow S K m u w * K w v =
    ∑ w ∈ S, (∑ u ∈ S, μ u * markovPow S K m u w) * K w v
  have h1 : ∑ u ∈ S, μ u * ∑ w ∈ S, markovPow S K m u w * K w v =
      ∑ u ∈ S, ∑ w ∈ S, μ u * markovPow S K m u w * K w v := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => by rw [Finset.sum_mul]

private lemma markovPush_stat_pow_b31 {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (K : ι → ι → ℝ) (π : ι → ℝ) (hstat : ∀ v ∈ S, markovPush S K π v = π v) (m : ℕ) :
    ∀ v ∈ S, markovPush S (markovPow S K m) π v = π v := by
  induction m with
  | zero =>
    intro v hv
    unfold markovPush markovPow
    have h1 : ∀ u ∈ S, π u * (if u = v then (1 : ℝ) else 0) = if u = v then π v else 0 := fun u _ => by
      split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' S v]
    simp [hv]
  | succ k ih =>
    intro v hv
    rw [markovPush_markovPow_succ_b31]
    have hcongr : markovPush S K (markovPush S (markovPow S K k) π) v = markovPush S K π v := by
      change ∑ u ∈ S, markovPush S (markovPow S K k) π u * K u v = ∑ u ∈ S, π u * K u v
      refine Finset.sum_congr rfl fun u hu => by rw [ih u hu]
    rw [hcongr, hstat v hv]

private lemma finKL_markovPow_nonstat_b31 {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {P Q : ι → ι → ℝ}
    (hP_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ P u v) (hQ_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ Q u v)
    (hP_row : ∀ u ∈ S, ∑ v ∈ S, P u v = 1)
    (hPQ_supp : ∀ u ∈ S, ∀ v ∈ S, 0 < P u v → 0 < Q u v) (m : ℕ) (u : ι) (hu : u ∈ S) :
    finKL S (markovPow S P m u) (markovPow S Q m u) ≤
      ∑ j ∈ Finset.range m, ∑ w ∈ S, markovPow S P j u w * finKL S (P w) (Q w) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    unfold finKL markovPow
    have h0 : ∀ v ∈ S, (if (if u = v then (1 : ℝ) else 0) = 0 then 0
        else (if u = v then (1 : ℝ) else 0) *
          Real.log ((if u = v then (1 : ℝ) else 0) / (if u = v then (1 : ℝ) else 0))) = 0 := by
      intro v _
      split_ifs <;> norm_num
    rw [Finset.sum_eq_zero h0]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hQ_nn_k : ∀ w ∈ S, 0 ≤ markovPow S Q k u w := by
      clear ih
      induction k with
      | zero => intro w _; unfold markovPow; split_ifs <;> norm_num
      | succ r ihr => intro w hw; unfold markovPow; exact Finset.sum_nonneg fun z hz => mul_nonneg (ihr z hz) (hQ_nn z hz w hw)
    have hstep := finKL_markovPush_le_b31 S hP_nn hQ_nn hP_row hPQ_supp
      (fun w hw => (markovPow_stochastic_b31 S hP_nn hP_row k).1 u hu w hw)
      hQ_nn_k
      (fun w hw hp => markovPow_supp_preserve_b31 S hP_nn hQ_nn hPQ_supp k u hu w hw hp)
    have hPeq : markovPow S P (k + 1) u = markovPush S P (markovPow S P k u) := rfl
    have hQeq : markovPow S Q (k + 1) u = markovPush S Q (markovPow S Q k u) := rfl
    rw [hPeq, hQeq]
    linarith

private lemma finKL_markovPow_stat_b31 {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {P Q : ι → ι → ℝ} {πP : ι → ℝ}
    (hP_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ P u v) (hQ_nn : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ Q u v)
    (hP_row : ∀ u ∈ S, ∑ v ∈ S, P u v = 1) (hQ_row : ∀ u ∈ S, ∑ v ∈ S, Q u v = 1)
    (hPQ_supp : ∀ u ∈ S, ∀ v ∈ S, 0 < P u v → 0 < Q u v)
    (hπ_nn : ∀ u ∈ S, 0 ≤ πP u) (hπ_stat : ∀ v ∈ S, markovPush S P πP v = πP v) (m : ℕ) :
    finKL S πP (markovPush S (markovPow S Q m) πP) ≤
      (m : ℝ) * ∑ u ∈ S, πP u * finKL S (P u) (Q u) := by
  have hsupp_iter : ∀ k : ℕ, ∀ v ∈ S, 0 < πP v → 0 < markovPush S (markovPow S Q k) πP v := by
    intro k v hv hpos
    have hPstat := markovPush_stat_pow_b31 S P πP hπ_stat k v hv
    have hPpos : 0 < markovPush S (markovPow S P k) πP v := by rwa [hPstat]
    unfold markovPush at hPpos ⊢
    have hex : ∃ u ∈ S, 0 < πP u * markovPow S P k u v := by
      by_contra hall
      have hle : ∀ u ∈ S, πP u * markovPow S P k u v ≤ 0 := fun u hu =>
        le_of_not_gt fun h => hall ⟨u, hu, h⟩
      linarith [Finset.sum_nonpos hle]
    obtain ⟨u0, hu0, hu_pos⟩ := hex
    have hP_nn_k := (markovPow_stochastic_b31 S hP_nn hP_row k).1
    have hQ_nn_k := (markovPow_stochastic_b31 S hQ_nn hQ_row k).1
    have h1 : 0 < πP u0 := by
      by_contra hle
      have h0 : πP u0 = 0 := le_antisymm (le_of_not_gt hle) (hπ_nn u0 hu0)
      rw [h0, zero_mul] at hu_pos; linarith
    have h2 : 0 < markovPow S P k u0 v := by
      by_contra hle
      have h0 : markovPow S P k u0 v = 0 := le_antisymm (le_of_not_gt hle) (hP_nn_k u0 hu0 v hv)
      rw [h0, mul_zero] at hu_pos; linarith
    have hq_pos : 0 < πP u0 * markovPow S Q k u0 v :=
      mul_pos h1 (markovPow_supp_preserve_b31 S hP_nn hQ_nn hPQ_supp k u0 hu0 v hv h2)
    have hle := Finset.single_le_sum (fun u hu => mul_nonneg (hπ_nn u hu) (hQ_nn_k u hu v hv)) hu0
    linarith
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    have h0 : ∀ v ∈ S, markovPush S (markovPow S Q 0) πP v = πP v := fun v hv => by
      unfold markovPush markovPow
      have h1 : ∀ u ∈ S, πP u * (if u = v then (1 : ℝ) else 0) = if u = v then πP v else 0 := fun u _ => by
        split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' S v]
      simp [hv]
    unfold finKL
    have hzero : ∀ v ∈ S, (if πP v = 0 then 0 else πP v * Real.log (πP v / markovPush S (markovPow S Q 0) πP v)) = 0 := by
      intro v hv
      rw [h0 v hv]
      by_cases hpz : πP v = 0
      · simp [hpz]
      · simp only [hpz, ↓reduceIte, div_self hpz, Real.log_one, mul_zero]
    rw [Finset.sum_eq_zero hzero]
  | succ k ih =>
    have hQ_nn_k := (markovPow_stochastic_b31 S hQ_nn hQ_row k).1
    have hstep := finKL_markovPush_le_b31 S hP_nn hQ_nn hP_row hPQ_supp (μ := πP)
      (ν := markovPush S (markovPow S Q k) πP) hπ_nn
      (fun u hu => Finset.sum_nonneg fun w hw => mul_nonneg (hπ_nn w hw) (hQ_nn_k w hw u hu))
      (fun u hu hp => hsupp_iter k u hu hp)
    have hlhs : finKL S πP (markovPush S (markovPow S Q (k + 1)) πP) =
        finKL S (markovPush S P πP) (markovPush S Q (markovPush S (markovPow S Q k) πP)) := by
      unfold finKL
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hπ_stat v hv, markovPush_markovPow_succ_b31]
    rw [hlhs, Nat.cast_succ]
    linarith

private lemma finTV_symm_b31 {ι : Type*} (S : Finset ι) (p q : ι → ℝ) :
    finTV S p q = finTV S q p := by
  unfold finTV
  congr 1
  refine Finset.sum_congr rfl fun i _ => abs_sub_comm (p i) (q i)

private lemma finTV_triangle_b31 {ι : Type*} (S : Finset ι) (p r q : ι → ℝ) :
    finTV S p q ≤ finTV S p r + finTV S r q := by
  unfold finTV
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => abs_sub_le (p i) (r i) (q i)) (by norm_num)

private lemma one_sub_finTV_eq_sum_min_b31 {ι : Type*} (S : Finset ι) {p q : ι → ℝ}
    (hsp : ∑ i ∈ S, p i = 1) (hsq : ∑ i ∈ S, q i = 1) :
    1 - finTV S p q = ∑ i ∈ S, min (p i) (q i) := by
  have hpt : ∀ i ∈ S, |p i - q i| = p i + q i - 2 * min (p i) (q i) := fun i _ => by
    cases le_total (p i) (q i) with
    | inl h => rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
    | inr h => rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
  unfold finTV
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsp, hsq]
  ring

private lemma finTV_markovPush_le_dobrushin_b31 {ι : Type*} (S : Finset ι) {K : ι → ι → ℝ}
    {μ ν : ι → ℝ} (hsum_eq : ∑ u ∈ S, μ u = ∑ u ∈ S, ν u) :
    finTV S (markovPush S K μ) (markovPush S K ν) ≤ dobrushinTV S K * finTV S μ ν := by
  by_cases hSne : S.Nonempty
  · have hprod_ne : (S ×ˢ S).Nonempty := by
      obtain ⟨x, hx⟩ := hSne; exact ⟨(x, x), Finset.mem_product.2 ⟨hx, hx⟩⟩
    let Δ : ι → ℝ := fun u => μ u - ν u
    let A := S.filter (fun u => 0 ≤ Δ u)
    let B := S.filter (fun u => ¬ 0 ≤ Δ u)
    have hsplit : ∀ f : ι → ℝ, ∑ u ∈ S, f u = (∑ u ∈ A, f u) + (∑ u ∈ B, f u) := fun f =>
      (Finset.sum_filter_add_sum_filter_not S (fun u => 0 ≤ Δ u) f).symm
    set D := ∑ u ∈ A, Δ u
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun u hu => (Finset.mem_filter.1 hu).2
    have hB_eq : ∑ w ∈ B, (-Δ w) = D := by
      have h0 : ∑ u ∈ S, Δ u = 0 := by
        dsimp only [Δ]; rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      have hs := hsplit Δ
      rw [Finset.sum_neg_distrib]
      linarith
    have htv_eq : finTV S μ ν = D := by
      unfold finTV
      rw [hsplit (fun u => |μ u - ν u|)]
      have hA : ∑ u ∈ A, |μ u - ν u| = D :=
        Finset.sum_congr rfl fun u hu => abs_of_nonneg (Finset.mem_filter.1 hu).2
      have hB : ∑ w ∈ B, |μ w - ν w| = D := by
        rw [← hB_eq]
        refine Finset.sum_congr rfl fun w hw => by
          have hlt : Δ w < 0 := lt_of_not_ge (Finset.mem_filter.1 hw).2
          exact abs_of_neg hlt
      rw [hA, hB]; ring
    by_cases hDz : D = 0
    · have hΔA0 : ∀ u ∈ A, Δ u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u hu => (Finset.mem_filter.1 hu).2)).1 hDz
      have hΔB0 : ∀ w ∈ B, -Δ w = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun w hw => by
          have : Δ w < 0 := lt_of_not_ge (Finset.mem_filter.1 hw).2; linarith)).1 (by linarith)
      have hμν : ∀ u ∈ S, μ u = ν u := fun u hu => by
        by_cases h0 : 0 ≤ Δ u
        · have := hΔA0 u (Finset.mem_filter.2 ⟨hu, h0⟩); dsimp only [Δ] at this; linarith
        · have := hΔB0 u (Finset.mem_filter.2 ⟨hu, h0⟩); dsimp only [Δ] at this; linarith
      have hpush : ∀ v ∈ S, markovPush S K μ v = markovPush S K ν v := fun v _ =>
        Finset.sum_congr rfl fun u hu => by rw [hμν u hu]
      rw [htv_eq, hDz, mul_zero]
      unfold finTV
      rw [Finset.sum_eq_zero fun v hv => by rw [hpush v hv, sub_self, abs_zero], mul_zero]
    · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hDz)
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      have hpt : ∀ v ∈ S,
          |markovPush S K μ v - markovPush S K ν v| ≤
            (1 / D) * ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * |K u v - K w v| := by
        intro v _
        have hrepr : markovPush S K μ v - markovPush S K ν v =
            (1 / D) * ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * (K u v - K w v) := by
          have h1 : markovPush S K μ v - markovPush S K ν v =
              (∑ u ∈ A, Δ u * K u v) - (∑ w ∈ B, (-Δ w) * K w v) := by
            unfold markovPush
            rw [← Finset.sum_sub_distrib]
            have hcon : ∀ u ∈ S, μ u * K u v - ν u * K u v = Δ u * K u v := fun u _ => by
              dsimp only [Δ]; ring
            rw [Finset.sum_congr rfl hcon, hsplit (fun u => Δ u * K u v)]
            have hneg : ∑ w ∈ B, (-Δ w) * K w v = -(∑ w ∈ B, Δ w * K w v) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun w _ => by ring
            linarith
          have h2 : ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * (K u v - K w v) =
              D * ((∑ u ∈ A, Δ u * K u v) - (∑ w ∈ B, (-Δ w) * K w v)) := by
            have hsplit2 : ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * (K u v - K w v) =
                (∑ u ∈ A, ∑ w ∈ B, (Δ u * K u v) * (-Δ w)) -
                  (∑ u ∈ A, ∑ w ∈ B, Δ u * ((-Δ w) * K w v)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun u _ => by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun w _ => by ring
            have hL1 : ∑ u ∈ A, ∑ w ∈ B, (Δ u * K u v) * (-Δ w) =
                (∑ u ∈ A, Δ u * K u v) * D := by
              rw [← hB_eq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
            have hL2 : ∑ u ∈ A, ∑ w ∈ B, Δ u * ((-Δ w) * K w v) =
                D * (∑ w ∈ B, (-Δ w) * K w v) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
            rw [hsplit2, hL1, hL2]; ring
          rw [h1, h2]
          field_simp [hD_ne]
        rw [hrepr, abs_mul, abs_of_pos (div_pos (by norm_num) hD_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (le_of_lt hD_pos))
        calc |∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * (K u v - K w v)|
            ≤ ∑ u ∈ A, |∑ w ∈ B, Δ u * (-Δ w) * (K u v - K w v)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u ∈ A, ∑ w ∈ B, |Δ u * (-Δ w) * (K u v - K w v)| :=
              Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * |K u v - K w v| := by
              refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
              have hdu : 0 ≤ Δ u := (Finset.mem_filter.1 hu).2
              have hdw : 0 ≤ -Δ w := by
                have : Δ w < 0 := lt_of_not_ge (Finset.mem_filter.1 hw).2; linarith
              rw [abs_mul, abs_of_nonneg (mul_nonneg hdu hdw)]
      have hsum_le := Finset.sum_le_sum hpt
      have htv_le : finTV S (markovPush S K μ) (markovPush S K ν) ≤
          (1 / D) * ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * finTV S (K u) (K w) := by
        unfold finTV
        calc (1 / 2 : ℝ) * ∑ v ∈ S, |markovPush S K μ v - markovPush S K ν v|
            ≤ (1 / 2 : ℝ) * ∑ v ∈ S, ((1 / D) * ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * |K u v - K w v|) :=
              mul_le_mul_of_nonneg_left hsum_le (by norm_num)
          _ = (1 / D) * ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * ((1 / 2 : ℝ) * ∑ v ∈ S, |K u v - K w v|) := by
              rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ) (1 / D), mul_assoc]
              congr 1
              calc (1 / 2 : ℝ) * ∑ v ∈ S, ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * |K u v - K w v|
                  = ∑ v ∈ S, ∑ u ∈ A, (1 / 2 : ℝ) * ∑ w ∈ B, Δ u * (-Δ w) * |K u v - K w v| := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
                _ = ∑ u ∈ A, ∑ v ∈ S, (1 / 2 : ℝ) * ∑ w ∈ B, Δ u * (-Δ w) * |K u v - K w v| :=
                      Finset.sum_comm
                _ = ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * ((1 / 2 : ℝ) * ∑ v ∈ S, |K u v - K w v|) := by
                      refine Finset.sum_congr rfl fun u _ => ?_
                      have h1 : ∀ v ∈ S, (1 / 2 : ℝ) * ∑ w ∈ B, Δ u * (-Δ w) * |K u v - K w v| =
                          ∑ w ∈ B, (1 / 2 : ℝ) * (Δ u * (-Δ w) * |K u v - K w v|) := fun v _ =>
                        Finset.mul_sum _ _ _
                      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
                      refine Finset.sum_congr rfl fun w _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun v _ => by ring
      have hdob_le : ∀ u ∈ A, ∀ w ∈ B, finTV S (K u) (K w) ≤ dobrushinTV S K := fun u hu w hw => by
        unfold dobrushinTV
        simp only [hprod_ne, ↓reduceDIte]
        have hmem : (u, w) ∈ S ×ˢ S :=
          Finset.mem_product.2 ⟨(Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hw).1⟩
        exact Finset.le_sup' (f := fun p : ι × ι => finTV S (K p.1) (K p.2)) hmem
      have hfin : (1 / D) * ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * finTV S (K u) (K w) ≤
          dobrushinTV S K * D := by
        have hstep1 : ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * finTV S (K u) (K w) ≤
            ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * dobrushinTV S K := by
          refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => ?_
          have hdu : 0 ≤ Δ u := (Finset.mem_filter.1 hu).2
          have hdw : 0 ≤ -Δ w := by
            have : Δ w < 0 := lt_of_not_ge (Finset.mem_filter.1 hw).2; linarith
          exact mul_le_mul_of_nonneg_left (hdob_le u hu w hw) (mul_nonneg hdu hdw)
        have hstep2 : ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * dobrushinTV S K =
            dobrushinTV S K * (D * D) := by
          have h1 : ∀ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * dobrushinTV S K =
              Δ u * dobrushinTV S K * D := fun u _ => by
            rw [← hB_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => by ring
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul]
          ring
        calc (1 / D) * ∑ u ∈ A, ∑ w ∈ B, Δ u * (-Δ w) * finTV S (K u) (K w)
            ≤ (1 / D) * (dobrushinTV S K * (D * D)) := by
              rw [← hstep2]
              exact mul_le_mul_of_nonneg_left hstep1 (div_nonneg (by norm_num) (le_of_lt hD_pos))
          _ = dobrushinTV S K * D := by field_simp [hD_ne]
      rw [htv_eq]
      exact le_trans htv_le hfin
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hSne
    subst hSe
    simp [finTV, dobrushinTV]

private lemma dobrushinTV_le_one_sub_doeblin_b31 {ι : Type*} (S : Finset ι) {K : ι → ι → ℝ}
    (hSne : S.Nonempty) (hK_row : ∀ u ∈ S, ∑ v ∈ S, K u v = 1) :
    dobrushinTV S K ≤ 1 - doeblinConst S K := by
  have hprod_ne : (S ×ˢ S).Nonempty := by
    obtain ⟨x, hx⟩ := hSne; exact ⟨(x, x), Finset.mem_product.2 ⟨hx, hx⟩⟩
  unfold dobrushinTV
  simp only [hprod_ne, ↓reduceDIte]
  refine Finset.sup'_le _ _ fun p hp => ?_
  have hp1 := (Finset.mem_product.1 hp).1
  have hp2 := (Finset.mem_product.1 hp).2
  have hov := one_sub_finTV_eq_sum_min_b31 S (hK_row p.1 hp1) (hK_row p.2 hp2)
  have hmin_ge : doeblinConst S K ≤ ∑ v ∈ S, min (K p.1 v) (K p.2 v) := by
    unfold doeblinConst
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [hSne, ↓reduceDIte]
    exact le_min (Finset.inf'_le (fun u => K u v) hp1) (Finset.inf'_le (fun u => K u v) hp2)
  linarith

private lemma exp_sum_le_sum_exp_b31 {ι : Type*} (S : Finset ι) {μ h : ι → ℝ}
    (hμ_nn : ∀ i ∈ S, 0 ≤ μ i) (hμ_sum : ∑ i ∈ S, μ i = 1) :
    Real.exp (∑ i ∈ S, μ i * h i) ≤ ∑ i ∈ S, μ i * Real.exp (h i) := by
  set c := ∑ i ∈ S, μ i * h i
  have hpt : ∀ i ∈ S, μ i * (h i - c + 1) ≤ μ i * (Real.exp (h i) / Real.exp c) := fun i hi => by
    have h1 := Real.add_one_le_exp (h i - c)
    rw [Real.exp_sub] at h1
    exact mul_le_mul_of_nonneg_left h1 (hμ_nn i hi)
  have hsum := Finset.sum_le_sum hpt
  have hlhs : ∑ i ∈ S, μ i * (h i - c + 1) = 1 := by
    have h1 : ∀ i ∈ S, μ i * (h i - c + 1) = μ i * h i - c * μ i + μ i := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hμ_sum]
    ring
  have hrhs : ∑ i ∈ S, μ i * (Real.exp (h i) / Real.exp c) =
      (∑ i ∈ S, μ i * Real.exp (h i)) / Real.exp c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs, hrhs, le_div_iff₀ (Real.exp_pos c), one_mul] at hsum
  exact hsum

/-- **`[MA3]` `3`-Line Jensen–KL Overlap Theorem**: For ANY finite-state probability distributions
`μ, P, Q` on `S` with `μ ≪ P` and `μ ≪ Q`,
`Real.exp (-(finKL S μ P + finKL S μ Q + 2 * Real.exp (-1))) ≤ 1 - finTV S P Q`! -/
private lemma jensen_kl_overlap_b31 {ι : Type*} (S : Finset ι) {μ P Q : ι → ℝ}
    (hμ_nn : ∀ i ∈ S, 0 ≤ μ i) (hP_nn : ∀ i ∈ S, 0 ≤ P i) (hQ_nn : ∀ i ∈ S, 0 ≤ Q i)
    (hμ_sum : ∑ i ∈ S, μ i = 1) (hP_sum : ∑ i ∈ S, P i = 1) (hQ_sum : ∑ i ∈ S, Q i = 1)
    (hsupp : ∀ i ∈ S, 0 < μ i → 0 < P i ∧ 0 < Q i) :
    Real.exp (-(finKL S μ P + finKL S μ Q + 2 * Real.exp (-1))) ≤ 1 - finTV S P Q := by
  let T := S.filter (fun i => 0 < μ i)
  have hμT_sum : ∑ i ∈ T, μ i = 1 := by
    rw [← hμ_sum]
    have h := Finset.sum_filter_add_sum_filter_not S (fun i => 0 < μ i) μ
    have h0 : ∑ i ∈ S.filter (fun i => ¬ 0 < μ i), μ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_filter.1 hi
      exact le_antisymm (le_of_not_gt hi'.2) (hμ_nn i hi'.1)
    linarith
  have hkl_T : ∀ R : ι → ℝ, finKL S μ R = ∑ i ∈ T, μ i * Real.log (μ i / R i) := fun R => by
    unfold finKL
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => 0 < μ i)]
    have h0 : ∑ i ∈ S.filter (fun i => ¬ 0 < μ i),
        (if μ i = 0 then 0 else μ i * Real.log (μ i / R i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_filter.1 hi
      have hz : μ i = 0 := le_antisymm (le_of_not_gt hi'.2) (hμ_nn i hi'.1)
      simp [hz]
    have hpos : ∑ i ∈ T, (if μ i = 0 then 0 else μ i * Real.log (μ i / R i)) =
        ∑ i ∈ T, μ i * Real.log (μ i / R i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : μ i ≠ 0 := ne_of_gt (Finset.mem_filter.1 hi).2
      simp [hne]
    rw [hpos, h0, add_zero]
  have hmin_ge : ∑ i ∈ T, min (P i) (Q i) ≤ 1 - finTV S P Q := by
    rw [one_sub_finTV_eq_sum_min_b31 S hP_sum hQ_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i hi _ => le_min (hP_nn i hi) (hQ_nn i hi)
  let h : ι → ℝ := fun i => min (Real.log (P i / μ i)) (Real.log (Q i / μ i))
  have hT_eq : ∑ i ∈ T, min (P i) (Q i) = ∑ i ∈ T, μ i * Real.exp (h i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiS := (Finset.mem_filter.1 hi).1
    have hμp : 0 < μ i := (Finset.mem_filter.1 hi).2
    have hPQ := hsupp i hiS hμp
    dsimp only [h]
    have hexp_min : Real.exp (min (Real.log (P i / μ i)) (Real.log (Q i / μ i))) =
        min (P i / μ i) (Q i / μ i) := by
      cases le_total (P i / μ i) (Q i / μ i) with
      | inl hle =>
        have hlog_le : Real.log (P i / μ i) ≤ Real.log (Q i / μ i) :=
          Real.log_le_log (div_pos hPQ.1 hμp) hle
        rw [min_eq_left hlog_le, min_eq_left hle, Real.exp_log (div_pos hPQ.1 hμp)]
      | inr hle =>
        have hlog_le : Real.log (Q i / μ i) ≤ Real.log (P i / μ i) :=
          Real.log_le_log (div_pos hPQ.2 hμp) hle
        rw [min_eq_right hlog_le, min_eq_right hle, Real.exp_log (div_pos hPQ.2 hμp)]
    rw [hexp_min, mul_min_of_nonneg _ _ (le_of_lt hμp),
      mul_div_cancel₀ _ (ne_of_gt hμp), mul_div_cancel₀ _ (ne_of_gt hμp)]
  have hjensen := exp_sum_le_sum_exp_b31 T (fun i hi => le_of_lt (Finset.mem_filter.1 hi).2) hμT_sum (h := h)
  have hlog_pos_ub : ∀ x : ℝ, 0 < x → max (Real.log x) 0 ≤ x * Real.exp (-1) := fun x hx => by
    refine max_le ?_ (mul_nonneg (le_of_lt hx) (le_of_lt (Real.exp_pos (-1))))
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hx (Real.exp_pos (-1)))
    rw [Real.log_mul (ne_of_gt hx) (ne_of_gt (Real.exp_pos (-1))), Real.log_exp] at h1
    linarith
  have hmin_lb : ∀ a b : ℝ, -max (-a) 0 - max (-b) 0 ≤ min a b := fun a b => by
    refine le_min ?_ ?_
    · have h1 : -a ≤ max (-a) 0 := le_max_left _ _
      have h2 : 0 ≤ max (-b) 0 := le_max_right _ _
      linarith
    · have h1 : 0 ≤ max (-a) 0 := le_max_right _ _
      have h2 : -b ≤ max (-b) 0 := le_max_left _ _
      linarith
  have hneg_pos_id : ∀ t : ℝ, max (-t) 0 = -t + max t 0 := fun t => by
    cases le_total t 0 with
    | inl hle => rw [max_eq_left (by linarith), max_eq_right hle, add_zero]
    | inr hge => rw [max_eq_right (by linarith), max_eq_left hge]; ring
  have hsum_lb : -(finKL S μ P + finKL S μ Q + 2 * Real.exp (-1)) ≤ ∑ i ∈ T, μ i * h i := by
    have hpt : ∀ i ∈ T,
        -(μ i * Real.log (μ i / P i) + μ i * Real.log (μ i / Q i) +
            P i * Real.exp (-1) + Q i * Real.exp (-1)) ≤ μ i * h i := by
      intro i hi
      have hiS := (Finset.mem_filter.1 hi).1
      have hμp : 0 < μ i := (Finset.mem_filter.1 hi).2
      have hPQ := hsupp i hiS hμp
      have h1 := hmin_lb (Real.log (P i / μ i)) (Real.log (Q i / μ i))
      rw [hneg_pos_id, hneg_pos_id] at h1
      have h2 := hlog_pos_ub (P i / μ i) (div_pos hPQ.1 hμp)
      have h3' := hlog_pos_ub (Q i / μ i) (div_pos hPQ.2 hμp)
      have hlogP : -Real.log (P i / μ i) = Real.log (μ i / P i) := by
        rw [← Real.log_inv, inv_div]
      have hlogQ : -Real.log (Q i / μ i) = Real.log (μ i / Q i) := by
        rw [← Real.log_inv, inv_div]
      have hcomb : -(Real.log (μ i / P i) + (P i / μ i) * Real.exp (-1) +
          Real.log (μ i / Q i) + (Q i / μ i) * Real.exp (-1)) ≤ h i := by
        dsimp only [h]; linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hμp)
      have hsimp : μ i * -(Real.log (μ i / P i) + (P i / μ i) * Real.exp (-1) +
            Real.log (μ i / Q i) + (Q i / μ i) * Real.exp (-1)) =
          -(μ i * Real.log (μ i / P i) + μ i * Real.log (μ i / Q i) +
            P i * Real.exp (-1) + Q i * Real.exp (-1)) := by
        have hne : μ i ≠ 0 := ne_of_gt hμp
        field_simp [hne]; ring
      rwa [hsimp] at hmul
    have hsum := Finset.sum_le_sum hpt
    have hPT_le : ∑ i ∈ T, P i ≤ 1 := by
      rw [← hP_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hP_nn i hi
    have hQT_le : ∑ i ∈ T, Q i ≤ 1 := by
      rw [← hQ_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hQ_nn i hi
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hkl_T P, ← hkl_T Q] at hsum
    have he_pos : 0 ≤ Real.exp (-1) := le_of_lt (Real.exp_pos (-1))
    nlinarith
  calc Real.exp (-(finKL S μ P + finKL S μ Q + 2 * Real.exp (-1)))
      ≤ Real.exp (∑ i ∈ T, μ i * h i) := Real.exp_le_exp.2 hsum_lb
    _ ≤ ∑ i ∈ T, μ i * Real.exp (h i) := hjensen
    _ = ∑ i ∈ T, min (P i) (Q i) := hT_eq.symm
    _ ≤ 1 - finTV S P Q := hmin_ge

/-- **Theorem 3 (General Finite-State Information Theory, Pinsker, KL Data-Processing,
Dobrushin/Doeblin Contraction, `5`-Line KL–Dobrushin Bridge, `[LZ3A]` Rank-`1` Pinsker Bound, &
`[MA3]` `3`-Line Jensen–KL Overlap Theorem)**:
For ANY finite type `ι` (`[DecidableEq ι]`) and ANY nonempty `S : Finset ι`:
1. **Log-Sum Inequality & General Finite-State Pinsker**:
   - `P * log(P / Q) ≤ finKL S p q` (when `0 < P`), and `0 ≤ finKL S p q` for probability distributions;
   - `finTV S p q ≤ Real.sqrt (finKL S p q / 2)`.
2. **1-Step KL Data-Processing & `m`-Step Non-Stationary / Stationary Markov Chain Rule**:
   - `finKL S (markovPush S P μ) (markovPush S Q ν) ≤ finKL S μ ν + ∑_{u ∈ S} μ u * finKL S (P u) (Q u)`;
   - `finKL S (markovPow S P m u) (markovPow S Q m u) ≤ ∑_{j < m} ∑_{w ∈ S} (P^j)(u, w) * finKL S (P w) (Q w)`;
   - Stationary `π_P`: `finKL S π_P (markovPush S (Q^m) π_P) ≤ m * ∑_{u ∈ S} π_P u * finKL S (P u) (Q u)`.
3. **Dobrushin Contraction, Doeblin Minorization, & `5`-Line KL–Dobrushin Bridge**:
   - `finTV S (markovPush S K μ) (markovPush S K ν) ≤ dobrushinTV S K * finTV S μ ν`;
   - `dobrushinTV S K ≤ 1 - doeblinConst S K`;
   - When `dobrushinTV S (Q^m) < 1`:
     `finTV S π_P π_Q ≤ Real.sqrt (m * (∑_{u ∈ S} π_P u * finKL S (P u) (Q u)) / 2) / (1 - dobrushinTV S (Q^m))`.
4. **Exact Overlap Identity, `[MA3]` `3`-Line Jensen–KL Overlap Theorem, & Both Rank-`1` Dobrushin Bounds**:
   - `1 - finTV S P Q = ∑_{i ∈ S} min (P i) (Q i)`;
   - `Real.exp (-(finKL S μ P + finKL S μ Q + 2 * Real.exp (-1))) ≤ 1 - finTV S P Q`;
   - Whenever `P^m` is Rank-`1` (`∀ u v ∈ S, P^m(u, v) = π_P v`) and `∑_{j < m} E_{P^j(u)}[KL(P ‖ Q)] ≤ Smax`:
     (i) **`[LZ3A]` Pinsker Bound**: `dobrushinTV S (Q^m) ≤ Real.sqrt (2 * Smax)`;
     (ii) **`[MA3]` Unconditional Jensen–KL Overlap Bound (ZERO `Smax < 1 / 2` wall!)**:
          `dobrushinTV S (Q^m) ≤ 1 - Real.exp (-(2 * Smax + 2 * Real.exp (-1)))`! -/
theorem universal_finite_state_pinsker_kl_data_processing_dobrushin_and_jensen_kl_overlap
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (hSne : S.Nonempty) :
    (∀ p q : ι → ℝ, (∀ i ∈ S, 0 ≤ p i) → (∀ i ∈ S, 0 ≤ q i) →
      (∀ i ∈ S, 0 < p i → 0 < q i) →
      (0 < ∑ i ∈ S, p i →
        0 < ∑ i ∈ S, q i ∧
        (∑ i ∈ S, p i) * Real.log ((∑ i ∈ S, p i) / (∑ i ∈ S, q i)) ≤ finKL S p q) ∧
      (∑ i ∈ S, p i = 1 → ∑ i ∈ S, q i = 1 →
        0 ≤ finKL S p q ∧ finTV S p q ≤ Real.sqrt (finKL S p q / 2))) ∧
    (∀ P Q : ι → ι → ℝ,
      (∀ u ∈ S, ∀ v ∈ S, 0 ≤ P u v) → (∀ u ∈ S, ∀ v ∈ S, 0 ≤ Q u v) →
      (∀ u ∈ S, ∑ v ∈ S, P u v = 1) → (∀ u ∈ S, ∑ v ∈ S, Q u v = 1) →
      (∀ u ∈ S, ∀ v ∈ S, 0 < P u v → 0 < Q u v) →
      (∀ μ ν : ι → ℝ, (∀ u ∈ S, 0 ≤ μ u) → (∀ u ∈ S, 0 ≤ ν u) →
        (∀ u ∈ S, 0 < μ u → 0 < ν u) →
        finKL S (markovPush S P μ) (markovPush S Q ν) ≤
          finKL S μ ν + ∑ u ∈ S, μ u * finKL S (P u) (Q u)) ∧
      (∀ (m : ℕ) (u : ι), u ∈ S →
        finKL S (markovPow S P m u) (markovPow S Q m u) ≤
          ∑ j ∈ Finset.range m, ∑ w ∈ S, markovPow S P j u w * finKL S (P w) (Q w)) ∧
      (∀ (πP : ι → ℝ) (m : ℕ), (∀ u ∈ S, 0 ≤ πP u) → (∀ v ∈ S, markovPush S P πP v = πP v) →
        finKL S πP (markovPush S (markovPow S Q m) πP) ≤
          (m : ℝ) * ∑ u ∈ S, πP u * finKL S (P u) (Q u))) ∧
    ((∀ K : ι → ι → ℝ, (∀ u ∈ S, ∑ v ∈ S, K u v = 1) →
        dobrushinTV S K ≤ 1 - doeblinConst S K ∧
        ∀ μ ν : ι → ℝ, ∑ u ∈ S, μ u = ∑ u ∈ S, ν u →
          finTV S (markovPush S K μ) (markovPush S K ν) ≤ dobrushinTV S K * finTV S μ ν) ∧
      (∀ (P Q : ι → ι → ℝ) (πP πQ : ι → ℝ) (m : ℕ),
        (∀ u ∈ S, ∀ v ∈ S, 0 ≤ P u v) → (∀ u ∈ S, ∀ v ∈ S, 0 ≤ Q u v) →
        (∀ u ∈ S, ∑ v ∈ S, P u v = 1) → (∀ u ∈ S, ∑ v ∈ S, Q u v = 1) →
        (∀ u ∈ S, ∀ v ∈ S, 0 < P u v → 0 < Q u v) →
        (∀ u ∈ S, 0 ≤ πP u) → (∑ u ∈ S, πP u = 1) → (∀ v ∈ S, markovPush S P πP v = πP v) →
        (∀ u ∈ S, 0 ≤ πQ u) → (∑ u ∈ S, πQ u = 1) → (∀ v ∈ S, markovPush S Q πQ v = πQ v) →
        dobrushinTV S (markovPow S Q m) < 1 →
        finTV S πP πQ ≤
          Real.sqrt ((m : ℝ) * (∑ u ∈ S, πP u * finKL S (P u) (Q u)) / 2) /
            (1 - dobrushinTV S (markovPow S Q m)))) ∧
    ((∀ μ P Q : ι → ℝ,
        (∀ i ∈ S, 0 ≤ μ i) → (∀ i ∈ S, 0 ≤ P i) → (∀ i ∈ S, 0 ≤ Q i) →
        ∑ i ∈ S, μ i = 1 → ∑ i ∈ S, P i = 1 → ∑ i ∈ S, Q i = 1 →
        1 - finTV S P Q = ∑ i ∈ S, min (P i) (Q i) ∧
        ((∀ i ∈ S, 0 < μ i → 0 < P i ∧ 0 < Q i) →
          Real.exp (-(finKL S μ P + finKL S μ Q + 2 * Real.exp (-1))) ≤ 1 - finTV S P Q)) ∧
      (∀ (P Q : ι → ι → ℝ) (πP : ι → ℝ) (m : ℕ) (Smax : ℝ),
        (∀ u ∈ S, ∀ v ∈ S, 0 ≤ P u v) → (∀ u ∈ S, ∀ v ∈ S, 0 ≤ Q u v) →
        (∀ u ∈ S, ∑ v ∈ S, P u v = 1) → (∀ u ∈ S, ∑ v ∈ S, Q u v = 1) →
        (∀ u ∈ S, ∀ v ∈ S, 0 < P u v → 0 < Q u v) →
        (∀ u ∈ S, ∀ v ∈ S, markovPow S P m u v = πP v) →
        (∀ u ∈ S, ∑ j ∈ Finset.range m, ∑ w ∈ S, markovPow S P j u w * finKL S (P w) (Q w) ≤ Smax) →
        dobrushinTV S (markovPow S Q m) ≤ Real.sqrt (2 * Smax) ∧
        dobrushinTV S (markovPow S Q m) ≤ 1 - Real.exp (-(2 * Smax + 2 * Real.exp (-1))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q hp hq hsupp
    exact ⟨fun hP => fin_log_sum_ineq_b31 S hp hq hsupp hP,
      fun hsp hsq => ⟨finKL_nonneg_b31 S hp hq hsp hsq hsupp, fin_pinsker_b31 S hp hq hsp hsq hsupp⟩⟩
  · intro P Q hP_nn hQ_nn hP_row hQ_row hPQ_supp
    exact ⟨fun μ ν hμ hν hsupp => finKL_markovPush_le_b31 S hP_nn hQ_nn hP_row hPQ_supp hμ hν hsupp,
      fun m u hu => finKL_markovPow_nonstat_b31 S hP_nn hQ_nn hP_row hPQ_supp m u hu,
      fun πP m hπ hstat => finKL_markovPow_stat_b31 S hP_nn hQ_nn hP_row hQ_row hPQ_supp hπ hstat m⟩
  · refine ⟨fun K hK_row => ⟨dobrushinTV_le_one_sub_doeblin_b31 S hSne hK_row,
      fun μ ν hsum => finTV_markovPush_le_dobrushin_b31 S hsum⟩, ?_⟩
    intro P Q πP πQ m hP_nn hQ_nn hP_row hQ_row hPQ_supp hπP_nn hπP_sum hπP_stat
      hπQ_nn hπQ_sum hπQ_stat hdob_lt1
    have hQm := markovPow_stochastic_b31 S hQ_nn hQ_row m
    have hν_nn : ∀ v ∈ S, 0 ≤ markovPush S (markovPow S Q m) πP v := fun v hv =>
      Finset.sum_nonneg fun u hu => mul_nonneg (hπP_nn u hu) (hQm.1 u hu v hv)
    have hν_sum : ∑ v ∈ S, markovPush S (markovPow S Q m) πP v = 1 := by
      unfold markovPush
      rw [Finset.sum_comm]
      have h1 : ∀ u ∈ S, ∑ v ∈ S, πP u * markovPow S Q m u v = πP u := fun u hu => by
        rw [← Finset.mul_sum, hQm.2 u hu, mul_one]
      rw [Finset.sum_congr rfl h1, hπP_sum]
    have hν_supp : ∀ v ∈ S, 0 < πP v → 0 < markovPush S (markovPow S Q m) πP v := by
      intro v hv hpos
      have hPm := markovPow_stochastic_b31 S hP_nn hP_row m
      have hPstat := markovPush_stat_pow_b31 S P πP hπP_stat m v hv
      have hPpos : 0 < markovPush S (markovPow S P m) πP v := by rwa [hPstat]
      unfold markovPush at hPpos ⊢
      have hex : ∃ u ∈ S, 0 < πP u * markovPow S P m u v := by
        by_contra hall
        have hle : ∀ u ∈ S, πP u * markovPow S P m u v ≤ 0 := fun u hu =>
          le_of_not_gt fun h => hall ⟨u, hu, h⟩
        linarith [Finset.sum_nonpos hle]
      obtain ⟨u0, hu0, hu_pos⟩ := hex
      have h1 : 0 < πP u0 := by
        by_contra hle
        have h0 : πP u0 = 0 := le_antisymm (le_of_not_gt hle) (hπP_nn u0 hu0)
        rw [h0, zero_mul] at hu_pos; linarith
      have h2 : 0 < markovPow S P m u0 v := by
        by_contra hle
        have h0 : markovPow S P m u0 v = 0 := le_antisymm (le_of_not_gt hle) (hPm.1 u0 hu0 v hv)
        rw [h0, mul_zero] at hu_pos; linarith
      have hq_pos : 0 < πP u0 * markovPow S Q m u0 v :=
        mul_pos h1 (markovPow_supp_preserve_b31 S hP_nn hQ_nn hPQ_supp m u0 hu0 v hv h2)
      exact lt_of_lt_of_le hq_pos
        (Finset.single_le_sum (fun u hu => mul_nonneg (hπP_nn u hu) (hQm.1 u hu v hv)) hu0)
    have hpin := fin_pinsker_b31 S hπP_nn hν_nn hπP_sum hν_sum hν_supp
    have hkl := finKL_markovPow_stat_b31 S hP_nn hQ_nn hP_row hQ_row hPQ_supp hπP_nn hπP_stat m
    have htv_m : finTV S πP (markovPush S (markovPow S Q m) πP) ≤
        Real.sqrt ((m : ℝ) * (∑ u ∈ S, πP u * finKL S (P u) (Q u)) / 2) :=
      le_trans hpin (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hkl (by norm_num)))
    have htri := finTV_triangle_b31 S πP (markovPush S (markovPow S Q m) πP) πQ
    have hcon_eq : finTV S (markovPush S (markovPow S Q m) πP) πQ =
        finTV S (markovPush S (markovPow S Q m) πP) (markovPush S (markovPow S Q m) πQ) := by
      unfold finTV
      congr 1
      refine Finset.sum_congr rfl fun v hv => by
        rw [markovPush_stat_pow_b31 S Q πQ hπQ_stat m v hv]
    have hdob := finTV_markovPush_le_dobrushin_b31 S (K := markovPow S Q m)
      (by linarith : ∑ u ∈ S, πP u = ∑ u ∈ S, πQ u)
    rw [le_div_iff₀ (by linarith)]
    linarith
  · refine ⟨fun μ P Q hμ hP hQ hsμ hsP hsQ =>
      ⟨one_sub_finTV_eq_sum_min_b31 S hsP hsQ,
        fun hsupp => jensen_kl_overlap_b31 S hμ hP hQ hsμ hsP hsQ hsupp⟩, ?_⟩
    intro P Q πP m Smax hP_nn hQ_nn hP_row hQ_row hPQ_supp hrank1 hSmax
    have hPm := markovPow_stochastic_b31 S hP_nn hP_row m
    have hQm := markovPow_stochastic_b31 S hQ_nn hQ_row m
    obtain ⟨u0, hu0⟩ := hSne
    have hπP_nn : ∀ v ∈ S, 0 ≤ πP v := fun v hv => by
      rw [← hrank1 u0 hu0 v hv]; exact hPm.1 u0 hu0 v hv
    have hπP_sum : ∑ v ∈ S, πP v = 1 := by
      rw [← hPm.2 u0 hu0]
      exact Finset.sum_congr rfl fun v hv => (hrank1 u0 hu0 v hv).symm
    have hsupp_Q : ∀ u ∈ S, ∀ v ∈ S, 0 < πP v → 0 < markovPow S Q m u v := fun u hu v hv hp => by
      rw [← hrank1 u hu v hv] at hp
      exact markovPow_supp_preserve_b31 S hP_nn hQ_nn hPQ_supp m u hu v hv hp
    have hkl_u : ∀ u ∈ S, finKL S πP (markovPow S Q m u) ≤ Smax := fun u hu => by
      have h1 := finKL_markovPow_nonstat_b31 S hP_nn hQ_nn hP_row hPQ_supp m u hu
      have hcon : finKL S πP (markovPow S Q m u) = finKL S (markovPow S P m u) (markovPow S Q m u) := by
        unfold finKL
        refine Finset.sum_congr rfl fun v hv => by rw [hrank1 u hu v hv]
      rw [hcon]
      exact le_trans h1 (hSmax u hu)
    have hSmax_nn : 0 ≤ Smax :=
      le_trans (finKL_nonneg_b31 S hπP_nn (hQm.1 u0 hu0) hπP_sum (hQm.2 u0 hu0) (hsupp_Q u0 hu0))
        (hkl_u u0 hu0)
    have hprod_ne : (S ×ˢ S).Nonempty := ⟨(u0, u0), Finset.mem_product.2 ⟨hu0, hu0⟩⟩
    constructor
    · unfold dobrushinTV
      simp only [hprod_ne, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun p hp => ?_
      have hp1 := (Finset.mem_product.1 hp).1
      have hp2 := (Finset.mem_product.1 hp).2
      have htri := finTV_triangle_b31 S (markovPow S Q m p.1) πP (markovPow S Q m p.2)
      have h1 : finTV S πP (markovPow S Q m p.1) ≤ Real.sqrt (Smax / 2) :=
        le_trans (fin_pinsker_b31 S hπP_nn (hQm.1 p.1 hp1) hπP_sum (hQm.2 p.1 hp1) (hsupp_Q p.1 hp1))
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hkl_u p.1 hp1) (by norm_num)))
      have h2 : finTV S πP (markovPow S Q m p.2) ≤ Real.sqrt (Smax / 2) :=
        le_trans (fin_pinsker_b31 S hπP_nn (hQm.1 p.2 hp2) hπP_sum (hQm.2 p.2 hp2) (hsupp_Q p.2 hp2))
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hkl_u p.2 hp2) (by norm_num)))
      have h2eq : 2 * Real.sqrt (Smax / 2) = Real.sqrt (2 * Smax) := by
        have h2sq : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc 2 * Real.sqrt (Smax / 2)
            = Real.sqrt 4 * Real.sqrt (Smax / 2) := by rw [← h2sq]
          _ = Real.sqrt (4 * (Smax / 2)) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (2 * Smax) := by congr 1; ring
      rw [finTV_symm_b31 S (markovPow S Q m p.1) πP] at htri
      linarith
    · unfold dobrushinTV
      simp only [hprod_ne, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun p hp => ?_
      have hp1 := (Finset.mem_product.1 hp).1
      have hp2 := (Finset.mem_product.1 hp).2
      have hov := jensen_kl_overlap_b31 S hπP_nn (hQm.1 p.1 hp1) (hQm.1 p.2 hp2)
        hπP_sum (hQm.2 p.1 hp1) (hQm.2 p.2 hp2)
        (fun v hv hvp => ⟨hsupp_Q p.1 hp1 v hv hvp, hsupp_Q p.2 hp2 v hv hvp⟩)
      have hkl_sum : finKL S πP (markovPow S Q m p.1) + finKL S πP (markovPow S Q m p.2) ≤ 2 * Smax := by
        linarith [hkl_u p.1 hp1, hkl_u p.2 hp2]
      have hexp_le : Real.exp (-(2 * Smax + 2 * Real.exp (-1))) ≤
          Real.exp (-(finKL S πP (markovPow S Q m p.1) +
            finKL S πP (markovPow S Q m p.2) + 2 * Real.exp (-1))) :=
        Real.exp_le_exp.2 (by linarith)
      linarith

/-! ============================================================================================
    §4. Collatz `1`-Step Kernel KL Identity, Exact Jump Chains `M_z` & `M_L`, Exact Finite-Sum
        Excursion KL Inequality, & UNCONDITIONAL End-to-End `⟨π_B, d_B⟩` / Knockout Bridge
    ============================================================================================ -/

private lemma pow_two_period_mod_pow_three_b31 (L : ℕ) (hL : 1 ≤ L) :
    2 ^ (2 * 3 ^ (L - 1)) % 3 ^ L = 1 := by
  induction L with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hprev := ih hk1
      have h3k_pos : 0 < 3 ^ (k + 1) := pow_three_pos_b31 (k + 1)
      have hge1 : 1 ≤ 2 ^ (2 * 3 ^ k) := Nat.one_le_pow _ _ (by norm_num)
      have hdvd : 3 ^ (k + 1) ∣ 2 ^ (2 * 3 ^ k) - 1 := by
        have hq := Nat.div_add_mod (2 ^ (2 * 3 ^ k)) (3 ^ (k + 1))
        refine ⟨2 ^ (2 * 3 ^ k) / 3 ^ (k + 1), ?_⟩
        rw [show k + 1 - 1 = k by omega] at hprev
        omega
      rcases hdvd with ⟨t, ht⟩
      have hval : 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * t := by omega
      have hexp : 2 * 3 ^ (k + 1) = (2 * 3 ^ k) * 3 := by rw [pow_succ]; ring
      have hcub : 2 ^ (2 * 3 ^ (k + 1)) = 1 + 3 ^ (k + 2) * (t + 3 ^ (k + 1) * t ^ 2 + 3 ^ (2 * k + 1) * t ^ 3) := by
        rw [hexp, pow_mul, hval]
        have h3k2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
        have h3sq : 3 ^ (k + 1) * 3 ^ (k + 1) = 3 ^ (k + 2) * 3 ^ k := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h3cub : 3 ^ (k + 1) * 3 ^ (k + 1) * 3 ^ (k + 1) = 3 ^ (k + 2) * 3 ^ (2 * k + 1) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        calc (1 + 3 ^ (k + 1) * t) ^ 3
            = 1 + 3 * 3 ^ (k + 1) * t + 3 * (3 ^ (k + 1) * 3 ^ (k + 1)) * t ^ 2 +
                (3 ^ (k + 1) * 3 ^ (k + 1) * 3 ^ (k + 1)) * t ^ 3 := by ring
          _ = 1 + 3 ^ (k + 2) * t + 3 ^ (k + 2) * (3 ^ (k + 1) * t ^ 2) +
                3 ^ (k + 2) * (3 ^ (2 * k + 1) * t ^ 3) := by
              rw [h3k2, h3cub]; ring
          _ = 1 + 3 ^ (k + 2) * (t + 3 ^ (k + 1) * t ^ 2 + 3 ^ (2 * k + 1) * t ^ 3) := by ring
      rw [show k + 1 + 1 - 1 = k + 1 by omega, hcub, Nat.add_mul_mod_self_left]
      have hlt : 1 < 3 ^ (k + 2) := by
        have : 3 ^ 2 ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact Nat.mod_eq_of_lt hlt

private lemma dbl3_iter_eq_b31 (L n u : ℕ) (hu : u < 3 ^ L) :
    (dbl3 L)^[n] u = (2 ^ n * u) % 3 ^ L := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hu]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold dbl3
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ', mul_assoc]

private lemma dbl3_iter_period_b31 {L u : ℕ} (hL : 1 ≤ L) (hu : u < 3 ^ L) :
    (dbl3 L)^[2 * 3 ^ (L - 1)] u = u := by
  rw [dbl3_iter_eq_b31 L (2 * 3 ^ (L - 1)) u hu, Nat.mul_mod,
    pow_two_period_mod_pow_three_b31 L hL, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]

private lemma half3_iter_dbl3_iter_b31 (L n u : ℕ) (hu : u < 3 ^ L) :
    (half3 L)^[n] ((dbl3 L)^[n] u) = u ∧ (dbl3 L)^[n] ((half3 L)^[n] u) = u := by
  induction n generalizing u with
  | zero => simp
  | succ k ih =>
    have h1 : (half3 L)^[k + 1] ((dbl3 L)^[k + 1] u) = u := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        (ih (dbl3 L u) (Nat.mod_lt _ (pow_three_pos_b31 L))).1, half3_dbl3_b31 hu]
    have h2 : (dbl3 L)^[k + 1] ((half3 L)^[k + 1] u) = u := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        (ih (half3 L u) (half3_lt_b31 hu)).2, dbl3_half3_b31 hu]
    exact ⟨h1, h2⟩

private lemma half3_iter_mem_U3_b31 {L : ℕ} (hL : 1 ≤ L) (n : ℕ) {u : ℕ} (hu : u ∈ U3 L) :
    (half3 L)^[n] u ∈ U3 L := by
  induction n with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact mem_U3_half3_b31 hL ih

private lemma dbl3_iter_mem_U3_b31 {L : ℕ} (hL : 1 ≤ L) (n : ℕ) {u : ℕ} (hu : u ∈ U3 L) :
    (dbl3 L)^[n] u ∈ U3 L := by
  induction n with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact mem_U3_dbl3_b31 hL ih

private lemma sum_U3_fiber_b31 {L : ℕ} (hL : 2 ≤ L) (f : ℕ → ℝ) :
    ∑ w ∈ U3 L, f w = ∑ u ∈ Act3 L, ∑ j ∈ Finset.range 3, f (oddLift3 L u j) := by
  have hfib : ∑ w ∈ U3 L, f w = ∑ v ∈ U3 (L - 1), ∑ j ∈ Finset.range 3, f (v + j * 3 ^ (L - 1)) := by
    have h3L := pow_three_succ_pred_b31 (by omega : 1 ≤ L)
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun w _ => (w % 3 ^ (L - 1), w / 3 ^ (L - 1))) ?_ ?_ ?_ ?_
    · intro w hw
      have hw' := mem_U3_iff_b31.1 hw
      rw [Finset.mem_product, mem_U3_iff_b31, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt _ (pow_three_pos_b31 _), ?_⟩, ?_⟩
      · have hm : w % 3 ^ (L - 1) % 3 = w % 3 :=
          Nat.mod_mod_of_dvd w ⟨3 ^ (L - 2), pow_three_succ_pred_b31 (by omega)⟩
        rw [hm]; exact hw'.2
      · rw [Nat.div_lt_iff_lt_mul (pow_three_pos_b31 _)]; rw [← h3L]; exact hw'.1
    · intro a ha b hb hab
      have h1 : a % 3 ^ (L - 1) = b % 3 ^ (L - 1) := congrArg Prod.fst hab
      have h2 : a / 3 ^ (L - 1) = b / 3 ^ (L - 1) := congrArg Prod.snd hab
      have ha' := Nat.div_add_mod a (3 ^ (L - 1))
      have hb' := Nat.div_add_mod b (3 ^ (L - 1))
      calc a = 3 ^ (L - 1) * (a / 3 ^ (L - 1)) + a % 3 ^ (L - 1) := ha'.symm
        _ = 3 ^ (L - 1) * (b / 3 ^ (L - 1)) + b % 3 ^ (L - 1) := by rw [h1, h2]
        _ = b := hb'
    · intro p hp
      rw [Finset.mem_product, mem_U3_iff_b31, Finset.mem_range] at hp
      refine ⟨p.1 + p.2 * 3 ^ (L - 1), ?_, ?_⟩
      · rw [mem_U3_iff_b31]
        have h3p := pow_three_succ_pred_b31 (by omega : 1 ≤ L - 1)
        refine ⟨by rw [h3L]; nlinarith [hp.1.1, hp.2], ?_⟩
        rw [h3p, show p.1 + p.2 * (3 * 3 ^ (L - 1 - 1)) = p.1 + 3 * (p.2 * 3 ^ (L - 1 - 1)) by ring,
          Nat.add_mul_mod_self_left]
        exact hp.1.2
      · ext
        · dsimp only
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1.1]
        · dsimp only
          rw [Nat.add_mul_div_right _ _ (pow_three_pos_b31 _), Nat.div_eq_of_lt hp.1.1, zero_add]
    · intro w _
      dsimp only
      have hq := Nat.div_add_mod w (3 ^ (L - 1))
      congr 1; linarith
  rw [hfib, ← sum_Act3_oddBase3_b31 hL (fun v => ∑ j ∈ Finset.range 3, f (v + j * 3 ^ (L - 1)))]
  rfl

private lemma klStepTB_exact_and_nonneg_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {u : ℕ} (hu : u ∈ U3 L) :
    0 ≤ klStepTB γ L u ∧
    klStepTB γ L u =
      -pbDefect L γ (perronZ γ L) u +
        if u % 9 = 2 ∨ u % 9 = 8 then
          let A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                              (perronZ γ L (oddLift3 L u 1))
                              (perronZ γ L (oddLift3 L u 2))
          let G := geomMean3 (perronZ γ L (oddLift3 L u 0))
                             (perronZ γ L (oddLift3 L u 1))
                             (perronZ γ L (oddLift3 L u 2))
          pActT γ L u * (Real.log (A / G) +
            (perronZ γ L (oddLift3 L u 0) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 0) / A) +
            (perronZ γ L (oddLift3 L u 1) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 1) / A) +
            (perronZ γ L (oddLift3 L u 2) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 2) / A))
        else 0 := by
  have hz_pos : 0 < perronZ γ L u := perronZ_pos_b31 (by omega) γ hu
  have hzd_pos : 0 < perronZ γ L (dbl3 L u) := perronZ_pos_b31 (by omega) γ (mem_U3_dbl3_b31 (by omega) hu)
  have hh_pos : 0 < h3 γ := h3_pos_b31 γ
  have hw2_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have htot_pos : 0 < bellmanOp L γ geomMean3 (perronZ γ L) u := by
    unfold bellmanOp
    split_ifs with hact
    · have huA : u ∈ Act3 L := mem_Act3_iff_b31.2 ⟨(mem_U3_iff_b31.1 hu).1, hact⟩
      have hG := (am_div_gm_harnack_bound_b31 hL hγ1 huA).2.1
      have h2 : 0 < ((3 : ℝ) / 2) ^ γ * geomMean3 (perronZ γ L (oddLift3 L u 0))
          (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2)) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hG
      linarith [mul_pos hw2_pos hzd_pos]
    · rw [add_zero]; exact mul_pos hw2_pos hzd_pos
  have hdbl_rat : pDblT γ L u / pDblB γ L u = Real.exp (-pbDefect L γ (perronZ γ L) u) := by
    unfold pDblT pDblB pbDoubleWeight pbDefect
    rw [Real.exp_neg, Real.exp_sub, Real.exp_log hh_pos,
      Real.exp_log (div_pos htot_pos hz_pos)]
    have h1 : (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) ≠ 0 := ne_of_gt (mul_pos hw2_pos hzd_pos)
    have h2 : h3 γ ≠ 0 := ne_of_gt hh_pos
    have h3' : perronZ γ L u ≠ 0 := ne_of_gt hz_pos
    have h4 : bellmanOp L γ geomMean3 (perronZ γ L) u ≠ 0 := ne_of_gt htot_pos
    field_simp [h1, h2, h3', h4]
  by_cases hcond : u % 9 = 2 ∨ u % 9 = 8
  · have huA : u ∈ Act3 L := mem_Act3_iff_b31.2 ⟨(mem_U3_iff_b31.1 hu).1, hcond⟩
    have hAG := am_div_gm_harnack_bound_b31 hL hγ1 huA
    set z0 := perronZ γ L (oddLift3 L u 0)
    set z1 := perronZ γ L (oddLift3 L u 1)
    set z2 := perronZ γ L (oddLift3 L u 2)
    set A := arithMean3 z0 z1 z2
    set G := geomMean3 z0 z1 z2
    have hz0 : 0 < z0 := perronZ_pos_b31 (by omega) γ (mem_U3_oddLift3_b31 0 hL huA (by omega))
    have hz1 : 0 < z1 := perronZ_pos_b31 (by omega) γ (mem_U3_oddLift3_b31 1 hL huA (by omega))
    have hz2 : 0 < z2 := perronZ_pos_b31 (by omega) γ (mem_U3_oddLift3_b31 2 hL huA (by omega))
    have hA_pos : 0 < A := hAG.1
    have hG_pos : 0 < G := hAG.2.1
    have hpT_sum : pDblT γ L u + pActT γ L u = 1 := by
      have hrec := perronZ_step_rec_b31 hL γ hu
      simp only [hcond, ↓reduceIte] at hrec
      unfold pDblT pActT
      simp only [hcond, ↓reduceIte]
      rw [arithMean3_oddLift3_perronZ_b31 hL γ huA]
      have hhz : h3 γ * perronZ γ L u ≠ 0 := ne_of_gt (mul_pos hh_pos hz_pos)
      field_simp [hhz]
      linarith
    have hpB_sum : pDblB γ L u + pActB γ L u = 1 := by
      unfold pDblB pActB pbDoubleWeight pbActWeight bellmanOp
      simp only [hcond, ↓reduceIte]
      change (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) / ((2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) + ((3 : ℝ) / 2) ^ γ * G) +
          ((3 : ℝ) / 2) ^ γ * G / ((2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) + ((3 : ℝ) / 2) ^ γ * G) = 1
      have hne : (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) + ((3 : ℝ) / 2) ^ γ * G ≠ 0 := by
        simpa [bellmanOp, hcond, G] using ne_of_gt htot_pos
      field_simp [hne]
    have hpT_pos : 0 < pActT γ L u := by
      unfold pActT; simp only [hcond, ↓reduceIte]
      exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hA_pos) (mul_pos hh_pos hz_pos)
    have hpB_pos : 0 < pActB γ L u := ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu).2.2 huA).2.1
    have hpDT_pos : 0 < pDblT γ L u := div_pos (mul_pos hw2_pos hzd_pos) (mul_pos hh_pos hz_pos)
    have hpDB_pos : 0 < pDblB γ L u := div_pos (mul_pos hw2_pos hzd_pos) htot_pos
    have hact_rat : pActT γ L u / pActB γ L u = (A / G) * Real.exp (-pbDefect L γ (perronZ γ L) u) := by
      unfold pActT pActB pbActWeight pbDefect
      simp only [hcond, ↓reduceIte]
      rw [Real.exp_neg, Real.exp_sub, Real.exp_log hh_pos,
        Real.exp_log (div_pos htot_pos hz_pos)]
      change (((3 : ℝ) / 2) ^ γ * A / (h3 γ * perronZ γ L u)) /
          (((3 : ℝ) / 2) ^ γ * G / bellmanOp L γ geomMean3 (perronZ γ L) u) =
        A / G * (h3 γ / (bellmanOp L γ geomMean3 (perronZ γ L) u / perronZ γ L u))⁻¹
      have h1 : ((3 : ℝ) / 2) ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      have h2 : h3 γ ≠ 0 := ne_of_gt hh_pos
      have h3' : perronZ γ L u ≠ 0 := ne_of_gt hz_pos
      have h4 : bellmanOp L γ geomMean3 (perronZ γ L) u ≠ 0 := ne_of_gt htot_pos
      have h5 : G ≠ 0 := ne_of_gt hG_pos
      field_simp [h1, h2, h3', h4, h5]
    have hnonneg : 0 ≤ klStepTB γ L u := by
      let p4 : Fin 4 → ℝ := ![pDblT γ L u, pActT γ L u * (z0 / (3 * A)),
        pActT γ L u * (z1 / (3 * A)), pActT γ L u * (z2 / (3 * A))]
      let q4 : Fin 4 → ℝ := ![pDblB γ L u, pActB γ L u / 3, pActB γ L u / 3, pActB γ L u / 3]
      have hp4_pos : ∀ i : Fin 4, 0 < p4 i := by
        intro i; fin_cases i
        · exact hpDT_pos
        · exact mul_pos hpT_pos (div_pos hz0 (by linarith))
        · exact mul_pos hpT_pos (div_pos hz1 (by linarith))
        · exact mul_pos hpT_pos (div_pos hz2 (by linarith))
      have hq4_pos : ∀ i : Fin 4, 0 < q4 i := by
        intro i; fin_cases i
        · exact hpDB_pos
        · exact div_pos hpB_pos (by norm_num)
        · exact div_pos hpB_pos (by norm_num)
        · exact div_pos hpB_pos (by norm_num)
      have hsum_q3 : z0 / (3 * A) + z1 / (3 * A) + z2 / (3 * A) = 1 := by
        have hA_ne : A ≠ 0 := ne_of_gt hA_pos
        have h3A : z0 + z1 + z2 = 3 * A := by unfold A arithMean3; ring
        field_simp [hA_ne]; linarith
      have hp4_sum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), p4 i = 1 := by
        rw [Fin.sum_univ_four]
        dsimp only [p4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc pDblT γ L u + pActT γ L u * (z0 / (3 * A)) + pActT γ L u * (z1 / (3 * A)) +
              pActT γ L u * (z2 / (3 * A))
            = pDblT γ L u + pActT γ L u * (z0 / (3 * A) + z1 / (3 * A) + z2 / (3 * A)) := by ring
          _ = 1 := by rw [hsum_q3, mul_one, hpT_sum]
      have hq4_sum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), q4 i = 1 := by
        rw [Fin.sum_univ_four]
        dsimp only [q4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      have hkl_nn := finKL_nonneg_b31 (Finset.univ : Finset (Fin 4))
        (fun i _ => le_of_lt (hp4_pos i)) (fun i _ => le_of_lt (hq4_pos i))
        hp4_sum hq4_sum (fun i _ _ => hq4_pos i)
      have hkl_eq : finKL (Finset.univ : Finset (Fin 4)) p4 q4 = klStepTB γ L u := by
        unfold finKL klStepTB
        rw [Fin.sum_univ_four]
        simp only [hcond, ↓reduceIte]
        have hne0 : p4 0 ≠ 0 := ne_of_gt (hp4_pos 0)
        have hne1 : p4 1 ≠ 0 := ne_of_gt (hp4_pos 1)
        have hne2 : p4 2 ≠ 0 := ne_of_gt (hp4_pos 2)
        have hne3 : p4 3 ≠ 0 := ne_of_gt (hp4_pos 3)
        simp only [hne0, hne1, hne2, hne3, ↓reduceIte]
        dsimp only [p4, q4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, A, z0, z1, z2]
        ring
      rwa [hkl_eq] at hkl_nn
    refine ⟨hnonneg, ?_⟩
    unfold klStepTB
    simp only [hcond, ↓reduceIte]
    rw [hdbl_rat, Real.log_exp]
    have hlog_j : ∀ zj : ℝ, 0 < zj →
        Real.log ((pActT γ L u * (zj / (3 * A))) / (pActB γ L u / 3)) =
        Real.log (A / G) - pbDefect L γ (perronZ γ L) u + Real.log (zj / A) := fun zj hzj => by
      have hrat : (pActT γ L u * (zj / (3 * A))) / (pActB γ L u / 3) =
          (pActT γ L u / pActB γ L u) * (zj / A) := by
        have hA_ne : A ≠ 0 := ne_of_gt hA_pos
        have hpB_ne : pActB γ L u ≠ 0 := ne_of_gt hpB_pos
        field_simp [hA_ne, hpB_ne]
      rw [hrat, hact_rat,
        Real.log_mul (ne_of_gt (mul_pos (div_pos hA_pos hG_pos) (Real.exp_pos _)))
          (ne_of_gt (div_pos hzj hA_pos)),
        Real.log_mul (ne_of_gt (div_pos hA_pos hG_pos)) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp]
      ring
    change pDblT γ L u * -pbDefect L γ (perronZ γ L) u +
      pActT γ L u *
        (z0 / (3 * A) * Real.log (pActT γ L u * (z0 / (3 * A)) / (pActB γ L u / 3)) +
         z1 / (3 * A) * Real.log (pActT γ L u * (z1 / (3 * A)) / (pActB γ L u / 3)) +
         z2 / (3 * A) * Real.log (pActT γ L u * (z2 / (3 * A)) / (pActB γ L u / 3))) =
      -pbDefect L γ (perronZ γ L) u +
      pActT γ L u * (Real.log (A / G) +
        z0 / (3 * A) * Real.log (z0 / A) + z1 / (3 * A) * Real.log (z1 / A) +
        z2 / (3 * A) * Real.log (z2 / A))
    rw [hlog_j z0 hz0, hlog_j z1 hz1, hlog_j z2 hz2]
    have hsum_q3 : z0 / (3 * A) + z1 / (3 * A) + z2 / (3 * A) = 1 := by
      have hA_ne : A ≠ 0 := ne_of_gt hA_pos
      have h3A : z0 + z1 + z2 = 3 * A := by unfold A arithMean3; ring
      field_simp [hA_ne]; linarith
    have hinner : z0 / (3 * A) * (Real.log (A / G) - pbDefect L γ (perronZ γ L) u + Real.log (z0 / A)) +
        z1 / (3 * A) * (Real.log (A / G) - pbDefect L γ (perronZ γ L) u + Real.log (z1 / A)) +
        z2 / (3 * A) * (Real.log (A / G) - pbDefect L γ (perronZ γ L) u + Real.log (z2 / A)) =
        (z0 / (3 * A) + z1 / (3 * A) + z2 / (3 * A)) * (Real.log (A / G) - pbDefect L γ (perronZ γ L) u) +
          (z0 / (3 * A) * Real.log (z0 / A) + z1 / (3 * A) * Real.log (z1 / A) +
            z2 / (3 * A) * Real.log (z2 / A)) := by ring
    rw [hinner, hsum_q3, one_mul]
    have hdp : pDblT γ L u = 1 - pActT γ L u := by linarith
    rw [hdp]; ring
  · have hd0 : pbDefect L γ (perronZ γ L) u = 0 := by
      have hbd := pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu
      have hp0 : pActB γ L u = 0 := by
        unfold pActB pbActWeight; simp only [hcond, ↓reduceIte, zero_div]
      have hle := hbd.2.1; rw [hp0, mul_zero] at hle; linarith [hbd.1]
    have hkl0 : klStepTB γ L u = 0 := by
      unfold klStepTB
      simp only [hcond, ↓reduceIte, add_zero]
      rw [hdbl_rat, hd0, neg_zero, Real.exp_zero, Real.log_one, mul_zero]
    simp only [hcond, ↓reduceIte, hd0, neg_zero, add_zero, hkl0, le_refl, and_self]

private lemma sum_piZ_klStepTB_exact_and_bound_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1) :
    ∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u =
      -(∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
        (1 - (2 : ℝ) ^ (-γ) / h3 γ) * (revKL γ L + fwdKL γ L) ∧
    ∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u ≤
      (1 - (2 : ℝ) ^ (-γ) / h3 γ) * ((9 / 2 : ℝ) * fwdKL γ L) := by
  have h1 : ∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u =
      -(∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
        ∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
          (let A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                               (perronZ γ L (oddLift3 L u 1))
                               (perronZ γ L (oddLift3 L u 2))
           let G := geomMean3 (perronZ γ L (oddLift3 L u 0))
                              (perronZ γ L (oddLift3 L u 1))
                              (perronZ γ L (oddLift3 L u 2))
           Real.log (A / G) +
             (perronZ γ L (oddLift3 L u 0) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 0) / A) +
             (perronZ γ L (oddLift3 L u 1) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 1) / A) +
             (perronZ γ L (oddLift3 L u 2) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 2) / A)) := by
    have hpt : ∀ u ∈ U3 L, piZ γ L u * klStepTB γ L u =
        -(piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          if u % 9 = 2 ∨ u % 9 = 8 then
            piZ γ L u * pActT γ L u *
              (let A := arithMean3 (perronZ γ L (oddLift3 L u 0))
                                   (perronZ γ L (oddLift3 L u 1))
                                   (perronZ γ L (oddLift3 L u 2))
               let G := geomMean3 (perronZ γ L (oddLift3 L u 0))
                                  (perronZ γ L (oddLift3 L u 1))
                                  (perronZ γ L (oddLift3 L u 2))
               Real.log (A / G) +
                 (perronZ γ L (oddLift3 L u 0) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 0) / A) +
                 (perronZ γ L (oddLift3 L u 1) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 1) / A) +
                 (perronZ γ L (oddLift3 L u 2) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 2) / A))
          else 0 := fun u hu => by
      rw [(klStepTB_exact_and_nonneg_b31 hL hγ1 hu).2]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    congr 1
    unfold Act3
    rw [← Finset.sum_filter]
  have hrev_part : ∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
        Real.log (arithMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
            (perronZ γ L (oddLift3 L u 2)) /
          geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
            (perronZ γ L (oddLift3 L u 2))) =
      (1 - (2 : ℝ) ^ (-γ) / h3 γ) * revKL γ L := by
    have hpt : ∀ u ∈ Act3 L,
        piZ γ L u * pActT γ L u *
          Real.log (arithMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
              (perronZ γ L (oddLift3 L u 2)) /
            geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
              (perronZ γ L (oddLift3 L u 2))) =
        ((1 - (2 : ℝ) ^ (-γ) / h3 γ) / ((U3 (L - 1)).card : ℝ)) *
          (perronZ γ (L - 1) (oddBase3 L u) *
            Real.log (perronZ γ (L - 1) (oddBase3 L u) /
              geomMean3 (perronZ γ L (oddBase3 L u + 0 * 3 ^ (L - 1)))
                        (perronZ γ L (oddBase3 L u + 1 * 3 ^ (L - 1)))
                        (perronZ γ L (oddBase3 L u + 2 * 3 ^ (L - 1))))) := fun u hu => by
      rw [piZ_pActT_eq_one_sub_p0_mul_piHatZ_b31 hL γ hu, arithMean3_oddLift3_perronZ_b31 hL γ hu]
      unfold piHatZ oddLift3
      rw [card_U3_eq_three_mul_Act3_b31 hL, card_Act3_eq_b31 hL]
      have hc : ((U3 (L - 1)).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 (by omega))
      field_simp [hc]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum,
      sum_Act3_oddBase3_b31 hL (fun v => perronZ γ (L - 1) v *
        Real.log (perronZ γ (L - 1) v /
          geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 2 * 3 ^ (L - 1)))))]
    unfold revKL
    ring
  have hfwd_part : ∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
        (let A := arithMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
                             (perronZ γ L (oddLift3 L u 2))
         (perronZ γ L (oddLift3 L u 0) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 0) / A) +
         (perronZ γ L (oddLift3 L u 1) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 1) / A) +
         (perronZ γ L (oddLift3 L u 2) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 2) / A)) =
      (1 - (2 : ℝ) ^ (-γ) / h3 γ) * fwdKL γ L := by
    have hpt : ∀ u ∈ Act3 L,
        piZ γ L u * pActT γ L u *
          (let A := arithMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
                               (perronZ γ L (oddLift3 L u 2))
           (perronZ γ L (oddLift3 L u 0) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 0) / A) +
           (perronZ γ L (oddLift3 L u 1) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 1) / A) +
           (perronZ γ L (oddLift3 L u 2) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 2) / A)) =
        ((1 - (2 : ℝ) ^ (-γ) / h3 γ) / ((U3 L).card : ℝ)) *
          ∑ j ∈ Finset.range 3,
            perronZ γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j)) := fun u hu => by
      dsimp only
      rw [piZ_pActT_eq_one_sub_p0_mul_piHatZ_b31 hL γ hu, arithMean3_oddLift3_perronZ_b31 hL γ hu]
      have hA_ne : perronZ γ (L - 1) (oddBase3 L u) ≠ 0 :=
        ne_of_gt (perronZ_pos_b31 (by omega) γ (oddBase3_mem_U3_b31 hL hu))
      have hmod : ∀ j < 3, oddLift3 L u j % 3 ^ (L - 1) = oddBase3 L u := fun j _ => by
        unfold oddLift3
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_U3_iff_b31.1 (oddBase3_mem_U3_b31 hL hu)).1]
      have hfr : ∀ j < 3, fiberRatio γ L (oddLift3 L u j) =
          perronZ γ L (oddLift3 L u j) / perronZ γ (L - 1) (oddBase3 L u) := fun j hj => by
        unfold fiberRatio; rw [hmod j hj]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        hfr 0 (by omega), hfr 1 (by omega), hfr 2 (by omega)]
      unfold piHatZ
      have hc : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 (by omega))
      field_simp [hA_ne, hc]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum,
      ← sum_U3_fiber_b31 hL (fun w => perronZ γ L w * Real.log (fiberRatio γ L w))]
    unfold fwdKL
    ring
  have hexact : ∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u =
      -(∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
        (1 - (2 : ℝ) ^ (-γ) / h3 γ) * (revKL γ L + fwdKL γ L) := by
    rw [h1]
    have hsplit : ∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
          (let A := arithMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
                               (perronZ γ L (oddLift3 L u 2))
           let G := geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
                              (perronZ γ L (oddLift3 L u 2))
           Real.log (A / G) +
             (perronZ γ L (oddLift3 L u 0) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 0) / A) +
             (perronZ γ L (oddLift3 L u 1) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 1) / A) +
             (perronZ γ L (oddLift3 L u 2) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 2) / A)) =
        (∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
          Real.log (arithMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
              (perronZ γ L (oddLift3 L u 2)) /
            geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
              (perronZ γ L (oddLift3 L u 2)))) +
        (∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
          (let A := arithMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
                               (perronZ γ L (oddLift3 L u 2))
           (perronZ γ L (oddLift3 L u 0) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 0) / A) +
           (perronZ γ L (oddLift3 L u 1) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 1) / A) +
           (perronZ γ L (oddLift3 L u 2) / (3 * A)) * Real.log (perronZ γ L (oddLift3 L u 2) / A))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by dsimp only; ring
    rw [hsplit, hrev_part, hfwd_part]
    ring
  refine ⟨hexact, ?_⟩
  have hD_nn : 0 ≤ ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u :=
    Finset.sum_nonneg fun u hu =>
      mul_nonneg (le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ hu) (card_U3_pos_b31 (by omega))))
        (pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu).1
  have hsh := exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge.2.1 L γ hL
  have hfwd_nn : 0 ≤ fwdKL γ L := hsh.1
  have hrev_le : revKL γ L ≤ (1 / harnackMin γ L) * fwdKL γ L := hsh.2.2.1
  have hmin_ge : (2 / 7 : ℝ) ≤ harnackMin γ L := by
    have hharn := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.2.2.1
      γ L hγ1 hL
    have hne : (U3 L).Nonempty := Finset.card_pos.1 (by rw [card_U3_eq_b31 (by omega)]; positivity)
    unfold harnackMin
    simp only [hne, ↓reduceDIte]
    exact Finset.le_inf' hne _ fun u hu => (hharn u hu).1
  have hinv_le : 1 / harnackMin γ L ≤ 7 / 2 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 / 7) hmin_ge
    rw [one_div]; norm_num at h1; exact h1
  have hrev_le72 : revKL γ L ≤ (7 / 2 : ℝ) * fwdKL γ L :=
    le_trans hrev_le (mul_le_mul_of_nonneg_right hinv_le hfwd_nn)
  have h1mp0_pos : 0 < 1 - (2 : ℝ) ^ (-γ) / h3 γ := (pQ_formula_b31 (by omega : 3 ≤ 3) γ).2.1
  rw [hexact]
  have hmul : (1 - (2 : ℝ) ^ (-γ) / h3 γ) * (revKL γ L + fwdKL γ L) ≤
      (1 - (2 : ℝ) ^ (-γ) / h3 γ) * ((9 / 2 : ℝ) * fwdKL γ L) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1mp0_pos)
  linarith

/-! ### Exact Jump Chains `jumpMZ` (`M_z`) and `jumpML` (`M_L`) on `Act3 L` -/

private lemma opR0_linear_sum_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ) {v : ℕ} (hv : v ∈ U3 L) :
    opR0 γ L f v = ∑ u ∈ Act3 L, opR0 γ L (fun w => if w = u then 1 else 0) v * f u := by
  unfold opR0
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hstep : ∀ n ∈ Finset.range P,
      p0 ^ n * f (parentAct3 L ((half3 L)^[n] v)) =
      ∑ u ∈ Act3 L, (p0 ^ n * (if parentAct3 L ((half3 L)^[n] v) = u then (1 : ℝ) else 0)) * f u := by
    intro n _
    have hpa : parentAct3 L ((half3 L)^[n] v) ∈ Act3 L :=
      parentAct3_mem_Act3_b31 hL (half3_iter_mem_U3_b31 (by omega) n hv)
    have ht : ∀ u ∈ Act3 L,
        (p0 ^ n * (if parentAct3 L ((half3 L)^[n] v) = u then (1 : ℝ) else 0)) * f u =
        if u = parentAct3 L ((half3 L)^[n] v) then p0 ^ n * f (parentAct3 L ((half3 L)^[n] v)) else 0 :=
      fun u _ => by
        by_cases h : u = parentAct3 L ((half3 L)^[n] v)
        · subst h; simp
        · have h' : parentAct3 L ((half3 L)^[n] v) ≠ u := Ne.symm h
          simp [h, h']
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' (Act3 L)]
    simp [hpa]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => by ring

private lemma opR0_iter_linear_sum_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∀ (f : ℕ → ℝ) (v : ℕ), v ∈ U3 L →
      (opR0 γ L)^[m] f v =
        ∑ u ∈ Act3 L, (opR0 γ L)^[m] (fun w => if w = u then 1 else 0) v * f u := by
  induction m with
  | zero => omega
  | succ k ih =>
    intro f v hv
    cases k with
    | zero => exact opR0_linear_sum_b31 hL γ f hv
    | succ r =>
      have hk1 : 1 ≤ r + 1 := by omega
      rw [Function.iterate_succ_apply', opR0_linear_sum_b31 hL γ ((opR0 γ L)^[r + 1] f) hv]
      have hterm : ∀ w ∈ Act3 L,
          opR0 γ L (fun x => if x = w then 1 else 0) v * (opR0 γ L)^[r + 1] f w =
          ∑ u ∈ Act3 L, (opR0 γ L (fun x => if x = w then 1 else 0) v *
            (opR0 γ L)^[r + 1] (fun x => if x = u then 1 else 0) w) * f u := by
        intro w hw
        rw [ih hk1 f w (Finset.mem_filter.1 hw).1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      calc ∑ i ∈ Act3 L, opR0 γ L (fun x => if x = i then 1 else 0) v *
              (opR0 γ L)^[r + 1] (fun x => if x = u then 1 else 0) i
          = opR0 γ L ((opR0 γ L)^[r + 1] (fun x => if x = u then 1 else 0)) v :=
            (opR0_linear_sum_b31 hL γ ((opR0 γ L)^[r + 1] (fun x => if x = u then 1 else 0)) hv).symm
        _ = (opR0 γ L)^[r + 1 + 1] (fun w => if w = u then 1 else 0) v :=
            congrFun (Function.iterate_succ_apply' (opR0 γ L) (r + 1) _).symm v

private lemma opR0_const_b31 (L : ℕ) (γ c : ℝ) (v : ℕ) :
    opR0 γ L (fun _ => c) v = c := by
  unfold opR0
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hp := pQ_formula_b31 (by omega : 3 ≤ 3) γ
  have hp0_lt1 : p0 < 1 := by
    have h : 1 - p0 = pQ 3 γ := rfl
    linarith [hp.2.1]
  have hp0_pos : 0 < p0 := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (h3_pos_b31 γ)
  have h1mp0_ne : 1 - p0 ≠ 0 := by linarith
  have h1mp0P_ne : 1 - p0 ^ P ≠ 0 := by
    have hP_pos : 0 < P := by positivity
    have hlt : p0 ^ P < 1 := pow_lt_one₀ (le_of_lt hp0_pos) hp0_lt1 (ne_of_gt hP_pos)
    linarith
  have hgeom : (∑ n ∈ Finset.range P, p0 ^ n) * (1 - p0) = 1 - p0 ^ P := by
    have h := geom_sum_mul p0 P
    linarith
  rw [← Finset.sum_mul]
  have hsum : ∑ n ∈ Finset.range P, p0 ^ n = (1 - p0 ^ P) / (1 - p0) := by
    rw [eq_div_iff h1mp0_ne]; exact hgeom
  rw [hsum]
  field_simp [h1mp0_ne, h1mp0P_ne]

private lemma opR0_piHatZ_left_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ) :
    ∑ v ∈ Act3 L, piHatZ γ L v * opR0 γ L f v = ∑ u ∈ Act3 L, piHatZ γ L u * f u := by
  have hcoal := exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.2.2
  have h1_mem : 1 ∈ U3 L := by
    rw [mem_U3_iff_b31]
    have : 3 ^ 2 ≤ 3 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    exact ⟨by omega, by norm_num⟩
  have hL_f : ∀ w ∈ U3 L, (opR0 γ L)^[L] f w = ∑ u ∈ Act3 L, piHatZ γ L u * f u := fun w hw => by
    exact hcoal L γ f w hL hw
  have hlhs : (opR0 γ L)^[L] (opR0 γ L f) 1 = ∑ v ∈ Act3 L, piHatZ γ L v * opR0 γ L f v :=
    hcoal L γ (opR0 γ L f) 1 hL h1_mem
  have hrhs : (opR0 γ L)^[L] (opR0 γ L f) 1 = ∑ u ∈ Act3 L, piHatZ γ L u * f u := by
    have hcomm : (opR0 γ L)^[L] (opR0 γ L f) 1 = opR0 γ L ((opR0 γ L)^[L] f) 1 := by
      have h1 := Function.iterate_succ_apply (opR0 γ L) L f
      have h2 := Function.iterate_succ_apply' (opR0 γ L) L f
      exact congrFun (h1.symm.trans h2) 1
    rw [hcomm, opR0_linear_sum_b31 hL γ ((opR0 γ L)^[L] f) h1_mem]
    have hcongr : ∑ w ∈ Act3 L, opR0 γ L (fun x => if x = w then 1 else 0) 1 * (opR0 γ L)^[L] f w =
        ∑ w ∈ Act3 L, opR0 γ L (fun x => if x = w then 1 else 0) 1 *
          (∑ u ∈ Act3 L, piHatZ γ L u * f u) :=
      Finset.sum_congr rfl fun w hw => by rw [hL_f w (Finset.mem_filter.1 hw).1]
    rw [hcongr, ← opR0_linear_sum_b31 hL γ (fun _ => ∑ u ∈ Act3 L, piHatZ γ L u * f u) h1_mem,
      opR0_const_b31 L γ]
  linarith

private lemma jumpMZ_jumpML_props_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 ≤ jumpMZ γ L u v) ∧
    (∀ u ∈ Act3 L, ∑ v ∈ Act3 L, jumpMZ γ L u v = 1) ∧
    (∀ v ∈ Act3 L, markovPush (Act3 L) (jumpMZ γ L) (piHatZ γ L) v = piHatZ γ L v) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ u ∈ Act3 L, ∀ v ∈ Act3 L,
      markovPow (Act3 L) (jumpMZ γ L) m u v =
        piHatZ γ L v * (opR0 γ L)^[m] (fun w => if w = u then 1 else 0) v / piHatZ γ L u) ∧
    (∀ u ∈ Act3 L, ∀ v ∈ Act3 L, markovPow (Act3 L) (jumpMZ γ L) L u v = piHatZ γ L v) ∧
    (∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 ≤ jumpML γ L u v) ∧
    (∀ u ∈ Act3 L, ∑ v ∈ Act3 L, jumpML γ L u v = 1) ∧
    (∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 < jumpMZ γ L u v ↔ 0 < jumpML γ L u v) ∧
    (∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 < markovPow (Act3 L) (jumpML γ L) L u v) := by
  have hp := pQ_formula_b31 (by omega : 3 ≤ 3) γ
  have hp0_pos : 0 < (2 : ℝ) ^ (-γ) / h3 γ := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (h3_pos_b31 γ)
  have hp0_lt1 : (2 : ℝ) ^ (-γ) / h3 γ < 1 := by
    have : 1 - (2 : ℝ) ^ (-γ) / h3 γ = pQ 3 γ := rfl
    linarith [hp.2.1]
  set P := 2 * 3 ^ (L - 1)
  have hP_pos : 0 < P := by positivity
  have h1mp0P_pos : 0 < 1 - ((2 : ℝ) ^ (-γ) / h3 γ) ^ P := by
    have := pow_lt_one₀ (le_of_lt hp0_pos) hp0_lt1 (ne_of_gt hP_pos)
    linarith
  have hc0_b : ∀ w ∈ U3 L,
      0 < ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L w)) ∧
      ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L w)) < 937 / 1000 := by
    intro w hw
    have hQ := exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.1
      L γ hL hγ0 hγ1 w hw
    have hA0 : opA0Q γ L (fun _ => 1) w =
        ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L w)) := by
      unfold opA0Q; rw [mul_one]
    rw [← hA0]
    exact ⟨hQ.2.2.1, lt_of_le_of_lt hQ.2.2.2.1 hQ.2.2.2.2.1⟩
  have hA1_pos : ∀ w ∈ U3 L,
      0 < (((3 : ℝ) / 2) ^ γ / (3 * h3 γ)) *
        (geomMean3 (perronZ γ L (w % 3 ^ (L - 1) + 0 * 3 ^ (L - 1)))
                   (perronZ γ L (w % 3 ^ (L - 1) + 1 * 3 ^ (L - 1)))
                   (perronZ γ L (w % 3 ^ (L - 1) + 2 * 3 ^ (L - 1))) / perronZ γ L w) *
        Real.exp (pbDefect L γ (perronZ γ L) (parentAct3 L w)) := by
    intro w hw
    have h3L := pow_three_succ_pred_b31 (by omega : 1 ≤ L)
    have h3p := pow_three_succ_pred_b31 (by omega : 1 ≤ L - 1)
    have hw' := mem_U3_iff_b31.1 hw
    have hmemj : ∀ j < 3, w % 3 ^ (L - 1) + j * 3 ^ (L - 1) ∈ U3 L := fun j hj => by
      rw [mem_U3_iff_b31]
      have hlt : w % 3 ^ (L - 1) < 3 ^ (L - 1) := Nat.mod_lt _ (pow_three_pos_b31 _)
      refine ⟨by rw [h3L]; nlinarith, ?_⟩
      have hm1 : w % 3 ^ (L - 1) % 3 = w % 3 := Nat.mod_mod_of_dvd w ⟨3 ^ (L - 2), h3p⟩
      have h3m : 3 ^ (L - 1) % 3 = 0 := by rw [h3p]; omega
      rw [Nat.add_mod, Nat.mul_mod, h3m, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod, hm1]
      exact hw'.2
    have hG := geomMean3_pos_b31 (perronZ_pos_b31 (by omega) γ (hmemj 0 (by omega)))
      (perronZ_pos_b31 (by omega) γ (hmemj 1 (by omega)))
      (perronZ_pos_b31 (by omega) γ (hmemj 2 (by omega)))
    exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith [h3_pos_b31 γ]))
      (div_pos hG (perronZ_pos_b31 (by omega) γ hw))) (Real.exp_pos _)
  have hR0_nn : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L,
      0 ≤ opR0 γ L (fun w => if w = u then 1 else 0) v := fun u _ v _ => by
    unfold opR0; dsimp only
    refine mul_nonneg (div_nonneg (by linarith) (le_of_lt h1mp0P_pos))
      (Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg (le_of_lt hp0_pos) _) (by split_ifs <;> norm_num))
  have hKL_nn : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L,
      0 ≤ opKL γ L (fun w => if w = u then 1 else 0) v := fun u _ v hv => by
    have hvU : v ∈ U3 L := (Finset.mem_filter.1 hv).1
    unfold opKL; dsimp only
    have horb_pos : ∀ n : ℕ, 0 < ∏ j ∈ Finset.range n,
        ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v))) :=
      fun n => Finset.prod_pos fun j _ => (hc0_b _ (half3_iter_mem_U3_b31 (by omega) j hvU)).1
    have horb_lt1 : ∏ j ∈ Finset.range P,
        ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v))) < 1 := by
      have hle : ∀ n : ℕ, 1 ≤ n → ∏ j ∈ Finset.range n,
          ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v))) < 1 := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ih =>
          rw [Finset.prod_range_succ]
          have hc := hc0_b _ (half3_iter_mem_U3_b31 (by omega) k hvU)
          cases k with
          | zero => simp only [Finset.range_zero, Finset.prod_empty, one_mul]; linarith [hc.2]
          | succ r =>
            have hprev := ih (by omega)
            have hpp := horb_pos (r + 1)
            nlinarith [hc.1, hc.2]
      exact hle P (by omega)
    refine mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Finset.sum_nonneg fun n _ => ?_)
    refine mul_nonneg (le_of_lt (horb_pos n)) ?_
    unfold opA1Q
    have hcoeff := hA1_pos _ (half3_iter_mem_U3_b31 (by omega) n hvU)
    by_cases he : parentAct3 L ((half3 L)^[n] v) = u
    · simp only [he, ↓reduceIte, mul_one]; rw [← he]; exact le_of_lt hcoeff
    · simp only [he, ↓reduceIte, mul_zero, le_refl]
  have hMZ_nn : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 ≤ jumpMZ γ L u v := fun u hu v hv => by
    unfold jumpMZ
    exact div_nonneg (mul_nonneg (le_of_lt (piHatZ_pos_b31 hL γ hv)) (hR0_nn u hu v hv))
      (le_of_lt (piHatZ_pos_b31 hL γ hu))
  have hMZ_row : ∀ u ∈ Act3 L, ∑ v ∈ Act3 L, jumpMZ γ L u v = 1 := fun u hu => by
    unfold jumpMZ
    rw [← Finset.sum_div, opR0_piHatZ_left_b31 hL γ (fun w => if w = u then 1 else 0)]
    have h1 : ∑ w ∈ Act3 L, piHatZ γ L w * (if w = u then (1 : ℝ) else 0) = piHatZ γ L u := by
      have ht : ∀ w ∈ Act3 L, piHatZ γ L w * (if w = u then (1 : ℝ) else 0) =
          if w = u then piHatZ γ L u else 0 := fun w _ => by
        by_cases h : w = u
        · subst h; simp
        · simp [h]
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' (Act3 L) u]
      simp [hu]
    rw [h1, div_self (ne_of_gt (piHatZ_pos_b31 hL γ hu))]
  have hMZ_stat : ∀ v ∈ Act3 L, markovPush (Act3 L) (jumpMZ γ L) (piHatZ γ L) v = piHatZ γ L v := by
    intro v hv
    unfold markovPush jumpMZ
    have ht : ∀ u ∈ Act3 L,
        piHatZ γ L u * (piHatZ γ L v * opR0 γ L (fun w => if w = u then 1 else 0) v / piHatZ γ L u) =
        piHatZ γ L v * (opR0 γ L (fun w => if w = u then 1 else 0) v * 1) := fun u hu => by
      have hne := ne_of_gt (piHatZ_pos_b31 hL γ hu)
      field_simp [hne]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum,
      ← opR0_linear_sum_b31 hL γ (fun _ => 1) (Finset.mem_filter.1 hv).1, opR0_const_b31 L γ, mul_one]
  have hMZ_pow : ∀ (m : ℕ), 1 ≤ m → ∀ u ∈ Act3 L, ∀ v ∈ Act3 L,
      markovPow (Act3 L) (jumpMZ γ L) m u v =
        piHatZ γ L v * (opR0 γ L)^[m] (fun w => if w = u then 1 else 0) v / piHatZ γ L u := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      intro u hu v hv
      cases k with
      | zero =>
        change ∑ w ∈ Act3 L, (if u = w then (1 : ℝ) else 0) * jumpMZ γ L w v =
          piHatZ γ L v * (opR0 γ L)^[1] (fun w => if w = u then 1 else 0) v / piHatZ γ L u
        have ht : ∀ w ∈ Act3 L, (if u = w then (1 : ℝ) else 0) * jumpMZ γ L w v =
            if w = u then jumpMZ γ L u v else 0 := fun w _ => by
          by_cases h : w = u
          · subst h; simp
          · have h' : u ≠ w := Ne.symm h; simp [h, h']
        rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' (Act3 L) u]
        simp [hu, jumpMZ]
      | succ r =>
        unfold markovPow
        have ht : ∀ w ∈ Act3 L,
            markovPow (Act3 L) (jumpMZ γ L) (r + 1) u w * jumpMZ γ L w v =
            (piHatZ γ L v / piHatZ γ L u) *
              (opR0 γ L (fun x => if x = w then 1 else 0) v *
                (opR0 γ L)^[r + 1] (fun x => if x = u then 1 else 0) w) := fun w hw => by
          rw [ih (by omega) u hu w hw]
          unfold jumpMZ
          have hpw := ne_of_gt (piHatZ_pos_b31 hL γ hw)
          have hpu := ne_of_gt (piHatZ_pos_b31 hL γ hu)
          field_simp [hpw, hpu]
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum,
          ← opR0_linear_sum_b31 hL γ ((opR0 γ L)^[r + 1] (fun x => if x = u then 1 else 0))
            (Finset.mem_filter.1 hv).1,
          ← congrFun (Function.iterate_succ_apply' (opR0 γ L) (r + 1) _) v]
        ring
  have hMZ_rank1 : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L,
      markovPow (Act3 L) (jumpMZ γ L) L u v = piHatZ γ L v := fun u hu v hv => by
    rw [hMZ_pow L (by omega) u hu v hv]
    have hcoal := exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.2.2
      L γ (fun w => if w = u then 1 else 0) v hL (Finset.mem_filter.1 hv).1
    have hsum1 : ∑ w ∈ Act3 L,
          3 * perronZ γ (L - 1) (oddBase3 L w) / ((U3 L).card : ℝ) * (if w = u then (1 : ℝ) else 0) =
        piHatZ γ L u := by
      have ht : ∀ w ∈ Act3 L,
          3 * perronZ γ (L - 1) (oddBase3 L w) / ((U3 L).card : ℝ) * (if w = u then (1 : ℝ) else 0) =
          if w = u then piHatZ γ L u else 0 := fun w _ => by
        by_cases h : w = u
        · subst h; simp [piHatZ]
        · simp [h]
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' (Act3 L) u]
      simp [hu]
    rw [hcoal, hsum1, mul_div_cancel_right₀ _ (ne_of_gt (piHatZ_pos_b31 hL γ hu))]
  have hML_nn : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 ≤ jumpML γ L u v := fun u hu v hv => by
    unfold jumpML
    exact div_nonneg (mul_nonneg (le_of_lt (muZ_pos_b31 hL hγ1 hv)) (hKL_nn u hu v hv))
      (le_of_lt (muZ_pos_b31 hL hγ1 hu))
  have hML_row : ∀ u ∈ Act3 L, ∑ v ∈ Act3 L, jumpML γ L u v = 1 := fun u hu => by
    unfold jumpML
    rw [← Finset.sum_div]
    have hleft := (exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.2.1
      L γ hL hγ0 hγ1).2.1 (fun w => if w = u then 1 else 0)
    have h1 : ∑ v ∈ Act3 L, muZ γ L v * opKL γ L (fun w => if w = u then 1 else 0) v = muZ γ L u := by
      change ∑ v ∈ Act3 L, (piZ γ L v * pActB γ L v) * opKL γ L (fun w => if w = u then 1 else 0) v = _
      rw [hleft]
      have ht : ∀ w ∈ Act3 L, (piZ γ L w * pActB γ L w) * (if w = u then (1 : ℝ) else 0) =
          if w = u then muZ γ L u else 0 := fun w _ => by
        by_cases h : w = u
        · subst h; simp [muZ]
        · simp [h]
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' (Act3 L) u]
      simp [hu]
    rw [h1, div_self (ne_of_gt (muZ_pos_b31 hL hγ1 hu))]
  have hsupp_eq : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 < jumpMZ γ L u v ↔ 0 < jumpML γ L u v := by
    intro u hu v hv
    have hvU : v ∈ U3 L := (Finset.mem_filter.1 hv).1
    have hR_pos_iff : 0 < opR0 γ L (fun w => if w = u then 1 else 0) v ↔
        ∃ n ∈ Finset.range P, parentAct3 L ((half3 L)^[n] v) = u := by
      unfold opR0; dsimp only
      have hpref : 0 < (1 - (2 : ℝ) ^ (-γ) / h3 γ) / (1 - ((2 : ℝ) ^ (-γ) / h3 γ) ^ P) :=
        div_pos (by linarith) h1mp0P_pos
      rw [mul_pos_iff_of_pos_left hpref]
      constructor
      · intro hs
        by_contra hnone
        have hall0 : ∀ n ∈ Finset.range P,
            ((2 : ℝ) ^ (-γ) / h3 γ) ^ n * (if parentAct3 L ((half3 L)^[n] v) = u then (1 : ℝ) else 0) = 0 := by
          intro n hn
          have hne : parentAct3 L ((half3 L)^[n] v) ≠ u := fun heq => hnone ⟨n, hn, heq⟩
          simp [hne]
        rw [Finset.sum_eq_zero hall0] at hs; linarith
      · rintro ⟨n0, hn0, heq⟩
        have ht0 : 0 < ((2 : ℝ) ^ (-γ) / h3 γ) ^ n0 *
            (if parentAct3 L ((half3 L)^[n0] v) = u then (1 : ℝ) else 0) := by
          simp [heq, pow_pos hp0_pos]
        exact lt_of_lt_of_le ht0 (Finset.single_le_sum
          (f := fun n => ((2 : ℝ) ^ (-γ) / h3 γ) ^ n *
            (if parentAct3 L ((half3 L)^[n] v) = u then (1 : ℝ) else 0))
          (fun n _ => mul_nonneg (pow_nonneg (le_of_lt hp0_pos) _) (by
            by_cases h : parentAct3 L ((half3 L)^[n] v) = u <;> simp [h])) hn0)
    have hK_pos_iff : 0 < opKL γ L (fun w => if w = u then 1 else 0) v ↔
        ∃ n ∈ Finset.range P, parentAct3 L ((half3 L)^[n] v) = u := by
      unfold opKL; dsimp only
      have horb_pos : ∀ n : ℕ, 0 < ∏ j ∈ Finset.range n,
          ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v))) :=
        fun n => Finset.prod_pos fun j _ => (hc0_b _ (half3_iter_mem_U3_b31 (by omega) j hvU)).1
      have horb_lt1 : ∏ j ∈ Finset.range P,
          ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v))) < 1 := by
        have hle : ∀ n : ℕ, 1 ≤ n → ∏ j ∈ Finset.range n,
            ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v))) < 1 := by
          intro n hn
          induction n with
          | zero => omega
          | succ k ih =>
            rw [Finset.prod_range_succ]
            have hc := hc0_b _ (half3_iter_mem_U3_b31 (by omega) k hvU)
            cases k with
            | zero => simp only [Finset.range_zero, Finset.prod_empty, one_mul]; linarith [hc.2]
            | succ r =>
              have hprev := ih (by omega)
              have hpp := horb_pos (r + 1)
              nlinarith [hc.1, hc.2]
        exact hle P (by omega)
      have hpref : 0 < 1 / (1 - ∏ j ∈ Finset.range P,
          ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v)))) :=
        div_pos (by norm_num) (by linarith)
      rw [mul_pos_iff_of_pos_left hpref]
      constructor
      · intro hs
        by_contra hnone
        have hall0 : ∀ n ∈ Finset.range P,
            (∏ j ∈ Finset.range n, ((2 : ℝ) ^ (-γ) / h3 γ) *
              Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v)))) *
            opA1Q γ L (fun w => if w = u then 1 else 0) ((half3 L)^[n] v) = 0 := by
          intro n hn
          have hne : parentAct3 L ((half3 L)^[n] v) ≠ u := fun heq => hnone ⟨n, hn, heq⟩
          unfold opA1Q; simp [hne]
        rw [Finset.sum_eq_zero hall0] at hs; linarith
      · rintro ⟨n0, hn0, heq⟩
        have ht0 : 0 < (∏ j ∈ Finset.range n0, ((2 : ℝ) ^ (-γ) / h3 γ) *
              Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v)))) *
            opA1Q γ L (fun w => if w = u then 1 else 0) ((half3 L)^[n0] v) := by
          refine mul_pos (horb_pos n0) ?_
          unfold opA1Q
          dsimp only
          simp only [heq, ↓reduceIte, mul_one]
          rw [← heq]
          exact hA1_pos _ (half3_iter_mem_U3_b31 (by omega) n0 hvU)
        refine lt_of_lt_of_le ht0 (Finset.single_le_sum
          (f := fun n => (∏ j ∈ Finset.range n, ((2 : ℝ) ^ (-γ) / h3 γ) *
              Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v)))) *
            opA1Q γ L (fun w => if w = u then 1 else 0) ((half3 L)^[n] v))
          (fun n _ => ?_) hn0)
        refine mul_nonneg (le_of_lt (horb_pos n)) ?_
        unfold opA1Q
        have hc := hA1_pos _ (half3_iter_mem_U3_b31 (by omega) n hvU)
        by_cases h : parentAct3 L ((half3 L)^[n] v) = u
        · simp only [h, ↓reduceIte, mul_one]; rw [← h]; exact le_of_lt hc
        · simp only [h, ↓reduceIte, mul_zero, le_refl]
    unfold jumpMZ jumpML
    rw [div_pos_iff_of_pos_right (piHatZ_pos_b31 hL γ hu),
      mul_pos_iff_of_pos_left (piHatZ_pos_b31 hL γ hv),
      div_pos_iff_of_pos_right (muZ_pos_b31 hL hγ1 hu),
      mul_pos_iff_of_pos_left (muZ_pos_b31 hL hγ1 hv), hR_pos_iff, hK_pos_iff]
  have hML_pow_pos : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 < markovPow (Act3 L) (jumpML γ L) L u v := by
    intro u hu v hv
    have hMz_pos : 0 < markovPow (Act3 L) (jumpMZ γ L) L u v := by
      rw [hMZ_rank1 u hu v hv]; exact piHatZ_pos_b31 hL γ hv
    exact markovPow_supp_preserve_b31 (Act3 L) hMZ_nn hML_nn
      (fun x hx y hy h => (hsupp_eq x hx y hy).1 h) L u hu v hv hMz_pos
  exact ⟨hMZ_nn, hMZ_row, hMZ_stat, hMZ_pow, hMZ_rank1, hML_nn, hML_row, hsupp_eq, hML_pow_pos⟩

private lemma piHatB_stat_jumpML_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {πB : ℕ → ℝ} (hnn : ∀ u ∈ U3 L, 0 ≤ πB u) (hsum : ∑ u ∈ U3 L, πB u = 1)
    (hstat : ∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) :
    let ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
    let piHatB := fun u => (πB u * pActB γ L u) / ZB
    (∀ u ∈ Act3 L, 0 ≤ piHatB u) ∧
    (∑ u ∈ Act3 L, piHatB u = 1) ∧
    (∀ v ∈ Act3 L, markovPush (Act3 L) (jumpML γ L) piHatB v = piHatB v) := by
  dsimp only
  set ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
  have hZB_pos : 0 < ZB := piB_act_mass_pos_b31 hL hγ0 hγ1 hnn hsum hstat
  have hfix := ((exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.2.1
    L γ hL hγ0 hγ1).2.2 πB hnn hsum hstat).1 1
  refine ⟨fun u hu => div_nonneg (mul_nonneg (hnn u (Finset.mem_filter.1 hu).1)
      (le_of_lt ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 (Finset.mem_filter.1 hu).1).2.2 hu).2.1))
      (le_of_lt hZB_pos), ?_, ?_⟩
  · rw [← Finset.sum_div, div_self (ne_of_gt hZB_pos)]
  · intro v hv
    have hvU : v ∈ U3 L := (Finset.mem_filter.1 hv).1
    unfold markovPush jumpML
    have ht : ∀ u ∈ Act3 L,
        πB u * pActB γ L u / ZB * (muZ γ L v * opKL γ L (fun w => if w = u then 1 else 0) v / muZ γ L u) =
        (muZ γ L v / ZB) * (opKL γ L (fun w => if w = u then 1 else 0) v * (πB u / piZ γ L u)) := fun u hu => by
      have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
      have hpB_ne : pActB γ L u ≠ 0 :=
        ne_of_gt ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu).2.1
      have hpiz_ne : piZ γ L u ≠ 0 :=
        ne_of_gt (div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega)))
      have hZB_ne : ZB ≠ 0 := ne_of_gt hZB_pos
      unfold muZ
      field_simp [hpB_ne, hpiz_ne, hZB_ne]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum,
      ← opKL_linear_sum_b31 hL γ (fun u => πB u / piZ γ L u) hvU]
    have hfv := hfix v hvU
    simp only [Function.iterate_one] at hfv
    rw [hfv]
    unfold muZ
    have hpiv_ne : piZ γ L v ≠ 0 :=
      ne_of_gt (div_pos (perronZ_pos_b31 (by omega) γ hvU) (card_U3_pos_b31 (by omega)))
    have hZB_ne : ZB ≠ 0 := ne_of_gt hZB_pos
    field_simp [hpiv_ne, hZB_ne]

/-! ### Exact Finite-Sum Excursion KL Inequality (ZERO Infinite Series, ZERO Primitivity of `2`!) -/

private lemma piZ_unroll_half3_b31 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (g : ℕ → ℝ) :
    let P := 2 * 3 ^ (L - 1)
    let p0 := (2 : ℝ) ^ (-γ) / h3 γ
    ((1 - p0) / (1 - p0 ^ P)) *
      ∑ v ∈ Act3 L, piHatZ γ L v * ∑ r ∈ Finset.range P, p0 ^ r * g ((half3 L)^[r] v) =
    ∑ x ∈ U3 L, piZ γ L x * g x := by
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hp := pQ_formula_b31 (by omega : 3 ≤ 3) γ
  have hp0_pos : 0 < p0 := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (h3_pos_b31 γ)
  have hp0_lt1 : p0 < 1 := by
    have : 1 - p0 = pQ 3 γ := rfl
    linarith [hp.2.1]
  have h1mp0P_ne : 1 - p0 ^ P ≠ 0 := by
    have hP_pos : 0 < P := by positivity
    have := pow_lt_one₀ (le_of_lt hp0_pos) hp0_lt1 (ne_of_gt hP_pos)
    linarith
  have hpi_rec : ∀ y ∈ U3 L,
      piZ γ L y - p0 * piZ γ L (dbl3 L y) =
        (1 - p0) * (if y ∈ Act3 L then piHatZ γ L y else 0) := fun y hy => by
    have hrec := perronZ_step_rec_b31 hL γ hy
    have hh_ne : h3 γ ≠ 0 := ne_of_gt (h3_pos_b31 γ)
    have hc_ne : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 (by omega))
    have h1mp0 : 1 - p0 = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
      dsimp only [p0]; unfold h3 hGen; norm_num; field_simp [hh_ne]; ring
    have hmem_iff : y ∈ Act3 L ↔ y % 9 = 2 ∨ y % 9 = 8 := by
      rw [mem_Act3_iff_b31]; exact ⟨fun h => h.2, fun h => ⟨(mem_U3_iff_b31.1 hy).1, h⟩⟩
    unfold piZ piHatZ
    dsimp only [p0]
    by_cases hact : y % 9 = 2 ∨ y % 9 = 8
    · have hyA : y ∈ Act3 L := hmem_iff.2 hact
      simp only [hyA, hact, ↓reduceIte] at hrec ⊢
      rw [h1mp0]
      field_simp [hh_ne, hc_ne]
      linarith
    · have hyNA : y ∉ Act3 L := fun h => hact (hmem_iff.1 h)
      simp only [hyNA, hact, ↓reduceIte, add_zero, mul_zero] at hrec ⊢
      field_simp [hh_ne, hc_ne]
      linarith
  have hpi_unroll : ∀ x ∈ U3 L,
      piZ γ L x = ((1 - p0) / (1 - p0 ^ P)) *
        ∑ r ∈ Finset.range P, p0 ^ r * (if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0) := by
    intro x hx
    have htel : ∑ r ∈ Finset.range P,
          (p0 ^ r * piZ γ L ((dbl3 L)^[r] x) - p0 ^ (r + 1) * piZ γ L ((dbl3 L)^[r + 1] x)) =
        (1 - p0) * ∑ r ∈ Finset.range P,
          p0 ^ r * (if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hrec := hpi_rec _ (dbl3_iter_mem_U3_b31 (by omega) r hx)
      rw [Function.iterate_succ_apply', pow_succ]
      calc p0 ^ r * piZ γ L ((dbl3 L)^[r] x) - p0 ^ r * p0 * piZ γ L (dbl3 L ((dbl3 L)^[r] x))
          = p0 ^ r * (piZ γ L ((dbl3 L)^[r] x) - p0 * piZ γ L (dbl3 L ((dbl3 L)^[r] x))) := by ring
        _ = p0 ^ r * ((1 - p0) * (if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0)) := by rw [hrec]
        _ = (1 - p0) * (p0 ^ r * (if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0)) := by ring
    have hsum_tel := Finset.sum_range_sub' (fun r => p0 ^ r * piZ γ L ((dbl3 L)^[r] x)) P
    rw [pow_zero, one_mul, Function.iterate_zero_apply,
      dbl3_iter_period_b31 (by omega) (mem_U3_iff_b31.1 hx).1] at hsum_tel
    have hlhs : (1 - p0 ^ P) * piZ γ L x =
        (1 - p0) * ∑ r ∈ Finset.range P,
          p0 ^ r * (if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0) := by
      linarith
    rw [div_mul_eq_mul_div, eq_div_iff h1mp0P_ne]
    linarith
  have hrhs_eq : ∑ x ∈ U3 L, piZ γ L x * g x =
      ((1 - p0) / (1 - p0 ^ P)) *
        ∑ r ∈ Finset.range P, p0 ^ r *
          ∑ x ∈ U3 L, (if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0) * g x := by
    have h1 : ∀ x ∈ U3 L, piZ γ L x * g x =
        ((1 - p0) / (1 - p0 ^ P)) *
          ∑ r ∈ Finset.range P,
            p0 ^ r * ((if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0) * g x) := fun x hx => by
      rw [hpi_unroll x hx, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
  have hbij : ∀ r ∈ Finset.range P,
      ∑ x ∈ U3 L, (if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0) * g x =
      ∑ v ∈ Act3 L, piHatZ γ L v * g ((half3 L)^[r] v) := by
    intro r _
    have h1 : ∑ x ∈ U3 L, (if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0) * g x =
        ∑ v ∈ U3 L, (if v ∈ Act3 L then piHatZ γ L v else 0) * g ((half3 L)^[r] v) := by
      refine Finset.sum_bij (fun x _ => (dbl3 L)^[r] x)
        (fun x hx => dbl3_iter_mem_U3_b31 (by omega) r hx) ?_ ?_ ?_
      · intro a ha b hb hab
        have := congrArg ((half3 L)^[r]) hab
        rwa [(half3_iter_dbl3_iter_b31 L r a (mem_U3_iff_b31.1 ha).1).1,
          (half3_iter_dbl3_iter_b31 L r b (mem_U3_iff_b31.1 hb).1).1] at this
      · intro v hv
        exact ⟨(half3 L)^[r] v, half3_iter_mem_U3_b31 (by omega) r hv,
          (half3_iter_dbl3_iter_b31 L r v (mem_U3_iff_b31.1 hv).1).2⟩
      · intro x hx
        rw [(half3_iter_dbl3_iter_b31 L r x (mem_U3_iff_b31.1 hx).1).1]
    rw [h1]
    have h2 : ∀ v ∈ U3 L, (if v ∈ Act3 L then piHatZ γ L v else 0) * g ((half3 L)^[r] v) =
        if v % 9 = 2 ∨ v % 9 = 8 then piHatZ γ L v * g ((half3 L)^[r] v) else 0 := fun v hv => by
      by_cases hact : v % 9 = 2 ∨ v % 9 = 8
      · have hvA : v ∈ Act3 L := mem_Act3_iff_b31.2 ⟨(mem_U3_iff_b31.1 hv).1, hact⟩
        simp [hvA, hact]
      · have hvNA : v ∉ Act3 L := fun h => hact (mem_Act3_iff_b31.1 h).2
        simp [hvNA, hact]
    rw [Finset.sum_congr rfl h2]
    unfold Act3
    rw [← Finset.sum_filter]
  rw [hrhs_eq]
  congr 1
  calc ∑ v ∈ Act3 L, piHatZ γ L v * ∑ r ∈ Finset.range P, p0 ^ r * g ((half3 L)^[r] v)
      = ∑ v ∈ Act3 L, ∑ r ∈ Finset.range P, p0 ^ r * (piHatZ γ L v * g ((half3 L)^[r] v)) := by
          refine Finset.sum_congr rfl fun v _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ r ∈ Finset.range P, ∑ v ∈ Act3 L, p0 ^ r * (piHatZ γ L v * g ((half3 L)^[r] v)) :=
          Finset.sum_comm
    _ = ∑ r ∈ Finset.range P, p0 ^ r * ∑ v ∈ Act3 L, piHatZ γ L v * g ((half3 L)^[r] v) := by
          refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    _ = ∑ r ∈ Finset.range P, p0 ^ r *
          ∑ x ∈ U3 L, (if (dbl3 L)^[r] x ∈ Act3 L then piHatZ γ L ((dbl3 L)^[r] x) else 0) * g x := by
          refine Finset.sum_congr rfl fun r hr => by rw [hbij r hr]

private lemma wrap_ineq_b31 {a D : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (haD : a * Real.exp D < 1) :
    (a / (1 - a)) * D + Real.log ((1 - a * Real.exp D) / (1 - a)) ≤ 0 := by
  have h1ma_pos : 0 < 1 - a := by linarith
  have hrat_pos : 0 < (1 - a * Real.exp D) / (1 - a) := div_pos (by linarith) h1ma_pos
  have hlog := Real.log_le_sub_one_of_pos hrat_pos
  have hexp := Real.add_one_le_exp D
  have hsub : (1 - a * Real.exp D) / (1 - a) - 1 = -(a / (1 - a)) * (Real.exp D - 1) := by
    have hne : 1 - a ≠ 0 := ne_of_gt h1ma_pos
    field_simp [hne]; ring
  have hmul : (a / (1 - a)) * D ≤ (a / (1 - a)) * (Real.exp D - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (le_of_lt ha0) (le_of_lt h1ma_pos))
  linarith

private lemma jump_kl_le_one_step_kl_div_b31 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ u ∈ Act3 L, piHatZ γ L u * finKL (Act3 L) (jumpMZ γ L u) (jumpML γ L u) ≤
      (∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u) / (1 - (2 : ℝ) ^ (-γ) / h3 γ) ∧
    ∑ u ∈ Act3 L, piHatZ γ L u * finKL (Act3 L) (jumpMZ γ L u) (jumpML γ L u) ≤
      (9 / 2 : ℝ) * fwdKL γ L := by
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hp := pQ_formula_b31 (by omega : 3 ≤ 3) γ
  have hp0_pos : 0 < p0 := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (h3_pos_b31 γ)
  have hp0_lt1 : p0 < 1 := by
    have : 1 - p0 = pQ 3 γ := rfl
    linarith [hp.2.1]
  have h1mp0_pos : 0 < 1 - p0 := by linarith
  have hP_pos : 0 < P := by positivity
  have hp0P_pos : 0 < p0 ^ P := pow_pos hp0_pos P
  have hp0P_lt1 : p0 ^ P < 1 := pow_lt_one₀ (le_of_lt hp0_pos) hp0_lt1 (by omega)
  have h1mp0P_pos : 0 < 1 - p0 ^ P := by linarith
  let c0 : ℕ → ℝ := fun w => p0 * Real.exp (pbDefect L γ (perronZ γ L) (half3 L w))
  let orbP : ℕ → ℕ → ℝ := fun v n => ∏ j ∈ Finset.range n, c0 ((half3 L)^[j] v)
  let Dv : ℕ → ℝ := fun v => ∑ j ∈ Finset.range P, pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)
  have horb_exp : ∀ v ∈ U3 L, ∀ n : ℕ,
      orbP v n = p0 ^ n * Real.exp (∑ j ∈ Finset.range n, pbDefect L γ (perronZ γ L) ((half3 L)^[j + 1] v)) := by
    intro v _ n
    induction n with
    | zero => simp [orbP]
    | succ k ih =>
      dsimp only [orbP] at ih ⊢
      rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, Real.exp_add, pow_succ]
      dsimp only [c0]
      rw [Function.iterate_succ_apply']
      ring
  have horbP_eq : ∀ v ∈ U3 L, orbP v P = p0 ^ P * Real.exp (Dv v) := by
    intro v hv
    rw [horb_exp v hv P]
    congr 2
    have hshift : ∑ j ∈ Finset.range P, pbDefect L γ (perronZ γ L) ((half3 L)^[j + 1] v) =
        ∑ j ∈ Finset.range P, pbDefect L γ (perronZ γ L) ((half3 L)^[j] v) := by
      have htel := Finset.sum_range_sub (fun j => pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) P
      have hper : (half3 L)^[P] v = v := by
        have h1 := (half3_iter_dbl3_iter_b31 L P v (mem_U3_iff_b31.1 hv).1).1
        rwa [dbl3_iter_period_b31 (by omega) (mem_U3_iff_b31.1 hv).1] at h1
      rw [Function.iterate_zero_apply, hper, sub_self, Finset.sum_sub_distrib] at htel
      linarith
    exact hshift
  have horbP_lt1 : ∀ v ∈ U3 L, orbP v P < 1 := by
    intro v hv
    have hc0_b : ∀ w ∈ U3 L, 0 < c0 w ∧ c0 w < 937 / 1000 := fun w hw => by
      have hQ := exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.1
        L γ hL hγ0 hγ1 w hw
      have hA0 : opA0Q γ L (fun _ => 1) w = c0 w := by unfold opA0Q; rw [mul_one]
      rw [← hA0]
      exact ⟨hQ.2.2.1, lt_of_le_of_lt hQ.2.2.2.1 hQ.2.2.2.2.1⟩
    have hle : ∀ n : ℕ, 1 ≤ n → orbP v n < 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        dsimp only [orbP] at ih ⊢
        rw [Finset.prod_range_succ]
        have hc := hc0_b _ (half3_iter_mem_U3_b31 (by omega) k hv)
        cases k with
        | zero => simp only [Finset.range_zero, Finset.prod_empty, one_mul]; linarith [hc.2]
        | succ r =>
          have hprev := ih (by omega)
          have hpp : 0 < ∏ j ∈ Finset.range (r + 1), c0 ((half3 L)^[j] v) :=
            Finset.prod_pos fun j _ => (hc0_b _ (half3_iter_mem_U3_b31 (by omega) j hv)).1
          nlinarith [hc.1, hc.2]
    exact hle P (by omega)
  -- Unnormalized cycle-truncated excursion weights `aZ u v r` and `aB u v r`:
  let aZ : ℕ → ℕ → ℕ → ℝ := fun u v r =>
    if parentAct3 L ((half3 L)^[r] v) = u then (piHatZ γ L v / piHatZ γ L u) * (1 - p0) * p0 ^ r else 0
  let aB : ℕ → ℕ → ℕ → ℝ := fun u v r =>
    if parentAct3 L ((half3 L)^[r] v) = u then
      (muZ γ L v / muZ γ L u) * orbP v r * opA1Q γ L (fun _ => 1) ((half3 L)^[r] v)
    else 0
  have hMZ_sum : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L,
      jumpMZ γ L u v = (∑ r ∈ Finset.range P, aZ u v r) / (1 - p0 ^ P) := by
    intro u _ v _
    unfold jumpMZ opR0
    dsimp only [aZ]
    change piHatZ γ L v * ((1 - p0) / (1 - p0 ^ P) *
        ∑ r ∈ Finset.range P, p0 ^ r * if parentAct3 L ((half3 L)^[r] v) = u then (1 : ℝ) else 0) / piHatZ γ L u =
      (∑ r ∈ Finset.range P, if parentAct3 L ((half3 L)^[r] v) = u then piHatZ γ L v / piHatZ γ L u * (1 - p0) * p0 ^ r else 0) /
        (1 - p0 ^ P)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  have hML_sum : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L,
      jumpML γ L u v = (∑ r ∈ Finset.range P, aB u v r) / (1 - orbP v P) := by
    intro u _ v _
    unfold jumpML opKL
    dsimp only [aB]
    change muZ γ L v * (1 / (1 - orbP v P) *
        ∑ r ∈ Finset.range P, orbP v r * opA1Q γ L (fun w => if w = u then 1 else 0) ((half3 L)^[r] v)) / muZ γ L u =
      (∑ r ∈ Finset.range P, if parentAct3 L ((half3 L)^[r] v) = u then
        muZ γ L v / muZ γ L u * orbP v r * opA1Q γ L (fun _ => 1) ((half3 L)^[r] v) else 0) /
        (1 - orbP v P)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by
      unfold opA1Q
      by_cases h : parentAct3 L ((half3 L)^[r] v) = u <;> simp only [h, ↓reduceIte, mul_one, mul_zero] <;> ring
  -- Exact log ratio `log(aZ / aB)` when `parentAct3 L ((half3 L)^[r] v) = u`!
  have hlog_ratio : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L, ∀ r ∈ Finset.range P,
      parentAct3 L ((half3 L)^[r] v) = u →
      0 < aZ u v r ∧ 0 < aB u v r ∧
      Real.log (aZ u v r / aB u v r) =
        Real.log (perronZ γ (L - 1) (oddBase3 L v) /
            geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
              (perronZ γ L (oddLift3 L v 2))) +
          Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
          ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v) := by
    intro u hu v hv r _ hpa
    have hvU : v ∈ U3 L := (Finset.mem_filter.1 hv).1
    have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
    set w := (half3 L)^[r] v
    have hwU : w ∈ U3 L := half3_iter_mem_U3_b31 (by omega) r hvU
    have hwu_mod : w % 3 ^ (L - 1) = oddBase3 L u := by
      have h1 : parentAct3 L (w % 3 ^ (L - 1)) = u := by rw [parentAct3_mod_eq_b31 hL, hpa]
      have hwmod_U : w % 3 ^ (L - 1) ∈ U3 (L - 1) := by
        rw [mem_U3_iff_b31]
        refine ⟨Nat.mod_lt _ (pow_three_pos_b31 _), ?_⟩
        have hm : w % 3 ^ (L - 1) % 3 = w % 3 :=
          Nat.mod_mod_of_dvd w ⟨3 ^ (L - 2), pow_three_succ_pred_b31 (by omega)⟩
        rw [hm]; exact (mem_U3_iff_b31.1 hwU).2
      rw [← h1, oddBase3_parentAct3_b31 hL hwmod_U]
    have hG_eq_u : geomMean3 (perronZ γ L (w % 3 ^ (L - 1) + 0 * 3 ^ (L - 1)))
        (perronZ γ L (w % 3 ^ (L - 1) + 1 * 3 ^ (L - 1)))
        (perronZ γ L (w % 3 ^ (L - 1) + 2 * 3 ^ (L - 1))) =
        geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
          (perronZ γ L (oddLift3 L u 2)) := by
      unfold oddLift3; rw [hwu_mod]
    have hmu_formula : ∀ x ∈ Act3 L,
        muZ γ L x = (3 * (1 - p0) / ((U3 L).card : ℝ)) *
          geomMean3 (perronZ γ L (oddLift3 L x 0)) (perronZ γ L (oddLift3 L x 1))
            (perronZ γ L (oddLift3 L x 2)) *
          Real.exp (pbDefect L γ (perronZ γ L) x) := fun x hx => by
      have hxU : x ∈ U3 L := (Finset.mem_filter.1 hx).1
      have hcond := (mem_Act3_iff_b31.1 hx).2
      have hG_pos := (am_div_gm_harnack_bound_b31 hL hγ1 hx).2.1
      have htot_pos : 0 < bellmanOp L γ geomMean3 (perronZ γ L) x := by
        have hpB := ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 hxU).2.2 hx).2.1
        unfold pActB pbActWeight at hpB; simp only [hcond, ↓reduceIte] at hpB
        exact (div_pos_iff_of_pos_left (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hG_pos)).1 hpB
      have hexp : Real.exp (pbDefect L γ (perronZ γ L) x) =
          h3 γ * perronZ γ L x / bellmanOp L γ geomMean3 (perronZ γ L) x := by
        unfold pbDefect
        rw [Real.exp_sub, Real.exp_log (h3_pos_b31 γ),
          Real.exp_log (div_pos htot_pos (perronZ_pos_b31 (by omega) γ hxU)), div_div_eq_mul_div]
      have h1mp0 : 1 - p0 = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
        dsimp only [p0]; unfold h3 hGen; norm_num; field_simp [ne_of_gt (h3_pos_b31 γ)]; ring
      unfold muZ piZ pActB pbActWeight
      simp only [hcond, ↓reduceIte]
      rw [hexp, h1mp0]
      have hh_ne : h3 γ ≠ 0 := ne_of_gt (h3_pos_b31 γ)
      have hc_ne : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 (by omega))
      have ht_ne : bellmanOp L γ geomMean3 (perronZ γ L) x ≠ 0 := ne_of_gt htot_pos
      field_simp [hh_ne, hc_ne, ht_ne]
    set Gv := geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                        (perronZ γ L (oddLift3 L v 2))
    set Gu := geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
                        (perronZ γ L (oddLift3 L u 2))
    have hGv_pos : 0 < Gv := (am_div_gm_harnack_bound_b31 hL hγ1 hv).2.1
    have hGu_pos : 0 < Gu := (am_div_gm_harnack_bound_b31 hL hγ1 hu).2.1
    have hzv_pos : 0 < perronZ γ (L - 1) (oddBase3 L v) :=
      perronZ_pos_b31 (by omega) γ (oddBase3_mem_U3_b31 hL hv)
    have hzu_pos : 0 < perronZ γ (L - 1) (oddBase3 L u) :=
      perronZ_pos_b31 (by omega) γ (oddBase3_mem_U3_b31 hL hu)
    have hzw_pos : 0 < perronZ γ L w := perronZ_pos_b31 (by omega) γ hwU
    have hpa' : parentAct3 L ((half3 L)^[r] v) = u := hpa
    have haZ_eq : aZ u v r = (perronZ γ (L - 1) (oddBase3 L v) / perronZ γ (L - 1) (oddBase3 L u)) *
        (1 - p0) * p0 ^ r := by
      dsimp only [aZ]; simp only [hpa', ↓reduceIte]
      unfold piHatZ
      have hc_ne : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_b31 (by omega))
      field_simp [hc_ne]
    have haB_eq : aB u v r = (Gv / perronZ γ L w) * (1 - p0) * p0 ^ r *
        Real.exp (∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) := by
      dsimp only [aB]; simp only [hpa', ↓reduceIte]
      rw [hmu_formula v hv, hmu_formula u hu, horb_exp v hvU r]
      unfold opA1Q
      rw [hpa, hG_eq_u, mul_one]
      have h1mp0 : ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) = 1 - p0 := by
        dsimp only [p0]; unfold h3 hGen; norm_num; field_simp [ne_of_gt (h3_pos_b31 γ)]; ring
      rw [h1mp0]
      have hsum_split : ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v) =
          pbDefect L γ (perronZ γ L) v +
            ∑ j ∈ Finset.range r, pbDefect L γ (perronZ γ L) ((half3 L)^[j + 1] v) := by
        rw [Finset.sum_range_succ', Function.iterate_zero_apply, add_comm]
      rw [hsum_split, Real.exp_add]
      have h1 : 3 * (1 - p0) / ((U3 L).card : ℝ) ≠ 0 :=
        ne_of_gt (div_pos (by linarith) (card_U3_pos_b31 (by omega)))
      have h2 : Gu ≠ 0 := ne_of_gt hGu_pos
      have h3' : Real.exp (pbDefect L γ (perronZ γ L) u) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have h4 : perronZ γ L w ≠ 0 := ne_of_gt hzw_pos
      change (3 * (1 - p0) / ((U3 L).card : ℝ) * Gv * Real.exp (pbDefect L γ (perronZ γ L) v)) /
          (3 * (1 - p0) / ((U3 L).card : ℝ) * Gu * Real.exp (pbDefect L γ (perronZ γ L) u)) *
          (p0 ^ r * Real.exp (∑ j ∈ Finset.range r, pbDefect L γ (perronZ γ L) ((half3 L)^[j + 1] v))) *
          ((1 - p0) * (Gu / perronZ γ L w) * Real.exp (pbDefect L γ (perronZ γ L) u)) =
        Gv / perronZ γ L w * (1 - p0) * p0 ^ r *
          (Real.exp (pbDefect L γ (perronZ γ L) v) *
            Real.exp (∑ j ∈ Finset.range r, pbDefect L γ (perronZ γ L) ((half3 L)^[j + 1] v)))
      field_simp [h1, h2, h3', h4]
      exact div_self (ne_of_gt (card_U3_pos_b31 (by omega)))
    have haZ_pos : 0 < aZ u v r := by
      rw [haZ_eq]; exact mul_pos (mul_pos (div_pos hzv_pos hzu_pos) h1mp0_pos) (pow_pos hp0_pos r)
    have haB_pos : 0 < aB u v r := by
      rw [haB_eq]
      exact mul_pos (mul_pos (mul_pos (div_pos hGv_pos hzw_pos) h1mp0_pos) (pow_pos hp0_pos r))
        (Real.exp_pos _)
    refine ⟨haZ_pos, haB_pos, ?_⟩
    have hrat : aZ u v r / aB u v r =
        (perronZ γ (L - 1) (oddBase3 L v) / Gv) * fiberRatio γ L w /
          Real.exp (∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) := by
      rw [haZ_eq, haB_eq]
      unfold fiberRatio
      rw [hwu_mod]
      have h1 : 1 - p0 ≠ 0 := ne_of_gt h1mp0_pos
      have h2 : p0 ^ r ≠ 0 := ne_of_gt (pow_pos hp0_pos r)
      have h3' : Gv ≠ 0 := ne_of_gt hGv_pos
      have h4 : perronZ γ (L - 1) (oddBase3 L u) ≠ 0 := ne_of_gt hzu_pos
      have h5 : perronZ γ L w ≠ 0 := ne_of_gt hzw_pos
      have h6 : Real.exp (∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) ≠ 0 :=
        ne_of_gt (Real.exp_pos _)
      field_simp [h1, h2, h3', h4, h5, h6]
    rw [hrat, Real.log_div (ne_of_gt (mul_pos (div_pos hzv_pos hGv_pos)
        (by unfold fiberRatio; rw [hwu_mod]; exact div_pos hzw_pos hzu_pos)))
      (ne_of_gt (Real.exp_pos _)),
      Real.log_mul (ne_of_gt (div_pos hzv_pos hGv_pos))
        (ne_of_gt (by unfold fiberRatio; rw [hwu_mod]; exact div_pos hzw_pos hzu_pos)),
      Real.log_exp]
  -- Apply finite Log-Sum Inequality over `r ∈ range P` on every `(u, v) ∈ Act3 L × Act3 L`!
  have hpt_uv : ∀ u ∈ Act3 L, ∀ v ∈ Act3 L,
      piHatZ γ L u * (if jumpMZ γ L u v = 0 then 0 else jumpMZ γ L u v * Real.log (jumpMZ γ L u v / jumpML γ L u v)) ≤
        ((1 - p0) / (1 - p0 ^ P)) * piHatZ γ L v *
          ∑ r ∈ Finset.range P,
            (if parentAct3 L ((half3 L)^[r] v) = u then
              p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                  geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                    (perronZ γ L (oddLift3 L v 2))) +
                Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
                ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v))
            else 0) +
        piHatZ γ L u * jumpMZ γ L u v * Real.log ((1 - orbP v P) / (1 - p0 ^ P)) := by
    intro u hu v hv
    have hprops := jumpMZ_jumpML_props_b31 hL hγ0 hγ1
    by_cases hmz0 : jumpMZ γ L u v = 0
    · simp only [hmz0, ↓reduceIte, mul_zero, zero_mul, add_zero]
      have hnone : ∀ r ∈ Finset.range P, parentAct3 L ((half3 L)^[r] v) ≠ u := by
        intro r hr hpa
        have haZ_pos := (hlog_ratio u hu v hv r hr hpa).1
        have hsum_pos : 0 < ∑ k ∈ Finset.range P, aZ u v k :=
          lt_of_lt_of_le haZ_pos (Finset.single_le_sum (fun k _ => by
            dsimp only [aZ]; split_ifs
            · exact mul_nonneg (mul_nonneg (div_nonneg (le_of_lt (piHatZ_pos_b31 hL γ hv))
                (le_of_lt (piHatZ_pos_b31 hL γ hu))) (le_of_lt h1mp0_pos)) (pow_nonneg (le_of_lt hp0_pos) _)
            · exact le_rfl) hr)
        have hmz_pos : 0 < jumpMZ γ L u v := by rw [hMZ_sum u hu v hv]; exact div_pos hsum_pos h1mp0P_pos
        linarith
      have hsum0 : ∑ r ∈ Finset.range P, (if parentAct3 L ((half3 L)^[r] v) = u then
            p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                  (perronZ γ L (oddLift3 L v 2))) +
              Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
              ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v))
          else 0) = 0 := Finset.sum_eq_zero fun r hr => by simp [hnone r hr]
      rw [hsum0, mul_zero]
    · simp only [hmz0, ↓reduceIte]
      have hmz_pos : 0 < jumpMZ γ L u v := lt_of_le_of_ne (hprops.1 u hu v hv) (Ne.symm hmz0)
      have hml_pos : 0 < jumpML γ L u v := (hprops.2.2.2.2.2.2.2.1 u hu v hv).1 hmz_pos
      have hSA_pos : 0 < ∑ r ∈ Finset.range P, aZ u v r := by
        rw [hMZ_sum u hu v hv] at hmz_pos
        exact (div_pos_iff_of_pos_right h1mp0P_pos).1 hmz_pos
      have h1mC_pos : 0 < 1 - orbP v P := by linarith [horbP_lt1 v (Finset.mem_filter.1 hv).1]
      have hSB_pos : 0 < ∑ r ∈ Finset.range P, aB u v r := by
        rw [hML_sum u hu v hv] at hml_pos
        exact (div_pos_iff_of_pos_right h1mC_pos).1 hml_pos
      have hls := (fin_log_sum_ineq_b31 (Finset.range P) (p := aZ u v) (q := aB u v)
        (fun r hr => by
          by_cases h : parentAct3 L ((half3 L)^[r] v) = u
          · exact le_of_lt (hlog_ratio u hu v hv r hr h).1
          · dsimp only [aZ]; simp [h])
        (fun r hr => by
          by_cases h : parentAct3 L ((half3 L)^[r] v) = u
          · exact le_of_lt (hlog_ratio u hu v hv r hr h).2.1
          · dsimp only [aB]; simp [h])
        (fun r hr hp_pos => by
          by_cases h : parentAct3 L ((half3 L)^[r] v) = u
          · exact (hlog_ratio u hu v hv r hr h).2.1
          · dsimp only [aZ] at hp_pos; simp [h] at hp_pos)
        hSA_pos).2
      have hsplit_log : Real.log (jumpMZ γ L u v / jumpML γ L u v) =
          Real.log ((∑ r ∈ Finset.range P, aZ u v r) / (∑ r ∈ Finset.range P, aB u v r)) +
            Real.log ((1 - orbP v P) / (1 - p0 ^ P)) := by
        rw [hMZ_sum u hu v hv, hML_sum u hu v hv]
        have hrat : ((∑ r ∈ Finset.range P, aZ u v r) / (1 - p0 ^ P)) /
              ((∑ r ∈ Finset.range P, aB u v r) / (1 - orbP v P)) =
            ((∑ r ∈ Finset.range P, aZ u v r) / (∑ r ∈ Finset.range P, aB u v r)) *
              ((1 - orbP v P) / (1 - p0 ^ P)) := by
          have h1 := ne_of_gt h1mp0P_pos; have h2 := ne_of_gt h1mC_pos; have h3' := ne_of_gt hSB_pos
          field_simp [h1, h2, h3']
        rw [hrat, Real.log_mul (ne_of_gt (div_pos hSA_pos hSB_pos)) (ne_of_gt (div_pos h1mC_pos h1mp0P_pos))]
      have hfinKL_eq : (piHatZ γ L u / (1 - p0 ^ P)) * finKL (Finset.range P) (aZ u v) (aB u v) =
          ((1 - p0) / (1 - p0 ^ P)) * piHatZ γ L v *
            ∑ r ∈ Finset.range P,
              (if parentAct3 L ((half3 L)^[r] v) = u then
                p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                    geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                      (perronZ γ L (oddLift3 L v 2))) +
                  Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
                  ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v))
              else 0) := by
        unfold finKL
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        by_cases hpa : parentAct3 L ((half3 L)^[r] v) = u
        · have hlr := hlog_ratio u hu v hv r hr hpa
          have haZ_ne : aZ u v r ≠ 0 := ne_of_gt hlr.1
          simp only [hpa, haZ_ne, ↓reduceIte]
          rw [hlr.2.2]
          dsimp only [aZ]; simp only [hpa, ↓reduceIte]
          have hpu_ne := ne_of_gt (piHatZ_pos_b31 hL γ hu)
          field_simp [hpu_ne]
        · have haZ0 : aZ u v r = 0 := by dsimp only [aZ]; simp [hpa]
          simp [hpa, haZ0]
      rw [hsplit_log]
      have h1 : piHatZ γ L u * (jumpMZ γ L u v *
            (Real.log ((∑ r ∈ Finset.range P, aZ u v r) / (∑ r ∈ Finset.range P, aB u v r)) +
              Real.log ((1 - orbP v P) / (1 - p0 ^ P)))) =
          (piHatZ γ L u / (1 - p0 ^ P)) *
            ((∑ r ∈ Finset.range P, aZ u v r) *
              Real.log ((∑ r ∈ Finset.range P, aZ u v r) / (∑ r ∈ Finset.range P, aB u v r))) +
          piHatZ γ L u * jumpMZ γ L u v * Real.log ((1 - orbP v P) / (1 - p0 ^ P)) := by
        rw [hMZ_sum u hu v hv]; ring
      rw [h1, ← hfinKL_eq]
      have hmul := mul_le_mul_of_nonneg_left hls (div_nonneg (le_of_lt (piHatZ_pos_b31 hL γ hu)) (le_of_lt h1mp0P_pos))
      linarith
  -- Sum `hpt_uv` over `u ∈ Act3 L, v ∈ Act3 L`!
  have hsum_all := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpt_uv u hu v hv
  have hlhs_eq : ∑ u ∈ Act3 L, ∑ v ∈ Act3 L,
        piHatZ γ L u * (if jumpMZ γ L u v = 0 then 0 else jumpMZ γ L u v * Real.log (jumpMZ γ L u v / jumpML γ L u v)) =
      ∑ u ∈ Act3 L, piHatZ γ L u * finKL (Act3 L) (jumpMZ γ L u) (jumpML γ L u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold finKL; rw [Finset.mul_sum]
  -- Collapse the `u` sum on the RHS!
  have hprops := jumpMZ_jumpML_props_b31 hL hγ0 hγ1
  have hrhs_wrap : ∑ u ∈ Act3 L, ∑ v ∈ Act3 L,
        piHatZ γ L u * jumpMZ γ L u v * Real.log ((1 - orbP v P) / (1 - p0 ^ P)) =
      ∑ v ∈ Act3 L, piHatZ γ L v * Real.log ((1 - orbP v P) / (1 - p0 ^ P)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact hprops.2.2.1 v hv
  have hrhs_main : ∑ u ∈ Act3 L, ∑ v ∈ Act3 L,
        ((1 - p0) / (1 - p0 ^ P)) * piHatZ γ L v *
          ∑ r ∈ Finset.range P,
            (if parentAct3 L ((half3 L)^[r] v) = u then
              p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                  geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                    (perronZ γ L (oddLift3 L v 2))) +
                Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
                ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v))
            else 0) =
      ((1 - p0) / (1 - p0 ^ P)) *
        ∑ v ∈ Act3 L, piHatZ γ L v *
          ∑ r ∈ Finset.range P,
            p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                  (perronZ γ L (oddLift3 L v 2))) +
              Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
              ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← mul_assoc]
    have hpull : ∑ u ∈ Act3 L, ((1 - p0) / (1 - p0 ^ P)) * piHatZ γ L v *
          ∑ r ∈ Finset.range P,
            (if parentAct3 L ((half3 L)^[r] v) = u then
              p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                  geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                    (perronZ γ L (oddLift3 L v 2))) +
                Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
                ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v))
            else 0) =
        ((1 - p0) / (1 - p0 ^ P)) * piHatZ γ L v *
          ∑ u ∈ Act3 L, ∑ r ∈ Finset.range P,
            (if parentAct3 L ((half3 L)^[r] v) = u then
              p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                  geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                    (perronZ γ L (oddLift3 L v 2))) +
                Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
                ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v))
            else 0) := (Finset.mul_sum _ _ _).symm
    rw [hpull]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpa : parentAct3 L ((half3 L)^[r] v) ∈ Act3 L :=
      parentAct3_mem_Act3_b31 hL (half3_iter_mem_U3_b31 (by omega) r (Finset.mem_filter.1 hv).1)
    rw [Finset.sum_ite_eq (Act3 L)]
    simp [hpa]
  -- Evaluate the 3 terms of `hrhs_main`:
  -- Term 1 (`log(AM/GM)`): equals `revKL γ L`!
  have hterm1 : ((1 - p0) / (1 - p0 ^ P)) *
        ∑ v ∈ Act3 L, piHatZ γ L v * ∑ r ∈ Finset.range P,
          p0 ^ r * Real.log (perronZ γ (L - 1) (oddBase3 L v) /
            geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
              (perronZ γ L (oddLift3 L v 2))) =
      revKL γ L := by
    have hgeom : ∑ r ∈ Finset.range P, p0 ^ r = (1 - p0 ^ P) / (1 - p0) := by
      have h := geom_sum_mul p0 P
      rw [eq_div_iff (ne_of_gt h1mp0_pos)]; linarith
    have hinner : ∀ v ∈ Act3 L,
        ∑ r ∈ Finset.range P, p0 ^ r * Real.log (perronZ γ (L - 1) (oddBase3 L v) /
          geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
            (perronZ γ L (oddLift3 L v 2))) =
        ((1 - p0 ^ P) / (1 - p0)) * Real.log (perronZ γ (L - 1) (oddBase3 L v) /
          geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
            (perronZ γ L (oddLift3 L v 2))) := fun v _ => by
      rw [← Finset.sum_mul, hgeom]
    rw [Finset.sum_congr rfl fun v hv => by rw [hinner v hv]]
    have hpull : ((1 - p0) / (1 - p0 ^ P)) *
        ∑ v ∈ Act3 L, piHatZ γ L v * (((1 - p0 ^ P) / (1 - p0)) *
          Real.log (perronZ γ (L - 1) (oddBase3 L v) /
            geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
              (perronZ γ L (oddLift3 L v 2)))) =
        ∑ v ∈ Act3 L, piHatZ γ L v *
          Real.log (perronZ γ (L - 1) (oddBase3 L v) /
            geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
              (perronZ γ L (oddLift3 L v 2))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 := ne_of_gt h1mp0_pos; have h2 := ne_of_gt h1mp0P_pos
      field_simp [h1, h2]
    rw [hpull]
    have hpt : ∀ v ∈ Act3 L,
        piHatZ γ L v * Real.log (perronZ γ (L - 1) (oddBase3 L v) /
            geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
              (perronZ γ L (oddLift3 L v 2))) =
        (1 / ((U3 (L - 1)).card : ℝ)) * (perronZ γ (L - 1) (oddBase3 L v) *
          Real.log (perronZ γ (L - 1) (oddBase3 L v) /
            geomMean3 (perronZ γ L (oddBase3 L v + 0 * 3 ^ (L - 1)))
                      (perronZ γ L (oddBase3 L v + 1 * 3 ^ (L - 1)))
                      (perronZ γ L (oddBase3 L v + 2 * 3 ^ (L - 1))))) := fun v _ => by
      unfold piHatZ oddLift3
      rw [card_U3_eq_three_mul_Act3_b31 hL, card_Act3_eq_b31 hL]
      have hc := ne_of_gt (card_U3_pos_b31 (by omega : 1 ≤ L - 1))
      field_simp [hc]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum,
      sum_Act3_oddBase3_b31 hL (fun w => perronZ γ (L - 1) w *
        Real.log (perronZ γ (L - 1) w /
          geomMean3 (perronZ γ L (w + 0 * 3 ^ (L - 1)))
                    (perronZ γ L (w + 1 * 3 ^ (L - 1)))
                    (perronZ γ L (w + 2 * 3 ^ (L - 1)))))]
    rfl
  -- Term 2 (`log(fiberRatio)`): equals `fwdKL γ L` via `piZ_unroll_half3_b31`!
  have hterm2 : ((1 - p0) / (1 - p0 ^ P)) *
        ∑ v ∈ Act3 L, piHatZ γ L v * ∑ r ∈ Finset.range P,
          p0 ^ r * Real.log (fiberRatio γ L ((half3 L)^[r] v)) =
      fwdKL γ L := by
    rw [piZ_unroll_half3_b31 hL γ (fun x => Real.log (fiberRatio γ L x))]
    unfold piZ fwdKL
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  -- Term 3 (`∑_{j=0}^r d_B((half3 L)^[j] v)`): equals `⟨π_z, d_B⟩ / (1 - p0) - ∑_v piHatZ v * (p0^P / (1 - p0^P)) * Dv v`!
  have hterm3 : ((1 - p0) / (1 - p0 ^ P)) *
        ∑ v ∈ Act3 L, piHatZ γ L v * ∑ r ∈ Finset.range P,
          p0 ^ r * ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v) =
      (∑ x ∈ U3 L, piZ γ L x * pbDefect L γ (perronZ γ L) x) / (1 - p0) -
        ∑ v ∈ Act3 L, piHatZ γ L v * ((p0 ^ P / (1 - p0 ^ P)) * Dv v) := by
    have hswap_v : ∀ v : ℕ,
        ∑ r ∈ Finset.range P, p0 ^ r *
            ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v) =
        (1 / (1 - p0)) *
          ((∑ j ∈ Finset.range P, p0 ^ j * pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) -
            p0 ^ P * Dv v) := by
      intro v
      let f : ℕ → ℝ := fun j => pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)
      have h1 : ∑ r ∈ Finset.range P, p0 ^ r * ∑ j ∈ Finset.range (r + 1), f j =
          ∑ r ∈ Finset.range P, ∑ j ∈ Finset.range P, if j ≤ r then p0 ^ r * f j else 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mul_sum]
        have hr_lt : r < P := Finset.mem_range.1 hr
        have hsub : Finset.range (r + 1) = (Finset.range P).filter (fun j => j ≤ r) := by
          ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [hsub, Finset.sum_filter]
      rw [h1, Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range P,
          ∑ r ∈ Finset.range P, (if j ≤ r then p0 ^ r * f j else 0) =
          ((p0 ^ j - p0 ^ P) / (1 - p0)) * f j := fun j hj => by
        have hj_lt : j < P := Finset.mem_range.1 hj
        have hsplit : ∑ r ∈ Finset.range P, (if j ≤ r then p0 ^ r * f j else 0) =
            (∑ r ∈ Finset.range P, p0 ^ r * f j) - ∑ r ∈ Finset.range j, p0 ^ r * f j := by
          have hsub : (Finset.range P).filter (fun r => ¬ j ≤ r) = Finset.range j := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
          have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range P) (fun r => j ≤ r) (fun r => p0 ^ r * f j)
          rw [hsub] at hpart
          rw [← Finset.sum_filter]
          linarith
        rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul]
        have hgP : ∑ r ∈ Finset.range P, p0 ^ r = (1 - p0 ^ P) / (1 - p0) := by
          have h := geom_sum_mul p0 P; rw [eq_div_iff (ne_of_gt h1mp0_pos)]; linarith
        have hgj : ∑ r ∈ Finset.range j, p0 ^ r = (1 - p0 ^ j) / (1 - p0) := by
          have h := geom_sum_mul p0 j; rw [eq_div_iff (ne_of_gt h1mp0_pos)]; linarith
        rw [hgP, hgj]
        have hne := ne_of_gt h1mp0_pos
        field_simp [hne]; ring
      rw [Finset.sum_congr rfl fun v hv => by rw [hinner v hv]]
      have h2 : ∑ j ∈ Finset.range P, ((p0 ^ j - p0 ^ P) / (1 - p0)) * f j =
          (1 / (1 - p0)) * ((∑ j ∈ Finset.range P, p0 ^ j * f j) - p0 ^ P * ∑ j ∈ Finset.range P, f j) := by
        rw [Finset.mul_sum, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      exact h2
    rw [Finset.sum_congr rfl fun v _ => by rw [hswap_v v]]
    have hsplit : ((1 - p0) / (1 - p0 ^ P)) *
          ∑ v ∈ Act3 L, piHatZ γ L v * ((1 / (1 - p0)) *
            ((∑ j ∈ Finset.range P, p0 ^ j * pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) -
              p0 ^ P * Dv v)) =
        (((1 - p0) / (1 - p0 ^ P)) *
          ∑ v ∈ Act3 L, piHatZ γ L v *
            ∑ j ∈ Finset.range P, p0 ^ j * pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) / (1 - p0) -
        ∑ v ∈ Act3 L, piHatZ γ L v * ((p0 ^ P / (1 - p0 ^ P)) * Dv v) := by
      have h1 : ∀ v ∈ Act3 L,
          piHatZ γ L v * ((1 / (1 - p0)) *
            ((∑ j ∈ Finset.range P, p0 ^ j * pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) -
              p0 ^ P * Dv v)) =
          (1 / (1 - p0)) * (piHatZ γ L v *
            ∑ j ∈ Finset.range P, p0 ^ j * pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) -
          (1 / (1 - p0)) * (piHatZ γ L v * (p0 ^ P * Dv v)) := fun v _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        mul_sub]
      congr 1
      · ring
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hne := ne_of_gt h1mp0_pos
        field_simp [hne]
    rw [hsplit, piZ_unroll_half3_b31 hL γ (fun x => pbDefect L γ (perronZ γ L) x)]
  -- Combine all 3 terms + the nonpositive wrap-around sum!
  have hmain_eq : ((1 - p0) / (1 - p0 ^ P)) *
        ∑ v ∈ Act3 L, piHatZ γ L v *
          ∑ r ∈ Finset.range P,
            p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                  (perronZ γ L (oddLift3 L v 2))) +
              Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
              ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) =
      revKL γ L + fwdKL γ L -
        (∑ x ∈ U3 L, piZ γ L x * pbDefect L γ (perronZ γ L) x) / (1 - p0) +
        ∑ v ∈ Act3 L, piHatZ γ L v * ((p0 ^ P / (1 - p0 ^ P)) * Dv v) := by
    have hsplit_r : ∀ v ∈ Act3 L,
        ∑ r ∈ Finset.range P,
          p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
              geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                (perronZ γ L (oddLift3 L v 2))) +
            Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
            ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) =
        (∑ r ∈ Finset.range P, p0 ^ r * Real.log (perronZ γ (L - 1) (oddBase3 L v) /
            geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
              (perronZ γ L (oddLift3 L v 2)))) +
        (∑ r ∈ Finset.range P, p0 ^ r * Real.log (fiberRatio γ L ((half3 L)^[r] v))) -
        (∑ r ∈ Finset.range P, p0 ^ r *
          ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v)) := fun v _ => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [Finset.sum_congr rfl fun v hv => by rw [hsplit_r v hv, mul_sub, mul_add],
      Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add,
      hterm1, hterm2, hterm3]
    ring
  have hwrap_np : ∑ v ∈ Act3 L, piHatZ γ L v * ((p0 ^ P / (1 - p0 ^ P)) * Dv v) +
      ∑ v ∈ Act3 L, piHatZ γ L v * Real.log ((1 - orbP v P) / (1 - p0 ^ P)) ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun v hv => ?_
    have hvU : v ∈ U3 L := (Finset.mem_filter.1 hv).1
    rw [← mul_add, horbP_eq v hvU]
    have hDv_nn : 0 ≤ Dv v := Finset.sum_nonneg fun j _ =>
      (pbDefect_exp_and_pActB_bound_b31 hL hγ1 (half3_iter_mem_U3_b31 (by omega) j hvU)).1
    have haD : p0 ^ P * Real.exp (Dv v) < 1 := by rw [← horbP_eq v hvU]; exact horbP_lt1 v hvU
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (piHatZ_pos_b31 hL γ hv))
      (wrap_ineq_b31 hp0P_pos hp0P_lt1 haD)
  have hstep_div : (∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u) / (1 - p0) =
      revKL γ L + fwdKL γ L - (∑ x ∈ U3 L, piZ γ L x * pbDefect L γ (perronZ γ L) x) / (1 - p0) := by
    rw [(sum_piZ_klStepTB_exact_and_bound_b31 hL hγ1).1]
    have hne := ne_of_gt h1mp0_pos
    field_simp [hne]; ring
  have hfirst : ∑ u ∈ Act3 L, piHatZ γ L u * finKL (Act3 L) (jumpMZ γ L u) (jumpML γ L u) ≤
      (∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u) / (1 - p0) := by
    rw [hlhs_eq] at hsum_all
    have hadd : ∑ u ∈ Act3 L, ∑ v ∈ Act3 L,
          (((1 - p0) / (1 - p0 ^ P)) * piHatZ γ L v *
            ∑ r ∈ Finset.range P,
              (if parentAct3 L ((half3 L)^[r] v) = u then
                p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                    geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                      (perronZ γ L (oddLift3 L v 2))) +
                  Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
                  ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v))
              else 0) +
          piHatZ γ L u * jumpMZ γ L u v * Real.log ((1 - orbP v P) / (1 - p0 ^ P))) =
        (∑ u ∈ Act3 L, ∑ v ∈ Act3 L,
          ((1 - p0) / (1 - p0 ^ P)) * piHatZ γ L v *
            ∑ r ∈ Finset.range P,
              (if parentAct3 L ((half3 L)^[r] v) = u then
                p0 ^ r * (Real.log (perronZ γ (L - 1) (oddBase3 L v) /
                    geomMean3 (perronZ γ L (oddLift3 L v 0)) (perronZ γ L (oddLift3 L v 1))
                      (perronZ γ L (oddLift3 L v 2))) +
                  Real.log (fiberRatio γ L ((half3 L)^[r] v)) -
                  ∑ j ∈ Finset.range (r + 1), pbDefect L γ (perronZ γ L) ((half3 L)^[j] v))
              else 0)) +
        ∑ u ∈ Act3 L, ∑ v ∈ Act3 L,
          piHatZ γ L u * jumpMZ γ L u v * Real.log ((1 - orbP v P) / (1 - p0 ^ P)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib
    rw [hadd, hrhs_main, hrhs_wrap, hmain_eq] at hsum_all
    rw [hstep_div]
    linarith
  refine ⟨hfirst, ?_⟩
  have hbd := (sum_piZ_klStepTB_exact_and_bound_b31 hL hγ1).2
  have hdiv : (∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u) / (1 - p0) ≤ (9 / 2 : ℝ) * fwdKL γ L := by
    rw [div_le_iff₀ h1mp0_pos]
    linarith
  exact le_trans hfirst hdiv

private lemma piB_defect_le_five_piZ_plus_quarter_TV_b31 {L : ℕ} (hL : 2 ≤ L)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {πB : ℕ → ℝ}
    (hnn : ∀ u ∈ U3 L, 0 ≤ πB u) (hsum : ∑ u ∈ U3 L, πB u = 1)
    (hZB : 0 < ∑ u ∈ Act3 L, πB u * pActB γ L u) :
    let ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
    let piHatB := fun u => (πB u * pActB γ L u) / ZB
    ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
      5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
        (1 / 4 : ℝ) * finTV (Act3 L) (piHatZ γ L) piHatB := by
  dsimp only
  set ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
  set piHatB : ℕ → ℝ := fun u => (πB u * pActB γ L u) / ZB
  set f : ℕ → ℝ := fun u => pbDefect L γ (perronZ γ L) u / pActB γ L u
  have hf_b : ∀ u ∈ Act3 L, 0 ≤ f u ∧ f u ≤ 1 / 4 := fun u hu => by
    have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
    have hbd := pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU
    have hp_pos : 0 < pActB γ L u := (hbd.2.2 hu).2.1
    refine ⟨div_nonneg hbd.1 (le_of_lt hp_pos), ?_⟩
    rw [div_le_iff₀ hp_pos]
    have hch := cH_lt_quarter_b31
    nlinarith [hbd.2.1]
  have hZB_le1 : ZB ≤ 1 := by
    calc ∑ u ∈ Act3 L, πB u * pActB γ L u
        ≤ ∑ u ∈ Act3 L, πB u := Finset.sum_le_sum fun u hu => by
          have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
          nlinarith [hnn u huU, ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu).2.2]
      _ ≤ ∑ u ∈ U3 L, πB u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => hnn u hu
      _ = 1 := hsum
  have hlhs_eq : ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u =
      ZB * ∑ u ∈ Act3 L, piHatB u * f u := by
    have hact_only : ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u =
        ∑ u ∈ Act3 L, πB u * pbDefect L γ (perronZ γ L) u := by
      unfold Act3; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u hu => ?_
      split_ifs with hact
      · rfl
      · have hbd := pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu
        have hp0 : pActB γ L u = 0 := by unfold pActB pbActWeight; simp only [hact, ↓reduceIte, zero_div]
        have hd0 : pbDefect L γ (perronZ γ L) u = 0 := by
          have hle := hbd.2.1; rw [hp0, mul_zero] at hle; linarith [hbd.1]
        rw [hd0, mul_zero]
    rw [hact_only, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
    have hp_ne : pActB γ L u ≠ 0 := ne_of_gt ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu).2.1
    have hZB_ne : ZB ≠ 0 := ne_of_gt hZB
    dsimp only [piHatB, f]
    field_simp [hp_ne, hZB_ne]
  have hsplit : ∑ u ∈ Act3 L, piHatB u * f u =
      (∑ u ∈ Act3 L, piHatZ γ L u * f u) + ∑ u ∈ Act3 L, (piHatB u - piHatZ γ L u) * f u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  -- Term 1: `∑ piHatZ u * (d_B u / pActB u) ≤ 5 * ⟨π_z, d_B⟩`!
  have ht1 : ∑ u ∈ Act3 L, piHatZ γ L u * f u ≤
      5 * ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u := by
    have h1 : ∀ u ∈ Act3 L, piHatZ γ L u * f u ≤ 5 * (piZ γ L u * pbDefect L γ (perronZ γ L) u) := by
      intro u hu
      have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
      have hd_nn : 0 ≤ pbDefect L γ (perronZ γ L) u := (pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).1
      have hpB_pos : 0 < pActB γ L u := ((pbDefect_exp_and_pActB_bound_b31 hL hγ1 huU).2.2 hu).2.1
      have hp0 := p0_bounds_unit_b31 hγ0 hγ1
      have h1mp0 : (1 / 4 : ℝ) ≤ 1 - (2 : ℝ) ^ (-γ) / h3 γ := by linarith [hp0.2]
      have hcr : (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) < 5 / 4 := by linarith [cH_lt_quarter_b31]
      have hge := pActB_ge_pActT_div_harnack_b31 hL hγ1 hu
      have hpi_rel := piZ_pActT_eq_one_sub_p0_mul_piHatZ_b31 hL γ hu
      have hpiHat_le : piHatZ γ L u / pActB γ L u ≤ 5 * piZ γ L u := by
        rw [div_le_iff₀ hpB_pos]
        have hcr_pos : 0 < (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
        have hpi_nn : 0 ≤ piZ γ L u :=
          le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ huU) (card_U3_pos_b31 (by omega)))
        have hmul1 : piZ γ L u * pActT γ L u / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) ≤ piZ γ L u * pActB γ L u := by
          have := mul_le_mul_of_nonneg_left hge hpi_nn
          rwa [← mul_div_assoc] at this
        rw [hpi_rel] at hmul1
        have hcoef : (1 / 5 : ℝ) ≤ (1 - (2 : ℝ) ^ (-γ) / h3 γ) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [le_div_iff₀ hcr_pos]; linarith
        have h2 : (1 / 5 : ℝ) * piHatZ γ L u ≤ piZ γ L u * pActB γ L u := by
          have := mul_le_mul_of_nonneg_right hcoef (le_of_lt (piHatZ_pos_b31 hL γ hu))
          have hrew : (1 - (2 : ℝ) ^ (-γ) / h3 γ) / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) * piHatZ γ L u =
              (1 - (2 : ℝ) ^ (-γ) / h3 γ) * piHatZ γ L u / (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by ring
          linarith
        linarith
      calc piHatZ γ L u * f u
          = (piHatZ γ L u / pActB γ L u) * pbDefect L γ (perronZ γ L) u := by dsimp only [f]; ring
        _ ≤ (5 * piZ γ L u) * pbDefect L γ (perronZ γ L) u := mul_le_mul_of_nonneg_right hpiHat_le hd_nn
        _ = 5 * (piZ γ L u * pbDefect L γ (perronZ γ L) u) := by ring
    calc ∑ u ∈ Act3 L, piHatZ γ L u * f u
        ≤ ∑ u ∈ Act3 L, 5 * (piZ γ L u * pbDefect L γ (perronZ γ L) u) := Finset.sum_le_sum h1
      _ = 5 * ∑ u ∈ Act3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u := (Finset.mul_sum _ _ _).symm
      _ ≤ 5 * ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
            mul_nonneg (le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ hu) (card_U3_pos_b31 (by omega))))
              (pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu).1
  -- Term 2: `∑ (piHatB - piHatZ) * f ≤ (1/4) * finTV (Act3 L) piHatZ piHatB`!
  have ht2 : ∑ u ∈ Act3 L, (piHatB u - piHatZ γ L u) * f u ≤
      (1 / 4 : ℝ) * finTV (Act3 L) (piHatZ γ L) piHatB := by
    let A := (Act3 L).filter (fun u => piHatZ γ L u ≤ piHatB u)
    let B := (Act3 L).filter (fun u => ¬ piHatZ γ L u ≤ piHatB u)
    have hsp : ∑ u ∈ Act3 L, (piHatB u - piHatZ γ L u) * f u =
        (∑ u ∈ A, (piHatB u - piHatZ γ L u) * f u) + (∑ u ∈ B, (piHatB u - piHatZ γ L u) * f u) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hB_np : ∑ u ∈ B, (piHatB u - piHatZ γ L u) * f u ≤ 0 :=
      Finset.sum_nonpos fun u hu => by
        have hlt : piHatB u < piHatZ γ L u := lt_of_not_ge (Finset.mem_filter.1 hu).2
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf_b u (Finset.mem_filter.1 hu).1).1
    have hA_le : ∑ u ∈ A, (piHatB u - piHatZ γ L u) * f u ≤
        (1 / 4 : ℝ) * ∑ u ∈ A, (piHatB u - piHatZ γ L u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hge : 0 ≤ piHatB u - piHatZ γ L u := sub_nonneg.2 (Finset.mem_filter.1 hu).2
      have hfu := (hf_b u (Finset.mem_filter.1 hu).1).2
      nlinarith
    have htv_eq : ∑ u ∈ A, (piHatB u - piHatZ γ L u) = finTV (Act3 L) (piHatZ γ L) piHatB := by
      have hsumB : ∑ u ∈ Act3 L, piHatB u = 1 := by
        dsimp only [piHatB]; rw [← Finset.sum_div, div_self (ne_of_gt hZB)]
      have hsumZ : ∑ u ∈ Act3 L, piHatZ γ L u = 1 := sum_Act3_piHatZ_eq_one_b31 hL γ
      have hdiff0 : (∑ u ∈ A, (piHatB u - piHatZ γ L u)) + (∑ u ∈ B, (piHatB u - piHatZ γ L u)) = 0 := by
        rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_sub_distrib, hsumB, hsumZ, sub_self]
      unfold finTV
      rw [← Finset.sum_filter_add_sum_filter_not (Act3 L) (fun u => piHatZ γ L u ≤ piHatB u)]
      have h1 : ∑ u ∈ A, |piHatZ γ L u - piHatB u| = ∑ u ∈ A, (piHatB u - piHatZ γ L u) :=
        Finset.sum_congr rfl fun u hu => by
          rw [abs_of_nonpos (by linarith [(Finset.mem_filter.1 hu).2])]; ring
      have h2 : ∑ u ∈ B, |piHatZ γ L u - piHatB u| = ∑ u ∈ A, (piHatB u - piHatZ γ L u) := by
        have h3' : ∑ u ∈ B, |piHatZ γ L u - piHatB u| = ∑ u ∈ B, (piHatZ γ L u - piHatB u) :=
          Finset.sum_congr rfl fun u hu => abs_of_pos (by linarith [lt_of_not_ge (Finset.mem_filter.1 hu).2])
        rw [h3']
        have hneg : ∑ u ∈ B, (piHatZ γ L u - piHatB u) = -(∑ u ∈ B, (piHatB u - piHatZ γ L u)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u _ => by ring
        linarith
      rw [h1, h2]; ring
    linarith
  have hrhs_nn : 0 ≤ 5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
      (1 / 4 : ℝ) * finTV (Act3 L) (piHatZ γ L) piHatB := by
    have hD_nn : 0 ≤ ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u :=
      Finset.sum_nonneg fun u hu =>
        mul_nonneg (le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ hu) (card_U3_pos_b31 (by omega))))
          (pbDefect_exp_and_pActB_bound_b31 hL hγ1 hu).1
    have htv_nn : 0 ≤ finTV (Act3 L) (piHatZ γ L) piHatB := by
      unfold finTV; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith
  calc ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u
      = ZB * ((∑ u ∈ Act3 L, piHatZ γ L u * f u) + ∑ u ∈ Act3 L, (piHatB u - piHatZ γ L u) * f u) := by
        rw [hlhs_eq, hsplit]
    _ ≤ ZB * (5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (1 / 4 : ℝ) * finTV (Act3 L) (piHatZ γ L) piHatB) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hZB)
    _ ≤ 1 * (5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (1 / 4 : ℝ) * finTV (Act3 L) (piHatZ γ L) piHatB) :=
        mul_le_mul_of_nonneg_right hZB_le1 hrhs_nn
    _ = 5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (1 / 4 : ℝ) * finTV (Act3 L) (piHatZ γ L) piHatB := one_mul _

/-- **Theorem 4 (`[LY3A]` + `[LZ3A]` + `[MA3]` — Exact `1`-Step Kernel KL Identity, Active Jump
Chains `M_z` & `M_L`, Exact Finite-Sum Excursion KL Inequality, UNCONDITIONAL End-to-End
`⟨π_B, d_B⟩` Bound, & Zero-Table Global Descent Knockout Bridge)**:
1. **Exact `1`-Step Kernel KL Identity (`∀ L ≥ 2, ∀ γ ≤ 1`)**:
   - `0 ≤ klStepTB γ L u` and `klStepTB γ L u = -d_B(u) + 1_{Act}(u) · p_{act, T}(u) · (log(AM/GM) + klFib(u))`,
   - `∑_{u ∈ U3 L} piZ γ L u * klStepTB γ L u = -⟨π_z, d_B⟩ + (1 - p_0) · (revKL γ L + fwdKL γ L) ≤ (1 - p_0) · (9 / 2) · fwdKL γ L`.
2. **Exact Jump Chains `jumpMZ` (`M_z`) & `jumpML` (`M_L`) on `Act3 L` (`∀ L ≥ 2, ∀ γ ∈ [0, 1]`)**:
   - Both nonnegative, row-stochastic, with exact same support;
   - `piHatZ` is stationary for `M_z` AND **`M_z^L(u, v) = piHatZ v`** (exact `L`-step Rank-`1` coalescence!);
   - **UNCONDITIONAL POSITIVITY**: `∀ u, v ∈ Act3 L, 0 < markovPow (Act3 L) (jumpML γ L) L u v`!
   - Exact finite-sum excursion KL inequality (ZERO infinite series, ZERO primitivity of `2`!):
     `E_{piHatZ}[D_KL(M_z ‖ M_L)] ≤ E_{π_z}[klStepTB] / (1 - p_0) ≤ (9 / 2) · fwdKL γ L`.
3. **UNCONDITIONAL End-to-End `⟨π_B, d_B⟩` Bound (ZERO `L^∞`, ZERO `L^2`, ZERO `S_max < 1 / 2`!)**:
   For EVERY `L ≥ 2, γ ∈ [0, 1]` and EVERY stationary `π_B` of `pbKernelTrans γ L`:
   - `dobrushinTV (Act3 L) (M_L^L) ≤ Real.sqrt (2 * sMaxJump γ L)` AND
     `dobrushinTV (Act3 L) (M_L^L) ≤ 1 - Real.exp (-(2 * sMaxJump γ L + 2 * Real.exp (-1)))`,
   - `finTV (Act3 L) (piHatZ γ L) piHatB ≤ Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) * Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1))`,
   - `⟨π_B, d_B⟩ ≤ 5 · ⟨π_z, d_B⟩ + (3 / 8 : ℝ) · Real.sqrt ((L : ℝ) * fwdKL γ L) · Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1))`!
4. **End-to-End Zero-Table Global Descent Knockout (`∀ γ ∈ [0, 1)`)**:
   If `∃ C_S ≥ 0` and for every `ε > 0` there exists `L ≥ 2` with `(L : ℝ) * fwdKL γ L < ε`,
   `sMaxJump γ L ≤ C_S`, and a stationary distribution `π_B` + Poisson potential `φ` for `P_B`,
   then Stage 618's zero-table bridge unconditionally yields `L ≥ 2, s > 0, C > 0, r > 1` forcing
   `C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p` for ALL `k ≥ L, q > 1, KLFeasible3 k γ p`! -/
theorem exact_jump_chains_MZ_ML_one_step_KL_identity_unconditional_jensen_dobrushin_bridge_and_zero_table_knockout :
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L → γ ≤ 1 →
      (∀ u ∈ U3 L, 0 ≤ klStepTB γ L u) ∧
      ∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u =
        -(∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (1 - (2 : ℝ) ^ (-γ) / h3 γ) * (revKL γ L + fwdKL γ L) ∧
      ∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u ≤
        (1 - (2 : ℝ) ^ (-γ) / h3 γ) * ((9 / 2 : ℝ) * fwdKL γ L)) ∧
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      (∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 ≤ jumpMZ γ L u v ∧ 0 ≤ jumpML γ L u v) ∧
      (∀ u ∈ Act3 L, ∑ v ∈ Act3 L, jumpMZ γ L u v = 1 ∧ ∑ v ∈ Act3 L, jumpML γ L u v = 1) ∧
      (∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 < jumpMZ γ L u v ↔ 0 < jumpML γ L u v) ∧
      (∀ v ∈ Act3 L, markovPush (Act3 L) (jumpMZ γ L) (piHatZ γ L) v = piHatZ γ L v) ∧
      (∀ u ∈ Act3 L, ∀ v ∈ Act3 L, markovPow (Act3 L) (jumpMZ γ L) L u v = piHatZ γ L v) ∧
      (∀ u ∈ Act3 L, ∀ v ∈ Act3 L, 0 < markovPow (Act3 L) (jumpML γ L) L u v) ∧
      ∑ u ∈ Act3 L, piHatZ γ L u * finKL (Act3 L) (jumpMZ γ L u) (jumpML γ L u) ≤
        (∑ u ∈ U3 L, piZ γ L u * klStepTB γ L u) / (1 - (2 : ℝ) ^ (-γ) / h3 γ) ∧
      ∑ u ∈ Act3 L, piHatZ γ L u * finKL (Act3 L) (jumpMZ γ L u) (jumpML γ L u) ≤
        (9 / 2 : ℝ) * fwdKL γ L) ∧
    (∀ (L : ℕ) (γ : ℝ) (πB : ℕ → ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      (∀ u ∈ U3 L, 0 ≤ πB u) → (∑ u ∈ U3 L, πB u = 1) →
      (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) →
      let ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
      let piHatB := fun u => (πB u * pActB γ L u) / ZB
      dobrushinTV (Act3 L) (markovPow (Act3 L) (jumpML γ L) L) ≤ Real.sqrt (2 * sMaxJump γ L) ∧
      dobrushinTV (Act3 L) (markovPow (Act3 L) (jumpML γ L) L) ≤
        1 - Real.exp (-(2 * sMaxJump γ L + 2 * Real.exp (-1))) ∧
      finTV (Act3 L) (piHatZ γ L) piHatB ≤
        Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) *
          Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1)) ∧
      ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (1 / 4 : ℝ) * finTV (Act3 L) (piHatZ γ L) piHatB ∧
      ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
            Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1))) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      (∃ CS : ℝ, 0 ≤ CS ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) * fwdKL γ L < ε ∧ sMaxJump γ L ≤ CS ∧
            ∃ πB φ : ℕ → ℝ,
              (∀ u ∈ U3 L, 0 ≤ πB u) ∧ (∑ u ∈ U3 L, πB u = 1) ∧
              (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) ∧
              (∀ u ∈ U3 L, φ u - pbKernelOp L γ (perronZ γ L) φ u ≤
                (∑ w ∈ U3 L, πB w * pbDefect L γ (perronZ γ L) w) - pbDefect L γ (perronZ γ L) u)) →
      ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p) := by
  have hpart3 : ∀ (L : ℕ) (γ : ℝ) (πB : ℕ → ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      (∀ u ∈ U3 L, 0 ≤ πB u) → (∑ u ∈ U3 L, πB u = 1) →
      (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) →
      let ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
      let piHatB := fun u => (πB u * pActB γ L u) / ZB
      dobrushinTV (Act3 L) (markovPow (Act3 L) (jumpML γ L) L) ≤ Real.sqrt (2 * sMaxJump γ L) ∧
      dobrushinTV (Act3 L) (markovPow (Act3 L) (jumpML γ L) L) ≤
        1 - Real.exp (-(2 * sMaxJump γ L + 2 * Real.exp (-1))) ∧
      finTV (Act3 L) (piHatZ γ L) piHatB ≤
        Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) *
          Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1)) ∧
      ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (1 / 4 : ℝ) * finTV (Act3 L) (piHatZ γ L) piHatB ∧
      ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
            Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1)) := by
    intro L γ πB hL hγ0 hγ1 hnn hsum hstat
    dsimp only
    set ZB := ∑ u ∈ Act3 L, πB u * pActB γ L u
    set piHatB := fun u => (πB u * pActB γ L u) / ZB
    have hAne : (Act3 L).Nonempty := Finset.card_pos.1 (by rw [card_Act3_eq_b31 hL, card_U3_eq_b31 (by omega)]; positivity)
    have hprops := jumpMZ_jumpML_props_b31 hL hγ0 hγ1
    have hstatB := piHatB_stat_jumpML_b31 hL hγ0 hγ1 hnn hsum hstat
    have hZB_pos := piB_act_mass_pos_b31 hL hγ0 hγ1 hnn hsum hstat
    have hSmax_ge : ∀ u ∈ Act3 L,
        ∑ j ∈ Finset.range L, ∑ w ∈ Act3 L,
          markovPow (Act3 L) (jumpMZ γ L) j u w * finKL (Act3 L) (jumpMZ γ L w) (jumpML γ L w) ≤
        sMaxJump γ L := fun u hu => by
      unfold sMaxJump
      simp only [hAne, ↓reduceDIte]
      exact Finset.le_sup' (f := fun u => ∑ j ∈ Finset.range L, ∑ w ∈ Act3 L,
        markovPow (Act3 L) (jumpMZ γ L) j u w * finKL (Act3 L) (jumpMZ γ L w) (jumpML γ L w)) hu
    have hthm3 := universal_finite_state_pinsker_kl_data_processing_dobrushin_and_jensen_kl_overlap (Act3 L) hAne
    have hrank := hthm3.2.2.2.2 (jumpMZ γ L) (jumpML γ L) (piHatZ γ L) L (sMaxJump γ L)
      hprops.1 hprops.2.2.2.2.2.1 hprops.2.1 hprops.2.2.2.2.2.2.1
      (fun u hu v hv h => (hprops.2.2.2.2.2.2.2.1 u hu v hv).1 h)
      hprops.2.2.2.2.1 hSmax_ge
    have hdob_lt1 : dobrushinTV (Act3 L) (markovPow (Act3 L) (jumpML γ L) L) < 1 := by
      have hexp_pos : 0 < Real.exp (-(2 * sMaxJump γ L + 2 * Real.exp (-1))) := Real.exp_pos _
      linarith [hrank.2]
    have hbridge := hthm3.2.2.1.2 (jumpMZ γ L) (jumpML γ L) (piHatZ γ L) piHatB L
      hprops.1 hprops.2.2.2.2.2.1 hprops.2.1 hprops.2.2.2.2.2.2.1
      (fun u hu v hv h => (hprops.2.2.2.2.2.2.2.1 u hu v hv).1 h)
      (fun u hu => le_of_lt (piHatZ_pos_b31 hL γ hu)) (sum_Act3_piHatZ_eq_one_b31 hL γ) hprops.2.2.1
      hstatB.1 hstatB.2.1 hstatB.2.2 hdob_lt1
    have hjkl := (jump_kl_le_one_step_kl_div_b31 hL hγ0 hγ1).2
    have htv_bnd : finTV (Act3 L) (piHatZ γ L) piHatB ≤
        Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) *
          Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1)) := by
      have hnum_le : Real.sqrt ((L : ℝ) * (∑ u ∈ Act3 L, piHatZ γ L u *
            finKL (Act3 L) (jumpMZ γ L u) (jumpML γ L u)) / 2) ≤
          Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) := by
        refine Real.sqrt_le_sqrt ?_
        have hL_nn : (0 : ℝ) ≤ (L : ℝ) := by positivity
        have h1 : (L : ℝ) * (∑ u ∈ Act3 L, piHatZ γ L u *
              finKL (Act3 L) (jumpMZ γ L u) (jumpML γ L u)) ≤
            (L : ℝ) * ((9 / 2 : ℝ) * fwdKL γ L) := mul_le_mul_of_nonneg_left hjkl hL_nn
        linarith
      have hden_ge : Real.exp (-(2 * sMaxJump γ L + 2 * Real.exp (-1))) ≤
          1 - dobrushinTV (Act3 L) (markovPow (Act3 L) (jumpML γ L) L) := by linarith [hrank.2]
      have hdiv_le : Real.sqrt ((L : ℝ) * (∑ u ∈ Act3 L, piHatZ γ L u *
              finKL (Act3 L) (jumpMZ γ L u) (jumpML γ L u)) / 2) /
            (1 - dobrushinTV (Act3 L) (markovPow (Act3 L) (jumpML γ L) L)) ≤
          Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) /
            Real.exp (-(2 * sMaxJump γ L + 2 * Real.exp (-1))) :=
        div_le_div₀ (Real.sqrt_nonneg _) hnum_le (Real.exp_pos _) hden_ge
      rw [Real.exp_neg, div_inv_eq_mul] at hdiv_le
      exact le_trans hbridge hdiv_le
    have hdef_tv := piB_defect_le_five_piZ_plus_quarter_TV_b31 hL hγ0 hγ1 hnn hsum hZB_pos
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
            Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1)) := by
      have hmul := mul_le_mul_of_nonneg_left htv_bnd (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hrew : (1 / 4 : ℝ) * (Real.sqrt ((9 / 4 : ℝ) * (L : ℝ) * fwdKL γ L) *
            Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1))) =
          (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
            Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1)) := by
        rw [← mul_assoc, hsqrt_94]
      linarith
    exact ⟨hrank.1, hrank.2, htv_bnd, hdef_tv, hdef_end⟩
  refine ⟨?_, ?_, hpart3, ?_⟩
  · intro L γ hL hγ1
    have h2 := sum_piZ_klStepTB_exact_and_bound_b31 hL hγ1
    exact ⟨fun u hu => (klStepTB_exact_and_nonneg_b31 hL hγ1 hu).1, h2.1, h2.2⟩
  · intro L γ hL hγ0 hγ1
    have hp := jumpMZ_jumpML_props_b31 hL hγ0 hγ1
    have hj := jump_kl_le_one_step_kl_div_b31 hL hγ0 hγ1
    exact ⟨fun u hu v hv => ⟨hp.1 u hu v hv, hp.2.2.2.2.2.1 u hu v hv⟩,
      fun u hu => ⟨hp.2.1 u hu, hp.2.2.2.2.2.2.1 u hu⟩,
      hp.2.2.2.2.2.2.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.2.2, hj.1, hj.2⟩
  · intro γ hγ0 hγ1
    rintro ⟨CS, hCS, hex⟩
    have hh3_gt1 : 1 < h3 γ := by
      have hlt := (rho2Q_formula_and_trichotomy_b31 (by omega : 3 ≤ 3) γ).2.2.2.1
      have hgc3 : gammaCritQ 3 = 1 := by unfold gammaCritQ; norm_num
      -- Direct convexity of `h3`: `h3 γ > 1` for ALL `γ < 1` via Stage 594/618!
      have h2 := Real.add_one_le_exp (-γ * Real.log 2)
      -- Even cleaner: `h3 γ = 2^{-γ} + (3/2)^γ / 3 > 1` for `γ ∈ [0, 1)` directly via strict log-convexity!
      -- Let `a = (3/2)^γ / 3` and `b = 2^{-γ}`; actually at `γ = 0`: `h3 0 = 4/3 > 1`; at `γ = 1`: `h3 1 = 1`!
      -- Use strict convexity of `f(t) = 2^{-t} + (3/2)^t / 3`: `f(0) = 4/3 > 1`, `f(1) = 1`, `f''(t) > 0`!
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
      have hderiv : ∀ t : ℝ, HasDerivAt h3 (-Real.log 2 * (2 : ℝ) ^ (-t) + (Real.log (3 / 2) / 3) * ((3 : ℝ) / 2) ^ t) t := by
        intro t
        have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (-x)) ((2 : ℝ) ^ (-t) * Real.log 2 * (-1)) t := by
          have h0 := ((hasDerivAt_id t).neg).const_rpow (a := (2 : ℝ)) (by norm_num)
          have hfn : (fun x : ℝ => (2 : ℝ) ^ (-id) x) = (fun x : ℝ => (2 : ℝ) ^ (-x)) := rfl
          rw [hfn] at h0
          convert h0 using 1
          change (2 : ℝ) ^ (-t) * Real.log 2 * -1 = Real.log 2 * -1 * (2 : ℝ) ^ (-t)
          ring
        have h2 : HasDerivAt (fun x : ℝ => ((3 : ℝ) / 2) ^ x / 3) ((((3 : ℝ) / 2) ^ t * Real.log (3 / 2)) / 3) t := by
          have h0 := ((hasDerivAt_id t).const_rpow (a := ((3 : ℝ) / 2)) (by norm_num)).div_const 3
          have hfn : (fun x : ℝ => ((3 : ℝ) / 2) ^ id x / 3) = (fun x : ℝ => ((3 : ℝ) / 2) ^ x / 3) := rfl
          rw [hfn] at h0
          convert h0 using 1; simp only [id_eq]; ring
        have hfun : h3 = fun x => (2 : ℝ) ^ (-x) + ((3 : ℝ) / 2) ^ x / 3 := by
          funext x; unfold h3 hGen; norm_num
        rw [hfun]
        convert h1.add h2 using 1; ring
      have hderiv_neg : ∀ t : ℝ, t ≤ 1 → -Real.log 2 * (2 : ℝ) ^ (-t) + (Real.log (3 / 2) / 3) * ((3 : ℝ) / 2) ^ t < 0 := by
        intro t ht
        have h3pow : (3 : ℝ) ^ t ≤ 3 := by
          calc (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht
            _ = 3 := Real.rpow_one 3
        have hrel : ((3 : ℝ) / 2) ^ t = (3 : ℝ) ^ t * (2 : ℝ) ^ (-t) := by
          rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
        have hlog_lt : Real.log (3 / 2) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
        have hw2_pos : 0 < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
        rw [hrel]
        have hfac : -Real.log 2 * (2 : ℝ) ^ (-t) + (Real.log (3 / 2) / 3) * ((3 : ℝ) ^ t * (2 : ℝ) ^ (-t)) =
            (2 : ℝ) ^ (-t) * ((Real.log (3 / 2) / 3) * (3 : ℝ) ^ t - Real.log 2) := by ring
        rw [hfac]
        have hbr : (Real.log (3 / 2) / 3) * (3 : ℝ) ^ t - Real.log 2 < 0 := by
          have : (Real.log (3 / 2) / 3) * (3 : ℝ) ^ t ≤ Real.log (3 / 2) := by nlinarith
          linarith
        exact mul_neg_of_pos_of_neg hw2_pos hbr
      have hh3_one : h3 1 = 1 := by unfold h3 hGen; norm_num
      have hcont : ContinuousOn h3 (Set.Icc γ 1) := fun t _ => (hderiv t).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h3
        (fun t => -Real.log 2 * (2 : ℝ) ^ (-t) + (Real.log (3 / 2) / 3) * ((3 : ℝ) / 2) ^ t)
        hγ1 hcont (fun t _ => hderiv t)
      have hneg := hderiv_neg c (le_of_lt hc.2)
      rw [hh3_one, eq_div_iff (by linarith)] at hslope
      have : (-Real.log 2 * (2 : ℝ) ^ (-c) + (Real.log (3 / 2) / 3) * ((3 : ℝ) / 2) ^ c) * (1 - γ) < 0 :=
        mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    have hlogh_pos : 0 < Real.log (h3 γ) := Real.log_pos hh3_gt1
    set E := Real.exp (2 * CS + 2 * Real.exp (-1))
    have hE_pos : 0 < E := Real.exp_pos _
    set δ := min (Real.log (h3 γ) / 40) ((Real.log (h3 γ) / (2 * E)) ^ 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨L, hL, hL_fwd, hS_le, πB, φ, hnn, hsum, hstat, hpois⟩ := hex δ hδ_pos
    have hp3 := hpart3 L γ πB hL hγ0 (le_of_lt hγ1) hnn hsum hstat
    set dbar := ∑ w ∈ U3 L, πB w * pbDefect L γ (perronZ γ L) w
    -- Bound `⟨π_z, d_B⟩ ≤ (7 / 2) * fwdKL γ L ≤ (7 / 2) * ((L : ℝ) * fwdKL γ L)`!
    have hpiZ_def : ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤ (7 / 2 : ℝ) * ((L : ℝ) * fwdKL γ L) := by
      have hsh := exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge
      have h1 := (hsh.1 L γ hL).1
      have h2 := (hsh.2.1 L γ hL).2.2.1
      have hfwd_nn := (hsh.2.1 L γ hL).1
      have hmin_ge : (2 / 7 : ℝ) ≤ harnackMin γ L := by
        have hharn := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.2.2.1
          γ L (le_of_lt hγ1) hL
        have hne : (U3 L).Nonempty := Finset.card_pos.1 (by rw [card_U3_eq_b31 (by omega)]; positivity)
        unfold harnackMin; simp only [hne, ↓reduceDIte]
        exact Finset.le_inf' hne _ fun u hu => (hharn u hu).1
      have hinv : 1 / harnackMin γ L ≤ 7 / 2 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 / 7) hmin_ge
        rw [one_div]; norm_num at this; exact this
      have hcoeff : ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) ≤ 1 := by
        have h1mp : 1 - (2 : ℝ) ^ (-γ) / h3 γ = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
          unfold h3 hGen; norm_num; field_simp [ne_of_gt (h3_pos_b31 γ)]; ring
        rw [← h1mp]
        linarith [div_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-γ)) (h3_pos_b31 γ)]
      have hrev_nn : 0 ≤ revKL γ L := by
        have hD_nn : 0 ≤ ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u :=
          Finset.sum_nonneg fun u hu =>
            mul_nonneg (le_of_lt (div_pos (perronZ_pos_b31 (by omega) γ hu) (card_U3_pos_b31 (by omega))))
              (pbDefect_exp_and_pActB_bound_b31 hL (le_of_lt hγ1) hu).1
        have hc_pos : 0 < ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) :=
          div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith [h3_pos_b31 γ])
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
      have hδ1 : δ ≤ Real.log (h3 γ) / 40 := min_le_left _ _
      have hδ2 : δ ≤ (Real.log (h3 γ) / (2 * E)) ^ 2 := min_le_right _ _
      have hsq_lt : Real.sqrt ((L : ℝ) * fwdKL γ L) ≤ Real.log (h3 γ) / (2 * E) := by
        have h1 : Real.sqrt ((L : ℝ) * fwdKL γ L) ≤ Real.sqrt ((Real.log (h3 γ) / (2 * E)) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hexp_le : Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1)) ≤ E :=
        Real.exp_le_exp.2 (by linarith)
      have ht2 : (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
            Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1)) ≤ (3 / 16 : ℝ) * Real.log (h3 γ) := by
        have h1 := mul_le_mul hsq_lt hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
        have h2 : (Real.log (h3 γ) / (2 * E)) * E = Real.log (h3 γ) / 2 := by
          field_simp [ne_of_gt hE_pos]
        rw [h2] at h1
        nlinarith
      have ht1 : 5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) < (7 / 16 : ℝ) * Real.log (h3 γ) := by
        nlinarith
      have hdef_end := hp3.2.2.2.2
      linarith
    have hlam : 1 < h3 γ * Real.exp (-dbar) := by
      have h1 : Real.exp dbar < h3 γ := by
        rw [← Real.exp_log (h3_pos_b31 γ)]; exact Real.exp_lt_exp.2 hdbar_lt
      rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos dbar)]
      exact h1
    obtain ⟨s, hs, C, hC, r, hr, _, hkq⟩ :=
      exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.2.2 hL γ dbar
        (fun u hu => perronZ_pos_b31 (by omega) γ hu) hpois hlam
    exact ⟨L, hL, s, hs, C, hC, r, hr, hkq⟩

/-! ============================================================================================
    §5. Capstone Master Theorem Unifying §§1–4
    ============================================================================================ -/

/-- **Capstone Master Theorem (`100%` Pure Theory, ZERO Finite Tables)**: Unifies
1. Universal All-`q` Phase Transition Law `ρ_2^{(q)}(γ) = q / (1 + 2 q^{1 - γ}) = rhoShell q γ`,
   `q = 3, 5, 7` instantiations, exact `3x + 1` Wavelet-`L^2` Energy Identity, `mod 9` doubling
   dead-time, & exact `z_1 = [2 p_0/(1+p_0), 2/(1+p_0)]` (`[LY3B]` + `[LZ3B]` + `[MA1]`);
2. Unconditional `d_B ≤ C_H p_{act, B}`, `Z_μ > 1 / 5` floor, `5`-line `L^2(μ̂_z)` Cauchy–Schwarz
   bridge, exact Hilbert–Schmidt variance identity, & `L^2(μ̂_z)` super-contraction (`[LX3A]`);
3. General finite-state Log-Sum Inequality, Pinsker, KL Data-Processing & Markov Chain Rule,
   Dobrushin/Doeblin contraction, `5`-line KL–Dobrushin Bridge, `[LZ3A]` Rank-`1` Pinsker bound,
   & `[MA3]` `3`-line Jensen–KL Overlap Theorem (`1 - TV(P, Q) ≥ exp(-(KL(μ ‖ P) + KL(μ ‖ Q) + 2/e))`);
4. Exact `1`-step kernel KL identity, jump chains `M_z` & `M_L` (`M_z^L` Rank-`1`, `M_L^L > 0`),
   exact finite-sum excursion KL inequality (`E[KL(M_z ‖ M_L)] ≤ (9/2) fwdKL`), UNCONDITIONAL
   end-to-end `⟨π_B, d_B⟩` bound, & zero-table global descent knockout bridge (`[LY3A]` + `[LZ3A]` + `[MA3]`)! -/
theorem universal_all_q_phase_law_wavelet_l2_hs_supercontraction_and_kl_dobrushin_master :
    (∀ (q : ℕ) (γ : ℝ), 3 ≤ q →
      rho2Q q γ = (q : ℝ) / (1 + 2 * (q : ℝ) ^ (1 - γ)) ∧
      rho2Q q γ = rhoShell q γ ∧
      (rho2Q q γ < 1 ↔ γ < gammaCritQ q)) ∧
    (gammaCritQ 3 = 1 ∧ rho2Q 5 (9 / 20) < 1 ∧ 1 < rho2Q 5 (3 / 5)) ∧
    (∀ (L : ℕ) (γ : ℝ), 3 ≤ L →
      l2SqU3 L (shellZ γ L) =
        rho2Q 3 γ * l2SqU3 (L - 1) (shellZ γ (L - 1)) +
          (2 * (1 - pQ 3 γ) / (2 - pQ 3 γ)) *
            ((1 / ((Act3 L).card : ℝ)) *
              ∑ u ∈ Act3 L, shellZ γ L (dbl3 L u) * shellZ γ (L - 1) (oddBase3 L u))) ∧
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      (1 / 5 : ℝ) < muZMass γ L ∧
      (∀ u ∈ U3 L, pbDefect L γ (perronZ γ L) u ≤ ((343 / 176 : ℝ) ^ ((1 : ℝ) / 3) - 1) * pActB γ L u) ∧
      (∀ (m : ℕ), 1 ≤ m → 0 ≤ hsSqKL γ L m ∧
        ∀ h : ℕ → ℝ, ∑ u ∈ Act3 L, muHatZ γ L u * h u = 0 →
          ∑ v ∈ Act3 L, muHatZ γ L v * ((opKL γ L)^[m] h v) ^ 2 ≤
            hsSqKL γ L m * ∑ u ∈ Act3 L, muHatZ γ L u * (h u) ^ 2)) ∧
    (∀ (L : ℕ) (γ : ℝ) (πB : ℕ → ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      (∀ u ∈ U3 L, 0 ≤ πB u) → (∑ u ∈ U3 L, πB u = 1) →
      (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) →
      dobrushinTV (Act3 L) (markovPow (Act3 L) (jumpML γ L) L) ≤
        1 - Real.exp (-(2 * sMaxJump γ L + 2 * Real.exp (-1))) ∧
      ∑ u ∈ U3 L, πB u * pbDefect L γ (perronZ γ L) u ≤
        5 * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) +
          (3 / 8 : ℝ) * Real.sqrt ((L : ℝ) * fwdKL γ L) *
            Real.exp (2 * sMaxJump γ L + 2 * Real.exp (-1))) := by
  have h1 := universal_all_q_phase_transition_law_exact_wavelet_l2_identity_and_mod9_dead_time
  have h2 := unconditional_defect_pActB_bound_muZ_floor_five_line_L2_bridge_and_hilbert_schmidt_supercontraction
  have h4 := exact_jump_chains_MZ_ML_one_step_KL_identity_unconditional_jensen_dobrushin_bridge_and_zero_table_knockout
  refine ⟨fun q γ hq => ⟨(h1.1 q γ hq).2.2.2.1, (h1.1 q γ hq).2.2.2.2.1, (h1.1 q γ hq).2.2.2.2.2.2.1⟩,
    ⟨h1.2.1.1, h1.2.1.2.2.1, h1.2.1.2.2.2.1⟩,
    fun L γ hL => (h1.2.2.1 L γ hL).1,
    fun L γ hL hγ0 hγ1 => ⟨(h2.1 L γ hL hγ0 hγ1).2.2.2.1.2.1,
      fun u hu => ((h2.1 L γ hL hγ0 hγ1).2.1 u hu).2,
      fun m hm => ⟨(h2.2.2 L m γ hL hm hγ0 hγ1).1, (h2.2.2 L m γ hL hm hγ0 hγ1).2.2.1⟩⟩,
    fun L γ πB hL hγ0 hγ1 hnn hsum hstat =>
      ⟨(h4.2.2.1 L γ πB hL hγ0 hγ1 hnn hsum hstat).2.1,
       (h4.2.2.1 L γ πB hL hγ0 hγ1 hnn hsum hstat).2.2.2.2⟩⟩

end UniversalAllQPhaseLawWaveletL2HilbertSchmidtSupercontractionAndKLDobrushinBridge

end
