# Collatz ($3n+1$) Formalization & Research Repository (Lean 4)

> **Epistemic Status — Read First**
>
> **The full Collatz conjecture (`CollatzConjecture : ∀ n : ℕ, 0 < n → ReachesOne n`) remains an open problem in mathematics and is NOT proved in this repository.**
>
> Every theorem in this library is machine-checked in **Lean 4 (`v4.36.0`)** + **Mathlib4 (`v4.36.0`)** with:
> - **0 `sorry`**, **0 `admit`**, **0 custom `axiom`**, **0 `native_decide`**, **0 `unsafe`/`implemented_by`/`extern`/`partial`**, **0 `maxHeartbeats`/`maxRecDepth`/linter overrides** (and 0 `set_option` of any kind across all 26 modules in Phases 4–8; only local `exponentiation.threshold` for `norm_num` in 6 earlier cycle modules)
> - Standard Lean foundational axioms only: `{propext, Classical.choice, Quot.sound}` (`1,734` `#print axioms` audited declarations in [Collatz/Verify.lean](Collatz/Verify.lean), `0` violations)
> - Every historical landmark theorem and frontier strengthening listed below — including **Unconditional Tao Remark 1.16 Natural-Density Descent** (`tao_remark_1_16_natural_density`, **superpolynomial `O_{ε, A}(X / (log X)^A)` natural-density savings for every `n^ε`** `tao_natural_density_superpoly_rpow`, and **sharp `(upperLogDensity E)^(1/2 - ε)` & `(log N₀)^(-1/10 + ε)` quantitative natural-density bounds** `tao_cutoff_natural_density_poly_log`), **Rhin (1987) Effective Irrationality Measure `κ = 13.3` for `log 2 / log 3`** (`rhin_linear_form_log2_log3`, 100% zero-PNT via Chebyshev-30 prime-cancellation), **Unconditional Arbitrary-Wave-Count Cycle Amplitude Strip Elimination (`n_max / n_min ≤ 2.135`, zero primitivity)** (`no_nontrivial_cycle_amplitude_le_2135`), **100+-OOM Post-Rhin Collapse of `m`-Cycle Ceilings & Sharpened Unconditional Brox (`m ≤ (5/4) ln K → False`)**, **3-Adic Resolution Entropy & Sticky/Sparse Unbounded-`m` Cycle Elimination**, a **new machine-checked world record `γ = 213/250 = 0.852`** for `#{n ≤ X | ReachesOne n} ≥ c · X^γ` (beating **Krasikov–Lagarias (2003)** `γ = 0.84`), **Terence Tao (2019 / *Forum of Mathematics, Pi* 2022) Theorem 1.1**, **unconditional effective stopping-time equality (`σ(n) = σ_c(n)`)**, **Terras (1976)**, **Steiner (1977)**, **Korec (1994)**, **Bernstein–Lagarias (1996)**, **Brox (2000)**, **Simons (2005)**, **Simons–de Weger (2005)** (`1 ≤ m ≤ 18`), **De Mol (2008)**, and a **full two-sided effective Baker–Schneider linear form in `Real.log 2` and `Real.log 3`** — is proved **100% unconditionally**.

---

## Highlights of Machine-Checked Unconditional Results

- **Unconditional Tao Remark 1.16 Natural-Density Descent, Superpolynomial `n^ε` Savings & Sharp `(log N₀)^(-1/10 + ε)` Cutoff Decay** ([TaoProp117Theta.lean](Collatz/TaoProp117Theta.lean), [TaoSumCondMixing.lean](Collatz/TaoSumCondMixing.lean), [TaoNaturalDensityCore.lean](Collatz/TaoNaturalDensityCore.lean), [TaoNaturalDensity.lean](Collatz/TaoNaturalDensity.lean), [TaoWeakL2Pushforward.lean](Collatz/TaoWeakL2Pushforward.lean), [TaoQuantNaturalDensity.lean](Collatz/TaoQuantNaturalDensity.lean)):
  - **Superpolynomial Natural-Density Savings for Every `n^ε` (`tao_natural_density_superpoly_rpow` & `tao_natural_density_superpoly_rpow_ap`)**: unconditionally proves that for **every** `ε > 0` and **every** `A : ℕ` (and every arithmetic progression `a * n + b`, `a ≥ 1`), there exists `C > 0` such that for all `X ≥ 2`,
    `(#{n ∈ Finset.Icc 1 X | (n : ℝ)^ε ≤ (collatzMin n : ℝ)} : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ))^A`,
    combining a power-saving Korec base case at `θ₀ = 49/50` (`korec_power_saving_49_50`), `C`-free total sum-conditioned mixing (`sum_osc3_syrSumWeight_superpoly`), and an elementary weak-`L²` (`L^∞ + L¹`) pushforward (`syrSumWeight_weakL2_decomp`, `syrMeasure_L2_poly_bound`: `3^m ∑_Z (syrMeasure m Z)^2 ≤ 528 m^4`, `syr_pushforward_dyadic_weakL2_bound`).
  - **Sharp Polynomial Log-to-Natural Coupling & Poly-Log Cutoff Decay**: for every `ε > 0`, there exists `C > 0` such that every Collatz-invariant set `A`, every Syracuse-invariant odd set `E`, and every `BackwardTree m` (`m ≥ 1`, uniformly in `m`) obeys `upperNatDensity E ≤ C * (upperLogDensity E)^(1/2 - ε)` (`upperNatDensity_le_rpow_upperLogDensity_of_collatz_inv`, `upperNatDensity_backwardTree_le_rpow_upperLogDensity`), yielding **`tao_cutoff_natural_density_poly_log`** and **`tao_delayed_cutoff_natural_density_poly_log`**:
    `upperNatDensity {n | (N₀ : ℝ) ≤ (collatzMin n : ℝ)} ≤ C * (Real.log (N₀ : ℝ))^(-(1/10 : ℝ) + ε)` for all `N₀ ≥ 2`.
  - **Unconditional Natural-Density Almost-Boundedness (`tao_remark_1_16_natural_density`, `tao_natural_density_ap`)**: for every diverging `f : ℕ → ℝ`, `{n | collatzMin n < f n}` has **natural density `1`** (`HasNatDensityOne`), and for every Collatz-invariant set `A` (including `¬ ReachesOne`, `¬ IsBoundedOrbit`, `ReachesNontrivialCycle`, and `BackwardTree m`), `HasNatDensityZero A ↔ HasLogDensityZero A` (`hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant`, `hasNatDensityOne_reachesOne_iff_log`).
- **Rhin (1987) Effective Irrationality Measure `κ = 13.3` for `log 2 / log 3` (Zero-PNT)** ([ChebyshevLcm.lean](Collatz/ChebyshevLcm.lean), [RhinIntegral.lean](Collatz/RhinIntegral.lean), [RhinLog23.lean](Collatz/RhinLog23.lean)):
  - **`chebyshev30_lcm_le_exp`**: 100% elementary, zero-PNT proof of `lcm(1..N) ≤ exp((1107/1000) * N)` via Chebyshev's `30`-adic binomial divisibility identity and a pure-kernel `rfl` base check up to `N ≤ 600`.
  - **`rhin_linear_form_log2_log3` & `two_pow_sub_three_pow_poly_lower`**: unconditional **polynomial** effective lower bound `1 / (max 2 k)^(133/10 : ℝ) ≤ |S * Real.log 2 - k * Real.log 3|` for all `k ≥ 1, S ≥ 1` (via the `(6, 7, 4; 7)` Beta-type Rhin integral with exact `Φ_n` prime-cancellation divisor `D_n` and `lcm(1..17 n) / Φ_n`), improving the Baker–Schneider subexponential lower bound by an exponential factor.
- **Unconditional Arbitrary-Wave-Count Cycle Amplitude Strip Elimination (`n_max / n_min ≤ 2.135`) & Post-Rhin Cycle Frontiers** ([CycleAmplitudeComplexity.lean](Collatz/CycleAmplitudeComplexity.lean), [CycleAmplitudeStrip.lean](Collatz/CycleAmplitudeStrip.lean), [PostRhinMCycles.lean](Collatz/PostRhinMCycles.lean), [PostRhinComplexityEntropy.lean](Collatz/PostRhinComplexityEntropy.lean)):
  - **`no_nontrivial_cycle_amplitude_le_2135`** (plus `no_nontrivial_cycle_amplitude_le_202`, `no_nontrivial_cycle_amplitude_le_2105`, `no_nontrivial_cycle_amplitude_le_21_10`): **no** nontrivial Syracuse cycle of **any** period `k` and **any** wave count `m` (no primitivity hypothesis) can lie inside `200 * n_max ≤ 427 * n_min` (`n_max / n_min ≤ 2.135`), proved by a pure-kernel `rfl` 32-cell Plateau II finite-state subshift certificate combined with `RhinLog23` and `Log23CF`.
  - **100+-OOM Post-Rhin Collapse of `m`-Cycle Ceilings & Sharpened Effective Brox (2000) Theorem**: `mCycle_K_le_rhin_sharp` (`K ≤ 90 m (log₂ 3)^m`, collapsing `MCycleFiniteness` by >100 orders of magnitude), single-exponential `mCycle_xmin_le_single_exp` (`x_min < 10^39 m^{14.3} 458^m`), quasilinear polynomial-amplitude collapse `mCycle_K_le_quasilinear_of_poly_amp`, and **unconditional `no_nontrivial_mCycle_brox_le_five_fourths_logK`** (`m ≤ (5/4) ln K → False`, plus headline `no_nontrivial_mCycle_brox_le_logK`: `exp m ≤ K → False`).
  - **Mandatory Positive `3`-Adic Resolution Entropy, Sub-Exponential Complexity Elimination & Unbounded-`m` Families Beyond `2.15`**: `syracuse_cycle_ascentCount_poly_lower` (`(1/20) n_min^{10/143} < k₁`), `syracuse_cycle_reduced_period_poly_lower` (`r = k / gcd(S, k)`), `syracuse_cycle_subexp_complexity_poly_amp_finite`, unconditional `False` for quadratic complexity at quadratic amplitude (`no_nontrivial_cycle_quad_complexity_quad_amp`) and all `d`-defect Sturmian cycles for `1 ≤ d ≤ 50` (`no_nontrivial_cycle_defect_sturmian_le_50`), finite Jensen `3`-adic Shannon & order-1 Markov entropy bounds (`syracuse_cycle_log_k_le_r_mul_emp_entropy`, `syracuse_cycle_log_k_le_markov_cross_entropy`), sparse-descent elimination (`syracuse_cycle_twoVal_ge41_finite`, `no_nontrivial_cycle_twoVal_ge45_amp1000`, infinite-alphabet `syracuse_cycle_ge61_tail_finite`), and **positive-density linear-in-`k` sticky `{1, 2}` cycle elimination** (`syracuse_cycle_sticky_binary_finite`, `no_nontrivial_cycle_sticky_binary_amp1000`).
- **New Machine-Checked World Record `γ = 213/250 = 0.852` (Beating Krasikov–Lagarias 2003 `γ = 0.84`) & Operator/Duality Theory** ([KrasikovLagarias.lean](Collatz/KrasikovLagarias.lean), [KrasikovCert.lean](Collatz/KrasikovCert.lean), [UniversalBasin.lean](Collatz/UniversalBasin.lean), [KrasikovOperator.lean](Collatz/KrasikovOperator.lean), [KrasikovTaoDuality.lean](Collatz/KrasikovTaoDuality.lean)):
  - **`reachesOneCount_crisp_lower_bound_0852`** & **`reachesOneCount_lower_bound_0852`**: unconditionally proves for **all** `X ≥ 1`,
    `(4000 / (32 * 582404) : ℝ) * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (reachesOneCount X : ℝ)`,
    via a pure-kernel `rfl`-checked `k = 12` (`mod 3^12 = 531,441`, `177,147` compressed states) `TriTree` certificate (`cert12_checkSubW`), plus **`piStar_lower_bound_0852`**, **`backwardTree_card_lower_bound_cycleFree_0852`**, **`orbit_invariant_zero_one_0852`** / **`collatzConjecture_of_little_o_0852`** (zero-one `X^(213/250)` dichotomy for every Collatz-invariant counterexample class), and the **Hard-Ceiling Barrier Theorem (`krasikov_lagarias_no_lambda_two`)** proving `γ_k < 1` for every finite modulus `3^k`.
  - **Krasikov–Tao Transfer-Operator Duality & Formalized Barriers**: exact `3`-adic Haar-measure duality between the Krasikov–Lagarias minimax operator `klMinOp` and Tao's transfer operator (`KrasikovOperator.lean`, `KrasikovTaoDuality.lean`), stretched-exponential Laplace conditional theorem (`reachesOneCount_all_eps_of_laplace_H1_H2`), odometer counterexample barrier (`odometer_counterexample_barrier`), and bounded adelic/trailing-ones Lyapunov impossibility (`no_bounded_adelic_lyapunov`, `no_trailing_ones_lyapunov`).
- **Terence Tao (2019 / *Forum of Mathematics, Pi* 2022) Theorem 1.1 & Divergence Trichotomy — 100% Unconditional** ([TaoReduction.lean](Collatz/TaoReduction.lean)–[TaoTheorem11.lean](Collatz/TaoTheorem11.lean), [TaoDivergence.lean](Collatz/TaoDivergence.lean), [TaoCycleBounds.lean](Collatz/TaoCycleBounds.lean)):
  - `tao_2019_almost_all_orbits_almost_bounded`: for **every** diverging `f : ℕ → ℝ`, `{n | ∃ k, (collatzIter k n : ℝ) < f n}` has **logarithmic density `1`** (`HasLogDensityOne`), with quantitative `O((Real.log N₀)^(-1/5))` decay (`tao_theorem_1_7_unconditional`, `tao_theorem_1_7_collatz_unconditional`) via a 100% elementary finite-sum pipeline (zero `MeasureTheory`, zero Stirling, zero contour integrals): **Prop 1.17 (`tao_prop_117`) → Prop 1.14 (`tao_prop_114_of_prop117`) → Prop 1.10 (`tao_prop_110_unconditional`) → Theorem 1.1**.
  - **Divergence Trichotomy (`TaoDivergence.lean`)**: `hasLogDensityOne_reachesOne_iff_trichotomy_zero`, `hasLogDensityZero_unbounded_iff_backwardTree_zero`, `hasLogDensityZero_reachesNontrivialCycle_iff_backwardTree_zero`, and quantitative cycle valuation-variance / ballot-excursion bounds (`TaoCycleBounds.lean`).
- **Unconditional Effective Stopping-Time Equality (`σ(n) = σ_c(n)`), Baker–Schneider Linear Forms & Simons–de Weger `1 ≤ m ≤ 18` Cycles**:
  - **Stopping-Time Equality** ([StoppingTimeEquality.lean](Collatz/StoppingTimeEquality.lean)): `stoppingTime_eq_of_coeffStoppingTime_le_16` (`96.774%` of all positive integers, zero exceptions to infinity), pure-kernel `stoppingTime_eq_coeffStoppingTime_le_100000`, and Tao AP/iterated-log corollaries.
  - **Two-Sided Effective Baker–Schneider Bound** ([ZeroEstimate.lean](Collatz/ZeroEstimate.lean), [RealInterpDet.lean](Collatz/RealInterpDet.lean), [Log23CF.lean](Collatz/Log23CF.lean), [LinearFormLog.lean](Collatz/LinearFormLog.lean), [DeepMCycles.lean](Collatz/DeepMCycles.lean)): `linear_form_log2_log3_two_sided`, `abs_two_pow_sub_three_pow_lower_bound`, **Steiner (1977)** (`steiner_theorem_unconditional`), **all `m`-spaced Sturmian cycles** (`no_mSpaced_sturmian_cycle_unconditional`), **Simons–de Weger `1 ≤ m ≤ 18`** (`no_nontrivial_mCycle_le_18_unconditional`), general effective finiteness (`nontrivial_mCycle_set_finite`), and **`nontrivial_cycle_length_ge_2966`** (`k ≥ 2,966`, `S ≥ 4,701`, `L ≥ 7,667`, backed by pure-kernel `rfl` verification of `1 ≤ n ≤ 917,504`).
  - **Classical Foundations & Barriers**: **Terras (1976)**, **Korec (1994)**, **Bernstein–Lagarias (1996)** `2`-adic conjugacy (`TwoAdic.lean`), **De Mol (2008)** 2-tag system (`TagSystem.lean`), and formalized mathematical barriers (`Barriers.lean`, `CounterexampleMaps.lean`).

---

## Lean 4 Library Inventory (55 Top-Level Modules + 13 `KrasikovCert` Sub-Modules = 68 Library Files + Independent Verification Harness)

Totals across all **68** library files imported via [Collatz.lean](Collatz.lean) (**55** top-level modules + **13** `Collatz/KrasikovCert/*` certificate sub-modules): **95,281 LOC**, **1,818** public definitions/structures (`360` in the 55 top-level modules + `1,458` certificate tree/data definitions in `Collatz/KrasikovCert/*`), **1,650** public theorems/lemmas (`1,639` in the 55 top-level modules + `11` in `Collatz/KrasikovCert/*`), plus **3,368 LOC** in [Collatz/Verify.lean](Collatz/Verify.lean) (`98,649 LOC` total, `1,734` `#print axioms` audited declarations).

### 1. Core Foundations & Bounded Verification

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/Basic.lean](Collatz/Basic.lean) | 387 | 14 / 42 | Canonical `collatzStep`, `collatzIter`, `ReachesOne`, `CollatzConjecture`; structural computable `twoVal`/`stripTwos`/`syracuseStep`/`syracuseIter`; proven equivalence `collatzConjecture_iff_syracuseConjecture`. |
| [Collatz/Core.lean](Collatz/Core.lean) | 699 | 14 / 51 | Drop-to-`1` induction, minimal counterexample, bounded/periodic dichotomy, compressed map `compStep`/`compIter`, Terras affine & mod-`2^k` periodicity, exact `syracuse_cycle_equation`. |
| [Collatz/CycleBounds.lean](Collatz/CycleBounds.lean) | 481 | 0 / 19 | Cycle rotation invariance, coprimality to `6`, Crandall–Eliahou inequalities (`syracuse_cycle_min_le`/`lt`), unconditional elimination of nontrivial Syracuse cycles for `1 ≤ k ≤ 5`. |
| [Collatz/BoundedCheck.lean](Collatz/BoundedCheck.lean) | 320 | 6 / 14 | Pure-kernel `rfl` range verifier proving `reachesOne_le_25000` and `syracuse_no_nontrivial_cycle_le_25000`. |

### 2. Descent, Sieve Certificates & Natural Density

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/Terras.lean](Collatz/Terras.lean) | 655 | 4 / 15 | Full unconditional **Terras (1976)** theorem: parity-vector bijection on `ZMod (2^k)`, binomial counting, variance bound `16 / k`, natural density `1` of finite stopping times. |
| [Collatz/Density.lean](Collatz/Density.lean) | 885 | 1 / 16 | Pure-`ℕ` telescoping bound, `HasNatDensityOne ↔ Filter.Tendsto`, full unconditional **Korec (1994)** (`korec_density_tendsto_one`, `korec_four_fifths_tendsto_one`), arbitrary-contraction density `1`. |
| [Collatz/MinimalCounterexample.lean](Collatz/MinimalCounterexample.lean) | 507 | 3 / 28 | Minimal counterexample residue exclusions (mod `2, 4, 8, 9, 16, 27, 32, 128`), infinite-family coalescence, and mod-`2^k` barriers. |
| [Collatz/SieveCert.lean](Collatz/SieveCert.lean) | 1,418 | 10 / 32 | Kernel-verified binary-trie stopping-time sieve certificates (`SieveTree`) and soundness proofs reducing range checks to surviving residue classes. |
| [Collatz/FastBoundedCheck.lean](Collatz/FastBoundedCheck.lean) | 334 | 3 / 11 | Sieve-accelerated pure-kernel verification up to `N = 393,216` (`reachesOne_le_393216`) and `nontrivial_cycle_length_ge_1636`. |
| [Collatz/DeepCycleBound.lean](Collatz/DeepCycleBound.lean) | 2,377 | 4 / 19 | Mod-`81` ancestor rule × depth-`16` trie (`1.130%` survival) pure-kernel `rfl` verification of `reachesOne_le_917504`, yielding unconditional **`nontrivial_cycle_length_ge_2966`** (`k ≥ 2,966`, `S ≥ 4,701`, `L ≥ 7,667`). |

### 3. 2-Adic Dynamics & Logarithmic Density Foundations

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/TwoAdic.lean](Collatz/TwoAdic.lean) | 854 | 11 / 44 | Full **Bernstein–Lagarias (1996)** `2`-adic conjugacy on `ℤ_[2]`: explicit inverse `Psi`, isometry (`norm_Phi_sub`, `isometry_Phi`), `Phi_bijective`, `Phi_compStep2`, `collatzConjecture_iff_twoAdic`, exact 2-to-1 fiber structure, existence of aperiodic `2`-adic orbits. |
| [Collatz/LogDensity.lean](Collatz/LogDensity.lean) | 1,738 | 16 / 60 | Logarithmic density, Syracuse pullback invariance, `L^(1/2)` contraction, and formalization of Tao's (2019) `3`-adic Syracuse random walk and transfer-operator bounds. |

### 4. Unconditional Cycle Exclusions & Two-Sided Effective Baker–Schneider Linear Forms

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/FareyCycles.lean](Collatz/FareyCycles.lean) | 339 | 0 / 10 | Pure-`ℕ` unimodular Farey-sandwich lower bounds on nontrivial Collatz cycles (`nontrivial_cycle_length_ge_253`, Bernoulli inequality `nat_bernoulli_sub`). |
| [Collatz/SturmianCycles.lean](Collatz/SturmianCycles.lean) | 876 | 2 / 4 | Pure `ZMod` Sturmian cycle coprimality and zero-Baker exclusion of low-amplitude Sturmian cycles. |
| [Collatz/Steiner.lean](Collatz/Steiner.lean) | 1,032 | 2 / 9 | Canonical `IsSteinerOneCycle`, compressed-map equivalence, Mersenne multiplier equations, three zero-Baker infinite families (`steiner_coprime`, `no_nontrivial_steiner_pow_three`, `no_steiner_mersenne_prime`), zero-orbit bootstrap `steiner_m_ge_971`. |
| [Collatz/MCycles.lean](Collatz/MCycles.lean) | 1,053 | 6 / 39 | Simons–de Weger `MCycle m` structure, Syracuse bridge, pure-`ℕ` product bound, universal exponential height bound `mCycle_height_bound`, unconditional Farey bootstraps for `m = 2..6`. |
| [Collatz/NearSturmianCycles.lean](Collatz/NearSturmianCycles.lean) | 2,103 | 7 / 29 | Master `m`-spaced Sturmian unification (`IsMSpacedSturmianCycle`, `mSpaced_gcd_dvd_mersenne`), zero-Baker elimination for `1 ≤ m ≤ 8`, `mSpaced_k_ge_971`, defect telescoping, `3`-adic memory truncation & linear complexity collapse. |
| [Collatz/ZeroEstimate.lean](Collatz/ZeroEstimate.lean) | 1,447 | 12 / 56 | Bivariate bi-degree & Sylvester resultant on `(ℚ[X])[Y]`, Bézout bound, Shift-Non-Associate Lemma, Schneider UFD zero estimate on `𝔾_a × 𝔾_m`, nonzero integer submatrix determinant (`schneider_exists_real_det_ge_one`). |
| [Collatz/RealInterpDet.lean](Collatz/RealInterpDet.lean) | 1,512 | 6 / 17 | Gram–Schmidt Hadamard inequality, Chebyshev–Vandermonde bound, exact Newton divided-difference & real Rolle MVT factorization, Leibniz derivative bound, tight column-telescoping perturbation bound (`schneider_det_abs_le`). |
| [Collatz/Log23CF.lean](Collatz/Log23CF.lean) | 1,265 | 9 / 49 | Exact `atanh` Taylor bounds & certified **50-digit** (`10^{-50}`) brackets on `Real.log 2` and `Real.log 3`; real-log unimodular Farey-sandwich engine; 2-step CF push to **`3.47 × 10^24`**; coprime-to-general `gcd` reduction & Route C bridges. |
| [Collatz/LinearFormLog.lean](Collatz/LinearFormLog.lean) | 1,177 | 0 / 14 | **100% Unconditional** effective linear forms in `Real.log 2`, `Real.log 3` (`linear_form_log2_log3_baker_unconditional`, `linear_form_log2_log3_unconditional`), **Steiner (1977)**, **all `m`-spaced Sturmian cycles**, and **Simons–de Weger `2..6`-cycles**. |
| [Collatz/MCycleFiniteness.lean](Collatz/MCycleFiniteness.lean) | 503 | 2 / 7 | **100% Unconditional** effective bounds (`mCycleMaxK`, `mCycleMaxX`, `mCycle_K_effective_bound`) and finiteness (`nontrivial_mCycle_set_finite`, `nontrivial_mCycle_tuples_finite`) of Collatz `m`-cycles for **every** `m ≥ 1`. |
| [Collatz/DeepMCycles.lean](Collatz/DeepMCycles.lean) | 2,716 | 0 / 32 | **Full Two-Sided Effective Baker–Schneider Bound** (`linear_form_log2_log3_two_sided`, `abs_two_pow_sub_three_pow_lower_bound`), sharp real-log height & arc-partition bounds, and **100% unconditional Simons–de Weger elimination for all `1 ≤ m ≤ 18`** (`no_nontrivial_mCycle_le_18_unconditional`). |

### 5. Terence Tao (2019 / *Forum of Mathematics, Pi* 2022) Theorem 1.1

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/TaoReduction.lean](Collatz/TaoReduction.lean) | 1,833 | 3 / 41 | Upper logarithmic density `upperLogDensity`, Collatz-to-Syracuse cutoff reduction, exact logarithmic equidistribution in APs, and finite-horizon pushforward to `syrMeasure m`. |
| [Collatz/TaoFourier.lean](Collatz/TaoFourier.lean) | 1,610 | 9 / 54 | Exact discrete Fourier analysis on `ZMod (3^m)`: `e3`, `dft3`, Plancherel identity (`dft3_plancherel`), `syrCharFun`, `syrMeasure_proj_eq`, and one-/two-step Fourier recurrences. |
| [Collatz/TaoSection2.lean](Collatz/TaoSection2.lean) | 1,450 | 10 / 29 | Syracuse affine identity, finite logarithmic probability (`logOddProb`, `logOddProb_mod_two_pow_tv`), first-passage API (`reachesLe`, `firstPassageTime`, `firstPassageLoc`), `Prop110Bound`, and Section 2 reduction `tao_2019_of_prop110`. |
| [Collatz/TaoProp114.lean](Collatz/TaoProp114.lean) | 3,188 | 9 / 55 | **Tao Section 5 (`Prop 1.17 → Prop 1.14`) & Finite Chernoff Toolkit**: `osc3`, `Prop114Decay`, finite-truncation Chernoff bounds, Tao Lemma 5.2 & Corollary 5.3 (`syrIntOffset_injective`), and `tao_prop_114_of_prop117`. |
| [Collatz/TaoProp117.lean](Collatz/TaoProp117.lean) | 2,949 | 14 / 72 | **100% Unconditional Tao Proposition 1.17 (`tao_prop_117 : Prop117Decay`)**: zero-Stirling binomial anti-concentration, exact martingale identity, `4`-adic black-run rigidity, and three-case `syrWeightedMax` contraction. |
| [Collatz/TaoProp108.lean](Collatz/TaoProp108.lean) | 1,858 | 2 / 16 | **Tao Section 3 (Prop 1.8) & Section 4 Good-Tube / First-Passage Bounds**: `syracuseVals_tv_le_of_mod_two_pow_tv`, `goodTube`, `logOddProb_not_goodTube`, and two-way mid-window equivalences. |
| [Collatz/TaoLemma42.lean](Collatz/TaoLemma42.lean) | 2,535 | 8 / 27 | **Tao Section 4 Core**: exact affine inversion, corrected Lemma 4.2 (`tao_lemma_4_2_loam` : `taoCn x E n X ≤ 3`), and `Prop114Decay` oscillation replacement (`tao_zeno_of_prop114`, `tao_triple_sum_approx_of_prop114`). |
| [Collatz/TaoTheorem11.lean](Collatz/TaoTheorem11.lean) | 471 | 0 / 9 | **Final Unconditional Capstone**: `tao_prop_110_unconditional`, `tao_theorem_1_7_unconditional`, `tao_theorem_1_7_collatz_unconditional`, **`tao_2019_almost_all_orbits_almost_bounded`**, `tao_2019_collatzMin_almost_bounded`, and `tao_2019_syracuse_almost_bounded`. |

### 6. Computability & Formalized Mathematical Barriers

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/Barriers.lean](Collatz/Barriers.lean) | 736 | 5 / 18 | Fixed-horizon barrier (`2^k - 1`), impossibility of periodic monotone Lyapunov functions (`no_periodic_monotone_lyapunov`), `{2, 3}`-local rational cycle completeness in `ℤ_{(2)}^× ∩ ℤ_{(3)}^×`. |
| [Collatz/TagSystem.lean](Collatz/TagSystem.lean) | 440 | 10 / 31 | **De Mol (2008)** exact 3-symbol 2-tag system simulation equivalence for the Collatz map. |
| [Collatz/CounterexampleMaps.lean](Collatz/CounterexampleMaps.lean) | 577 | 13 / 53 | Negative-integer cycles (`-1`, `-5`, `-17`) and the `3n - 1` sign-sensitivity meta-barrier ruling out sign-blind algebraic proofs. |

### 7. Record Krasikov–Lagarias `ReachesOne` Lower Bounds & Effective Stopping-Time Equality

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/StoppingTimeEquality.lean](Collatz/StoppingTimeEquality.lean) | 1,329 | 4 / 33 | Unconditional effective stopping-time equality (`stoppingTime_eq_of_log_ge_baker`, `stoppingTime_eq_of_coeffStoppingTime_le_16` covering `96.774%` of `ℕ`), pure-kernel `2 ≤ n ≤ 100,000` check, and Tao AP/iterated-log corollaries. |
| [Collatz/KrasikovLagarias.lean](Collatz/KrasikovLagarias.lean) | 5,848 | 36 / 106 | Complete dual Krasikov–Lagarias (2003) engine (Engine A discrete-Mellin + Engine B full Theorem 2.1 on `piStar`), compressed `3^(k-1)` `TriTree` + `wTree` pure-kernel verifier, built-in milestones (`0.43`, `0.60`, `0.61`), and Hard-Ceiling Barrier Theorem (`krasikov_lagarias_no_lambda_two`). |
| [Collatz/KrasikovCert.lean](Collatz/KrasikovCert.lean) (+ 13 `Collatz/KrasikovCert/*` sub-modules) | 3,282 | 1,458 / 19 | **New Machine-Checked World Record `γ = 213/250 = 0.852`** (`133` LOC, `0 / 8` top-level + `3,149` LOC, `1,458 / 11` across `Tree0..2.lean`, `Data.lean`, `Slice0..8.lean`): pure-kernel `rfl` verification of all `177,147` compressed `mod 3^12` states (`cert12_checkSubW`), yielding `reachesOneCount_crisp_lower_bound_0852`, `piStar_lower_bound_0852`, `0.85`, and `0.84`. |

### 8. Divergence Trichotomy, Universal Basins & Krasikov–Tao Operator Duality

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/TaoDivergence.lean](Collatz/TaoDivergence.lean) | 1,281 | 8 / 60 | Divergence trichotomy (`DivergentOrbit`, `OscillatingUnboundedOrbit`, `ReachesNontrivialCycle`, `BackwardTree`): `hasLogDensityZero_unbounded_iff_backwardTree_zero`, `hasLogDensityZero_reachesNontrivialCycle_iff_backwardTree_zero`, `hasLogDensityOne_reachesOne_iff_trichotomy_zero`. |
| [Collatz/TaoCycleBounds.lean](Collatz/TaoCycleBounds.lean) | 1,881 | 4 / 18 | Distinct-harmonic cycle coupling (`syracuse_cycle_distinct_harmonic_k_bound`, `syracuse_cycle_distinct_harmonic_amp_bound`), Tao block-tail cycle bound, valuation-variance / log-amplitude inequality (`syracuse_cycle_val_variance_le_log_amp_sq`), and ballot excursion bounds. |
| [Collatz/UniversalBasin.lean](Collatz/UniversalBasin.lean) | 2,206 | 4 / 39 | Universal `0.852` growth for `CycleFree` and backward trees (`backwardTree_card_lower_bound_cycleFree_0852`, `orbit_invariant_zero_one_0852`, `collatzConjecture_of_little_o_0852`), plus formalized impossibility of bounded adelic and trailing-ones Lyapunov functions (`no_bounded_adelic_lyapunov`, `unbounded_v2_lyapunov_counterexample`, `no_trailing_ones_lyapunov`). |
| [Collatz/KrasikovOperator.lean](Collatz/KrasikovOperator.lean) | 2,744 | 15 / 56 | Exact `3`-adic minimax operator `klMinOp` & Cesàro analysis (`klCesaroSum`, `haarMean`), Laplace stretched-exponential negative-moment theorem (`laplace_stretched_exp_decay_of_H1_H2`), and conditional `γ → 1` lift (`reachesOneCount_all_eps_of_laplace_H1_H2`). |
| [Collatz/KrasikovTaoDuality.lean](Collatz/KrasikovTaoDuality.lean) | 3,495 | 21 / 45 | Exact duality between Krasikov–Lagarias `klMinOp` and Tao's transfer operator (`taoBranchOp`, `taoMinOp`), subcritical eigenmeasure decay (`subcritical_eigenmeasure_taoDensity_decay`), concave-power subeigenfunctions, and odometer counterexample barrier (`odometer_counterexample_barrier`). |

### 9. Rhin (1987) Effective Irrationality Measure (`κ = 13.3`) & Post-Rhin Cycle Exclusions

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/ChebyshevLcm.lean](Collatz/ChebyshevLcm.lean) | 1,535 | 5 / 24 | 100% elementary zero-PNT Chebyshev-30 proof of `lcm(1..N) ≤ exp((1107/1000) * N)` (`chebyshev30_log_lcm_le`, `chebyshev30_lcm_le_exp`) with pure-kernel `rfl` base verification. |
| [Collatz/CycleAmplitudeComplexity.lean](Collatz/CycleAmplitudeComplexity.lean) | 3,994 | 5 / 29 | Syracuse valuation words, factor complexity `syrCycleValFactorCount`, zero-Baker exclusion of `{1,2,3}` complexity-3 cycles (`no_nontrivial_one_two_three_cycle_complexity_three`), endpoint-entropy bound, and Level-2 / Level-3 subshift period ceilings (`syracuse_cycle_level3_finite_of_rhin`). |
| [Collatz/RhinIntegral.lean](Collatz/RhinIntegral.lean) | 3,988 | 11 / 21 | Complete `(6, 7, 4; 7)` Beta-type Rhin integral formalization (`rhinPoly`, `rhinQ`, `rhinP1`, `rhinP2`, exact `Φ_n` prime-cancellation divisor `D_n`), yielding `rhin_linear_independence_1_log2_log3_of_lcm`, `rhinLogBoundNat_of_lcm`, and `two_pow_sub_three_pow_poly_lower_of_lcm`. |
| [Collatz/RhinLog23.lean](Collatz/RhinLog23.lean) | 106 | 0 / 8 | **100% Unconditional Rhin (1987) Capstone (`κ = 13.3`)**: `rhin_linear_form_log2_log3`, `two_pow_sub_three_pow_poly_lower`, `no_nontrivial_cycle_amplitude_le_202`, `syracuse_cycle_period_poly_lower`, `no_mSpaced_cycle_unconditional`, and `syracuse_cycle_level3_finite_unconditional`. |
| [Collatz/CycleAmplitudeStrip.lean](Collatz/CycleAmplitudeStrip.lean) | 2,687 | 11 / 18 | Pure-kernel `rfl` closed-form subshift strip certificates (`validStripWords`, 17-cell Plateau I & 32-cell Plateau II) + `RhinLog23` + 100-digit `atanh` CF chain proving **unconditional arbitrary-wave-count `no_nontrivial_cycle_amplitude_le_2105`, `no_nontrivial_cycle_amplitude_le_21_10`, and `no_nontrivial_cycle_amplitude_le_2135`** (`n_max / n_min ≤ 2.135`, zero primitivity). |
| [Collatz/PostRhinMCycles.lean](Collatz/PostRhinMCycles.lean) | 1,204 | 0 / 13 | 100+-OOM Post-Rhin `m`-cycle collapse (`mCycle_K_le_rhin_sharp`: `K ≤ 90 m (log₂ 3)^m`; single-exponential `mCycle_xmin_le_single_exp`), quasilinear polynomial-amplitude collapse (`mCycle_K_le_quasilinear_of_poly_amp`), and **sharpened unconditional Brox (2000)** (`no_nontrivial_mCycle_brox_le_five_fourths_logK`, `no_nontrivial_mCycle_brox_le_logK`). |
| [Collatz/PostRhinComplexityEntropy.lean](Collatz/PostRhinComplexityEntropy.lean) | 2,916 | 4 / 22 | Universal polynomial ascent/reduced-period lower bounds, mandatory positive `3`-adic resolution entropy, sub-exponential complexity finiteness, unconditional `False` for quadratic complexity at quadratic amplitude & `d ≤ 50`-defect Sturmian cycles, finite Jensen Shannon & Markov entropy bounds, sparse-descent elimination (`{1, ≥41}`, `{1, ≥61}`), and **positive-density sticky `{1, 2}` cycle elimination** (`no_nontrivial_cycle_sticky_binary_amp1000`). |

### 10. Unconditional Tao Remark 1.16 Natural Density, Weak-`L²` Pushforward & Superpolynomial Savings

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/TaoProp117Theta.lean](Collatz/TaoProp117Theta.lean) | 2,040 | 3 / 18 | `θ`-tilted `3`-adic Syracuse characteristic functions (`tiltZ`, `syrCharTheta`), exact `θ`-free `4ξ` recurrence (`norm_syrCharTheta_four_mul_le`), and uniform superpolynomial decay **`tao_prop_117_theta`** (`‖syrCharTheta m θ ξ‖ ≤ C · m^(-A)` uniformly in `θ ∈ ℝ`, `3 ∤ ξ`). |
| [Collatz/TaoSumCondMixing.lean](Collatz/TaoSumCondMixing.lean) | 3,126 | 4 / 27 | Exact sum-conditioned Syracuse measures (`syrSumProb`, `syrSumWeight`, `syrCondMeasure`), finite discrete Fourier inversion in `S`, and superpolynomial sum-conditioned `3`-adic mixing (`osc3_syrCondMeasure_superpoly`). |
| [Collatz/TaoNaturalDensityCore.lean](Collatz/TaoNaturalDensityCore.lean) | 3,719 | 9 / 57 | Upper/lower natural density (`natRatio`, `upperNatDensity`, `lowerNatDensity`), exact `[X/2, X]` dyadic pushforward & scale-overlap average, and full conditional Tao Remark 1.16 / invariant-set log-to-natural coupling engine. |
| [Collatz/TaoNaturalDensity.lean](Collatz/TaoNaturalDensity.lean) | 278 | 0 / 23 | **100% Unconditional Tao Remark 1.16 Natural-Density Capstone**: `syrCondMixing_unconditional`, `upperNatDensity_lt_of_upperLogDensity_lt`, `hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant`, **`tao_remark_1_16_natural_density`**, `tao_natural_density_ap`, and `hasNatDensityOne_reachesOne_iff_log`. |
| [Collatz/TaoWeakL2Pushforward.lean](Collatz/TaoWeakL2Pushforward.lean) | 2,736 | 1 / 5 | Unified weak-`L²` quantitative pushforward engine: `C`-free total sum-conditioned mixing (`sum_osc3_syrSumWeight_superpoly`), elementary stopping-time weak-`L²` decomposition (`syrSumWeight_weakL2_decomp`), polynomial `L²` energy bound (`syrMeasure_L2_poly_bound`: `≤ 528 m^4`), master two-predicate dyadic pushforward (`syr_pushforward_dyadic_weakL2_bound`), and `1/√n`-weighted scale-overlap lemma (`syr_scale_average_inv_sqrt_le_logRatio`). |
| [Collatz/TaoQuantNaturalDensity.lean](Collatz/TaoQuantNaturalDensity.lean) | 2,561 | 0 / 10 | **Quantitative Natural-Density Master Theorems (Upgrades A & B)**: `korec_power_saving_49_50`, `superpoly_odd_induction_step`, **superpolynomial `n^ε` natural-density savings** (`tao_natural_density_superpoly_rpow`, `tao_natural_density_superpoly_rpow_ap`), **sharp `(upperLogDensity E)^(1/2 - ε)` coupling** (`upperNatDensity_le_rpow_upperLogDensity_of_collatz_inv`, `upperNatDensity_backwardTree_le_rpow_upperLogDensity`), and **poly-log cutoff decay** (`tao_cutoff_natural_density_poly_log`, `tao_delayed_cutoff_natural_density_poly_log`). |

### Standalone Verification Harness

| File | LOC | Summary |
| :--- | ---: | :--- |
| [Collatz/Verify.lean](Collatz/Verify.lean) | 3,368 | Independent soundness & axiom-audit harness checking **1,734** exported declarations against canonical definitions (including raw unfolded `canonical_tao_2019_theorem_1_1`, `canonical_reachesOne_world_record_0852`, `canonical_tao_remark_1_16_natural_density`, `canonical_rhin_linear_form_log2_log3`, `canonical_no_nontrivial_cycle_amplitude_le_2135`, `canonical_no_nontrivial_mCycle_brox_five_fourths_logK`, `canonical_tao_natural_density_superpoly_rpow`, and `canonical_tao_cutoff_natural_density_poly_log`) and confirming `{propext, Classical.choice, Quot.sound}` only. |

---

## Research Analyses & Computational Reports

- [research/descent_analysis.md](research/descent_analysis.md), [research/novel_descent_techniques.md](research/novel_descent_techniques.md) — Global descent, stopping-time density, sieve/Lyapunov barriers, divergence trichotomy, and universal `0.852` basins.
- [research/cycles_analysis.md](research/cycles_analysis.md), [research/cycles_frontier.md](research/cycles_frontier.md), [research/novel_cycle_techniques.md](research/novel_cycle_techniques.md) — Cycle equations, Steiner/Simons–de Weger, Schneider–Rolle–Resultant linear forms, and distinct-harmonic / subshift amplitude-complexity theory.
- [research/rhin_log2_log3_blueprint.md](research/rhin_log2_log3_blueprint.md), [research/post_rhin_cycle_frontiers.md](research/post_rhin_cycle_frontiers.md) — Zero-PNT Chebyshev-30 + `(6,7,4;7)` Rhin `κ = 13.3` blueprint, Plateau I/II closed-form strip certificates (`C ≤ 2.135`), 100+-OOM `m`-cycle collapse, sharpened Brox, and `3`-adic Shannon/Markov entropy elimination.
- [research/tao_analysis.md](research/tao_analysis.md), [research/tao_full_blueprint.md](research/tao_full_blueprint.md), [research/tao_section24_spec.md](research/tao_section24_spec.md) — Complete Lean-4 architecture & specification for Tao (2019) Theorem 1.1.
- [research/tao_natural_density_blueprint.md](research/tao_natural_density_blueprint.md), [research/tao_superpoly_nat_density.md](research/tao_superpoly_nat_density.md), [research/lagarias_weiss_flln_blueprint.md](research/lagarias_weiss_flln_blueprint.md) — Unconditional Tao Remark 1.16 natural-density proof, unified weak-`L²` pushforward blueprint for superpolynomial `n^ε` & `(log N₀)^(-1/10 + ε)` bounds, and Lagarias–Weiss / FLLN descent-time blueprint.
- [research/krasikov_lagarias_blueprint.md](research/krasikov_lagarias_blueprint.md), [research/kl_conjecture11_attack.md](research/kl_conjecture11_attack.md) — Dual Krasikov–Lagarias `γ = 0.852` certificate architecture, `γ_k < 1` hard-ceiling barrier, and Krasikov–Tao transfer-operator duality.
- [research/AUDIT.md](research/AUDIT.md) — Complete stage-by-stage (Stages 1–48) independent soundness, non-interference, cheat-grep, and `#print axioms` audit log.
- [experiments/REPORT.md](experiments/REPORT.md) — Full computational exploration log (§1–§11.12): stopping-time sieves, exact Route C & `m = 1..18` scans, Tao Prop 1.17/1.14 & `θ`-tilted sum-conditioned mixing diagnostics, Krasikov–Lagarias `K = 2..18` sweeps & duality probes, Chebyshev-30 / Rhin `κ = 13.3` & Plateau I–IV subshift verification, post-Rhin cycle entropy verification, and Lagarias–Weiss FLLN empirical validation.

---

## Reproducibility & Verification

Requires Lean 4 (`elan` / `lake`) matching [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.36.0`).

```bash
# Fetch prebuilt Mathlib4 oleans (recommended on fresh clones)
lake exe cache get

# Build the unified 68-file Collatz library (55 top-level + 13 KrasikovCert sub-modules; 0 errors, 0 warnings)
lake build

# Run the standalone soundness & #print axioms verification harness (1,734 audited items)
lake build Collatz.Verify
```
