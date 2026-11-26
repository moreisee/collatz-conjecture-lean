# Collatz ($3n+1$) Formalization & Research Repository (Lean 4)

> **Epistemic Status — Read First**
>
> **The full Collatz conjecture (`CollatzConjecture : ∀ n : ℕ, 0 < n → ReachesOne n`) remains an open problem in mathematics and is NOT proved in this repository.**
>
> Every theorem in this library is machine-checked in **Lean 4 (`v4.36.0`)** + **Mathlib4 (`v4.36.0`)** with:
> - **0 `sorry`**, **0 `admit`**, **0 custom `axiom`**, **0 `native_decide`**, **0 `unsafe`/`implemented_by`/`extern`/`partial`**, **0 `maxHeartbeats`/`maxRecDepth`/linter overrides** (and 0 `set_option` of any kind in Phases 4–6; only local `exponentiation.threshold` for `norm_num` in 6 earlier cycle modules)
> - Standard Lean foundational axioms only: `{propext, Classical.choice, Quot.sound}`
> - Every historical landmark theorem listed below — including a **new machine-checked world record `γ = 213/250 = 0.852`** for `#{n ≤ X | ReachesOne n} ≥ c · X^γ` (beating **Krasikov–Lagarias (2003)** `γ = 0.84`), **Terence Tao (2019 / *Forum of Mathematics, Pi* 2022) Theorem 1.1** (*almost all Collatz orbits attain almost bounded values*), **unconditional effective stopping-time equality (`σ(n) = σ_c(n)`)**, **Terras (1976)**, **Steiner (1977)**, **Korec (1994)**, **Bernstein–Lagarias (1996)**, **Brox (2000)**, **Simons (2005)**, **Simons–de Weger (2005)** (unconditional elimination through **`1 ≤ m ≤ 18`** and general effective `m`-cycle finiteness for all `m ≥ 1`), **De Mol (2008)**, and a **full two-sided effective Baker–Schneider linear form in `Real.log 2` and `Real.log 3`** — is proved **100% unconditionally**.

---

## Highlights of Machine-Checked Unconditional Results

- **New Machine-Checked World Record `γ = 213/250 = 0.852` (Beating Krasikov–Lagarias 2003 `γ = 0.84`) — 100% Pure-Kernel `rfl`**:
  - **`reachesOneCount_crisp_lower_bound_0852`** & **`reachesOneCount_lower_bound_0852`**: unconditionally proves for **all** `X ≥ 1`,
    `(4000 / (32 * 582404) : ℝ) * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (reachesOneCount X : ℝ)`,
    beating the 23-year Krasikov–Lagarias (*Acta Arith.* 2003) record `γ = 0.84` by `+0.012` via a pure-kernel `rfl`-checked `k = 12` (`mod 3^12 = 531,441`, `177,147` compressed states) `TriTree` certificate (`cert12_checkSubW`), with **0 `native_decide`** and **0 `set_option`**.
  - **`piStar_lower_bound_0852`** & **`piStar_lower_bound_085`**: full local Krasikov–Lagarias (2003) Theorem 2.1 lower bounds on `piStar a X` for every `a ≥ 5` with `ReachesOne a`, `3 ∤ a`, and `X ≥ a`, plus named milestones **`reachesOneCount_crisp_lower_bound_085`** / **`reachesOneCount_lower_bound_085`** (`γ = 17/20 = 0.85`), **`reachesOneCount_lower_bound_krasikov_lagarias_2003`** (`γ = 21/25 = 0.84`), and built-in `KrasikovLagarias.lean` milestones (`0.43`, `0.60`, `0.61`).
  - **Hard-Ceiling Barrier Theorem (`krasikov_lagarias_no_lambda_two`)**: rigorously proves that for **every** finite modulus `3^k` (`k ≥ 2`), no nonzero nonnegative vector satisfies `c ≤ klOpTwo k c` — proving the Krasikov–Lagarias finite-level method strictly obeys `γ_k < 1` for every finite `k`.
- **Terence Tao (2019 / *Forum of Mathematics, Pi* 2022) Theorem 1.1 — 100% Unconditional**:
  - `tao_2019_almost_all_orbits_almost_bounded`: for **every** function `f : ℕ → ℝ` with `Filter.Tendsto f Filter.atTop Filter.atTop`, the set `{n : ℕ | ∃ k : ℕ, (collatzIter k n : ℝ) < f n}` has **logarithmic density `1`** (`HasLogDensityOne`).
  - `tao_2019_collatzMin_almost_bounded` & `tao_2019_syracuse_almost_bounded`: equivalent formulations in terms of `collatzMin` and the odd Syracuse map `syracuseIter`.
  - `tao_theorem_1_7_unconditional` & `tao_theorem_1_7_collatz_unconditional`: quantitative `O((Real.log N₀)^(-1/5))` upper logarithmic density decay for both odd Syracuse orbits and all Collatz orbits.
  - Complete self-contained elementary finite-sum pipeline (zero `MeasureTheory`, zero Stirling's formula, zero complex contour integrals):
    - **Proposition 1.17 (`tao_prop_117`)**: superpolynomial decay `‖syrCharFun m ξ‖ ≤ C * m^(-A)` uniformly over all primitive `3 ∤ ξ` in `ZMod (3^m)`, via elementary binomial anti-concentration, exact martingale identities, and `4`-adic black-run geometry.
    - **Proposition 1.14 (`tao_prop_114_of_prop117`)**: fine-scale `3`-adic oscillation decay `osc3 m n h (syrMeasure n) ≤ C * m^(-A)` via stopping-time splitting, high-frequency Plancherel on `ZMod (3^n)`, and `3`-adic separation (Tao Lemma 5.2 & Corollary 5.3).
    - **Proposition 1.10 (`tao_prop_110_unconditional`)**: first-passage logarithmic-density transport between `[x^α, x^(α^2)]` and `[x^(α^2), x^(α^3)]` via Proposition 1.8 (`syracuseVals_tv_le_of_mod_two_pow_tv`), exact affine inversion (`tao_affine_inversion_iff`), corrected Lemma 4.2 (`tao_lemma_4_2_loam`: `taoCn x E n X ≤ 3`), and oscillation replacement (`tao_zeno_of_prop114`, `tao_triple_sum_approx_of_prop114`).
- **Unconditional Effective Stopping-Time Equality (`σ(n) = σ_c(n)`) & Tao (2019) Corollaries** ([Collatz/StoppingTimeEquality.lean](Collatz/StoppingTimeEquality.lean)):
  - **`stoppingTime_eq_of_log_ge_baker`** & **`stoppingTime_eq_of_log_ge_div30`**: effective Baker–Schneider sufficient thresholds guaranteeing exact stopping-time equality `stoppingTime n = coeffStoppingTime n`.
  - **`stoppingTime_eq_of_coeffStoppingTime_le_16`**: unconditional infinite-family equality for **every** `n ≥ 2` with `coeffStoppingTime n ≤ 16` (`63,422 / 65,536 = 96.774%` of all positive integers, zero exceptions to infinity), plus pure-kernel verification **`stoppingTime_eq_coeffStoppingTime_le_100000`** for every `2 ≤ n ≤ 100,000`.
  - **`tao_2019_ap_logDensity`** / **`tao_2019_ap_relLogDensityOne`**: Tao Theorem 1.1 restricted to any arithmetic progression `n ≡ r (mod q)` (exact density `1/q`, relative density `1`), plus **`tao_2019_iterated_log_descent`**, **`tao_2019_log_descent`**, **`tao_2019_log_log_descent`**, and **`tao_2019_any_power_descent`** (`n^ε` for any `ε > 0`).
- **Full Two-Sided Effective Baker–Schneider Linear Form in `Real.log 2` and `Real.log 3`**:
  - `linear_form_log2_log3_two_sided` & `linear_form_log2_log3_two_sided_max`: for **all** `k ≥ 1, S ≥ 1`,
    `Real.exp (-60000 * (Nat.log2 k + 1) ^ 4) ≤ |S * Real.log 2 - k * Real.log 3|`.
  - `abs_two_pow_sub_three_pow_lower_bound`: explicit two-sided effective lower bound on `|(2 : ℝ)^S - (3 : ℝ)^k|` for all `k ≥ 1, S ≥ 1`.
  - `linear_form_log2_log3_baker_unconditional` & `linear_form_log2_log3_unconditional` (`3^k < 2^S`): `2 ^ (-(k : ℝ) / 30) ≤ S * Real.log 2 - k * Real.log 3` for all `k ≥ 971` (and reversed `linear_form_log2_log3_rev_unconditional` for `2^S < 3^k`).
- **Unconditional Collatz Cycle Exclusions (`1 ≤ m ≤ 18`) & General Effective Finiteness**:
  - **Steiner (1977)** (`steiner_theorem_unconditional`): the unique positive Steiner 1-cycle (circuit) is `(1, 1, 1)`.
  - **All `m`-Spaced Sturmian Cycles** (`no_mSpaced_sturmian_cycle_unconditional`): zero positive `m`-spaced Sturmian cycles exist for any `m ≥ 1` (strictly unifying Sturmian cycles and Steiner 1-cycles).
  - **Simons (2005) & Simons–de Weger (2005) through `m = 18`** (`no_nontrivial_mCycle_le_18_unconditional`, plus named `no_nontrivial_sevenCycle_unconditional` through `no_nontrivial_eighteenCycle_unconditional`): no nontrivial Collatz `m`-cycle exists for any **`1 ≤ m ≤ 18`**, combining the two-sided Baker–Schneider bound, sharp real-log height bounds (`mCycle_sharp_real_log_height`), and arc-partition height bounds (`mCycle_arc_partition_height`).
  - **Brox (2000) / Simons–de Weger Effective Finiteness** (`mCycle_K_effective_bound`, `nontrivial_mCycle_set_finite`): for **every** `m ≥ 1`, the set of nontrivial Collatz `m`-cycles is finite with explicit computable upper bounds `mCycleMaxK m` and `mCycleMaxX m`.
  - **General Cycle Length Lower Bound** (`nontrivial_cycle_length_ge_2966`): every nontrivial Syracuse cycle has `k ≥ 2,966` odd steps, `S ≥ 4,701` halvings, and `L ≥ 7,667` total Collatz steps (backed by pure-kernel `rfl` verification of all `1 ≤ n ≤ 917,504`).
- **Almost-All Natural-Density Descent & Metric Dynamics**:
  - **Terras (1976)** (`terras_stopping_time_density_tendsto_one`): natural density `1` of positive integers have finite stopping time (`O(1/k)` exceptional tail).
  - **Korec (1994)** (`korec_density_tendsto_one`, `korec_four_fifths_tendsto_one`): for every `θ > log 3 / log 4 ≈ 0.79248` (in particular `n^(4/5)`), natural density `1` of positive integers drop below `n^θ`.
  - **Bernstein–Lagarias (1996)** (`isometry_Phi`, `Phi_bijective`, `Phi_compStep2`, `collatzConjecture_iff_twoAdic`): exact `2`-adic isometric conjugacy `Φ : ℤ_[2] ≃ ℤ_[2]` between the compressed Collatz map and the shift map.
- **Computability & Formalized Mathematical Barriers**:
  - **De Mol (2008)** (`TagSystem.lean`): exact simulation of the Collatz map by a 3-symbol 2-tag system.
  - **Barriers (`Barriers.lean`, `CounterexampleMaps.lean`)**: fixed-horizon barrier (`2^k - 1`), impossibility of periodic monotone Lyapunov functions, `{2, 3}`-local rational cycle completeness, and the `3n - 1` / negative-integer sign-sensitivity meta-barrier.

---

## Lean 4 Library Inventory (37 Top-Level Modules + 13 `KrasikovCert` Sub-Modules = 50 Library Files + Independent Verification Harness)

Totals across all **50** library files imported via [Collatz.lean](Collatz.lean) (**37** top-level modules + **13** `Collatz/KrasikovCert/*` certificate sub-modules): **52,784 LOC**, **1,713** public definitions/structures (`255` in the 37 top-level modules + `1,458` certificate tree/data definitions in `Collatz/KrasikovCert/*`), **1,180** public theorems/lemmas (`1,169` in the 37 top-level modules + `11` in `Collatz/KrasikovCert/*`).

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
| [Collatz/DeepCycleBound.lean](Collatz/DeepCycleBound.lean) | 2,377 | 4 / 19 | Mod-`81` ancestor rule (`MinimalCounterexample.mod_81_ne_ten`) × depth-`16` trie (`59,972 / 5,308,416 = 1.130%` survival) pure-kernel `rfl` verification of `reachesOne_le_917504`, yielding unconditional **`nontrivial_cycle_length_ge_2966`** (`k ≥ 2,966`, `S ≥ 4,701`, `L ≥ 7,667`). |

### 3. 2-Adic Dynamics & Logarithmic Density Foundations

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/TwoAdic.lean](Collatz/TwoAdic.lean) | 854 | 11 / 44 | Full **Bernstein–Lagarias (1996)** `2`-adic conjugacy on `ℤ_[2]`: explicit inverse `Psi`, isometry (`norm_Phi_sub`, `isometry_Phi`), `Phi_bijective`, `Phi_compStep2`, `collatzConjecture_iff_twoAdic`, exact 2-to-1 fiber structure, existence of aperiodic `2`-adic orbits. |
| [Collatz/LogDensity.lean](Collatz/LogDensity.lean) | 1,738 | 16 / 60 | Logarithmic density, Syracuse pullback invariance, `L^(1/2)` contraction, and formalization of Tao's (2019) `3`-adic Syracuse random walk and transfer-operator bounds. |

### 4. Unconditional Cycle Exclusions & Two-Sided Effective Linear Forms in Logarithms

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/FareyCycles.lean](Collatz/FareyCycles.lean) | 339 | 0 / 10 | Pure-`ℕ` unimodular Farey-sandwich lower bounds on nontrivial Collatz cycles (`nontrivial_cycle_length_ge_253`, Bernoulli inequality `nat_bernoulli_sub`). |
| [Collatz/SturmianCycles.lean](Collatz/SturmianCycles.lean) | 876 | 2 / 4 | Pure `ZMod` Sturmian cycle coprimality and zero-Baker exclusion of low-amplitude Sturmian cycles. |
| [Collatz/Steiner.lean](Collatz/Steiner.lean) | 1,032 | 2 / 9 | Canonical `IsSteinerOneCycle`, compressed-map equivalence, Mersenne multiplier equations, three zero-Baker infinite families (`steiner_coprime`, `no_nontrivial_steiner_pow_three`, `no_steiner_mersenne_prime`), zero-orbit bootstrap `steiner_m_ge_971`. |
| [Collatz/MCycles.lean](Collatz/MCycles.lean) | 1,053 | 6 / 39 | Simons–de Weger `MCycle m` structure, Syracuse bridge, pure-`ℕ` product bound, universal exponential height bound `mCycle_height_bound`, unconditional Farey bootstraps for `m = 2..6`. |
| [Collatz/NearSturmianCycles.lean](Collatz/NearSturmianCycles.lean) | 2,103 | 7 / 29 | Master `m`-spaced Sturmian unification (`IsMSpacedSturmianCycle`, `mSpaced_gcd_dvd_mersenne`), zero-Baker elimination for `1 ≤ m ≤ 8`, `mSpaced_k_ge_971`, defect telescoping (`w = 1` counterexample at `(8, 13)`), 3-adic memory truncation & linear complexity collapse. |
| [Collatz/ZeroEstimate.lean](Collatz/ZeroEstimate.lean) | 1,447 | 12 / 56 | Bivariate bi-degree & Sylvester resultant on `(ℚ[X])[Y]`, Bézout bound, Shift-Non-Associate Lemma, Schneider UFD zero estimate on `𝔾_a × 𝔾_m`, nonzero integer submatrix determinant (`schneider_exists_real_det_ge_one`). |
| [Collatz/RealInterpDet.lean](Collatz/RealInterpDet.lean) | 1,512 | 6 / 17 | Gram–Schmidt Hadamard inequality, Chebyshev–Vandermonde bound, exact Newton divided-difference & real Rolle MVT factorization, Leibniz derivative bound, tight column-telescoping perturbation bound (`schneider_det_abs_le`). |
| [Collatz/Log23CF.lean](Collatz/Log23CF.lean) | 1,265 | 9 / 49 | Exact `atanh` Taylor bounds & certified **50-digit** (`10^{-50}`) brackets on `Real.log 2` and `Real.log 3`; real-log unimodular Farey-sandwich engine; 2-step CF push to **`3.47 × 10^24`** (`steiner_m_ge_3e24`, `mSpaced_k_ge_3e24`, `twoCycle_K_ge_3e24`..`sixCycle_K_ge_3e24`); coprime-to-general `gcd` reduction & Route C bridges. |
| [Collatz/LinearFormLog.lean](Collatz/LinearFormLog.lean) | 1,177 | 0 / 14 | **100% Unconditional** effective linear forms in `Real.log 2`, `Real.log 3` (`linear_form_log2_log3_baker_unconditional`, `linear_form_log2_log3_unconditional`), **Steiner's 1977 theorem** (`steiner_theorem_unconditional`), **all `m`-spaced Sturmian cycles** (`no_mSpaced_sturmian_cycle_unconditional`), and **Simons–de Weger `2..6`-cycles** (`no_nontrivial_mCycle_le_six_unconditional`). |
| [Collatz/MCycleFiniteness.lean](Collatz/MCycleFiniteness.lean) | 503 | 2 / 7 | **100% Unconditional** effective bounds (`mCycleMaxK`, `mCycleMaxX`, `mCycle_K_effective_bound`) and finiteness (`nontrivial_mCycle_set_finite`, `nontrivial_mCycle_tuples_finite`) of Collatz `m`-cycles for **every** `m ≥ 1`. |
| [Collatz/DeepMCycles.lean](Collatz/DeepMCycles.lean) | 2,716 | 0 / 32 | **Full Two-Sided Effective Baker–Schneider Bound** (`linear_form_log2_log3_two_sided`, `abs_two_pow_sub_three_pow_lower_bound`), sharp real-log height & arc-partition bounds (`mCycle_sharp_real_log_height`, `mCycle_arc_partition_height`), and **100% unconditional Simons–de Weger elimination for all `1 ≤ m ≤ 18`** (`no_nontrivial_mCycle_le_18_unconditional`). |

### 5. Terence Tao (2019 / *Forum of Mathematics, Pi* 2022) Theorem 1.1

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/TaoReduction.lean](Collatz/TaoReduction.lean) | 1,833 | 3 / 41 | Upper logarithmic density `upperLogDensity`, Collatz-to-Syracuse cutoff reduction (`tao_reduction_to_syracuse_cutoff`), exact logarithmic equidistribution in arithmetic progressions, and finite-horizon pushforward of Syracuse orbits to `syrMeasure m` (`sum_bounded_tuples_eq_syrKernel`). |
| [Collatz/TaoFourier.lean](Collatz/TaoFourier.lean) | 1,610 | 9 / 54 | Exact discrete Fourier analysis on `ZMod (3^m)`: `e3`, `dft3`, Plancherel identity (`dft3_plancherel`), `syrCharFun`, `syrMeasure_proj_eq`, and exact one-step / two-step Fourier recurrences (`syrCharFun_two_mul`, `norm_syrCharFun_four_mul_le`, `syrMaxPrim_poly_decay`). |
| [Collatz/TaoSection2.lean](Collatz/TaoSection2.lean) | 1,450 | 10 / 29 | Syracuse affine identity (`syrAffineConst`, `syracuseVals_eq_iff_affine`), finite logarithmic probability (`logOddSet`, `logOddSum`, `logOddProb`, `sum_inv_ap_Icc_le`, `logOddProb_mod_two_pow_tv`), first-passage API (`reachesLe`, `firstPassageTime`, `firstPassageLoc`), `Prop110Bound`, and Section 2 reduction **`tao_2019_of_prop110`**. |
| [Collatz/TaoProp114.lean](Collatz/TaoProp114.lean) | 3,188 | 9 / 55 | **Tao Section 5 (`Prop 1.17 → Prop 1.14`) & Finite Chernoff Toolkit**: `Prop117Decay`, `projThreePow`, `avg3`, `osc3`, `Prop114Decay`, finite-truncation Chernoff (`geomTrunc_upper_three_halves`, `geomTrunc_two_sided_chernoff`, `geomTrunc_slice_chernoff`), Tao Lemma 5.2 & Corollary 5.3 (`syrIntOffset_injective`, `syrIntOffset_lt_three_pow`), and **`tao_prop_114_of_prop117`**. |
| [Collatz/TaoProp117.lean](Collatz/TaoProp117.lean) | 2,949 | 14 / 72 | **100% Unconditional Tao Proposition 1.17 (`tao_prop_117 : Prop117Decay`)**: zero-Stirling binomial anti-concentration (`binomProb_central_sq_le`), exact martingale identity (`sum_pathWeight_mul_martingaleWeight`), `4`-adic black-run rigidity (`black_run_rigidity`, `deepBlack_interval_card_le`), and three-case `syrWeightedMax` contraction. |
| [Collatz/TaoProp108.lean](Collatz/TaoProp108.lean) | 1,858 | 2 / 16 | **Tao Section 3 (Proposition 1.8) & Section 4 Good-Tube / First-Passage Bounds**: `syracuseVals_tv_le_of_mod_two_pow_tv`, `logOddProb_syracuseVals_tv`, `goodTube`, `logOddProb_not_goodTube`, `tao_prop_110_fail`, `logOddProb_firstPassageTime_not_mem_Iy`, and two-way mid-window equivalences (`goodTube_firstPassage_implies_mid_window`, `mid_window_goodTube_implies_firstPassage`). |
| [Collatz/TaoLemma42.lean](Collatz/TaoLemma42.lean) | 2,535 | 8 / 27 | **Tao Section 4 Core**: `taoN0`, `taoM0`, `taoIy`, `taoEPrime`, `taoCn`, `taoZ`, `taoGoodTuples`, exact affine inversion (`tao_affine_inversion_iff`, `tao_inversion_weight_approx`), corrected Lemma 4.2 (`tao_lemma_4_2_loam` : `taoCn x E n X ≤ 3`, `taoZ_le_three`), and `Prop114Decay` oscillation replacement (`tao_zeno_of_prop114`, `tao_triple_sum_approx_of_prop114`). |
| [Collatz/TaoTheorem11.lean](Collatz/TaoTheorem11.lean) | 471 | 0 / 9 | **Final Unconditional Capstone**: `tao_prop_110_of_prop114`, `tao_prop_110_unconditional`, `tao_theorem_1_7_unconditional`, `tao_theorem_1_7_collatz_unconditional`, **`tao_2019_almost_all_orbits_almost_bounded`**, `tao_2019_collatzMin_almost_bounded`, and `tao_2019_syracuse_almost_bounded`. |

### 6. Computability & Formalized Mathematical Barriers

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/Barriers.lean](Collatz/Barriers.lean) | 736 | 5 / 18 | Fixed-horizon barrier (`2^k - 1`), impossibility of periodic monotone Lyapunov functions (`no_periodic_monotone_lyapunov`), `{2, 3}`-local rational cycle completeness in `ℤ_{(2)}^× ∩ ℤ_{(3)}^×`. |
| [Collatz/TagSystem.lean](Collatz/TagSystem.lean) | 440 | 10 / 31 | **De Mol (2008)** exact 3-symbol 2-tag system simulation equivalence for the Collatz map. |
| [Collatz/CounterexampleMaps.lean](Collatz/CounterexampleMaps.lean) | 577 | 13 / 53 | Negative-integer cycles (`-1`, `-5`, `-17`) and the `3n - 1` sign-sensitivity meta-barrier ruling out sign-blind algebraic proofs. |

### 7. Record Krasikov–Lagarias `ReachesOne` Lower Bounds & Effective Stopping-Time Equality

| Module | LOC | Public Defs / Thms | Summary |
| :--- | ---: | ---: | :--- |
| [Collatz/StoppingTimeEquality.lean](Collatz/StoppingTimeEquality.lean) | 1,329 | 4 / 33 | Unconditional effective stopping-time equality (`stoppingTime_eq_of_log_ge_baker`, `stoppingTime_eq_of_log_ge_div30`), infinite-family `σ_c(n) ≤ 16` theorem covering `96.774%` of integers (`stoppingTime_eq_of_coeffStoppingTime_le_16`), pure-kernel `2 ≤ n ≤ 100,000` check (`stoppingTime_eq_coeffStoppingTime_le_100000`), and Tao (2019) AP & iterated-log/sublinear-power corollaries (`tao_2019_ap_relLogDensityOne`, `tao_2019_any_power_descent`). |
| [Collatz/KrasikovLagarias.lean](Collatz/KrasikovLagarias.lean) | 5,848 | 36 / 106 | Complete dual Krasikov–Lagarias (2003) engine: exact mod-`3^k` bijections, compressed `3^(k-1)` `TriTree` + `wTree` pure-kernel verifier (`KrasikovCert`, `TriTree.checkZipMin3`, `checkSubW`), Engine A discrete-Mellin bounds (`reachesOneCount_lower_bound_of_cert_wtree`), Engine B full Theorem 2.1 on `piStar` (`krasikov_lagarias_thm21`, `piStar_lower_bound_of_cert_wtree`, `reachesOneCount_crisp_lower_bound_of_cert_wtree`), built-in milestones (`0.43`, `0.60`, `0.61`), and Hard-Ceiling Barrier Theorem (`krasikov_lagarias_no_lambda_two`). |
| [Collatz/KrasikovCert.lean](Collatz/KrasikovCert.lean) (+ 13 `Collatz/KrasikovCert/*` sub-modules) | 3,282 | 1,458 / 19 | **New Machine-Checked World Record `γ = 213/250 = 0.852`** (`133` LOC, `0 / 8` top-level + `3,149` LOC, `1,458 / 11` across `Tree0..2.lean`, `Data.lean`, `Slice0..8.lean`): pure-kernel `rfl` verification of all `177,147` compressed `mod 3^12` states (`cert12_checkSubW`), yielding `reachesOneCount_crisp_lower_bound_0852`, `reachesOneCount_lower_bound_0852`, `piStar_lower_bound_0852`, plus `0.85` (`reachesOneCount_lower_bound_085`, `piStar_lower_bound_085`) and Krasikov–Lagarias 2003 `0.84` (`reachesOneCount_lower_bound_krasikov_lagarias_2003`). |

### Standalone Verification Harness

| File | LOC | Summary |
| :--- | ---: | :--- |
| [Collatz/Verify.lean](Collatz/Verify.lean) | 2,220 | Independent soundness & axiom-audit harness checking exported theorems against canonical definitions (including fully unfolded `canonical_tao_2019_theorem_1_1` and `canonical_reachesOne_world_record_0852`) and confirming `{propext, Classical.choice, Quot.sound}` only. |

---

## Research Analyses & Computational Reports

- [research/descent_analysis.md](research/descent_analysis.md) — Global descent, stopping-time density, sieve barriers, and Lyapunov impossibility analysis.
- [research/cycles_analysis.md](research/cycles_analysis.md) — Cycle equations, Crandall–Eliahou / Farey / Sturmian / Steiner / Simons–de Weger analysis.
- [research/tao_analysis.md](research/tao_analysis.md) — Tao (2019) logarithmic density, `3`-adic Syracuse random walk, and transfer-operator analysis.
- [research/cycles_frontier.md](research/cycles_frontier.md) — Near-Sturmian unification, `3`-adic complexity collapse, and the real-variable Schneider–Rolle–Resultant blueprint for unconditional effective linear forms in `log 2` and `log 3`.
- [research/tao_full_blueprint.md](research/tao_full_blueprint.md) — Complete Lean-4 architecture & mathematical blueprint for Tao (2019) Theorem 1.1 (`Prop 1.17 → Prop 1.14 → Prop 1.10 → Theorem 1.1`).
- [research/tao_section24_spec.md](research/tao_section24_spec.md) — Detailed Lean-4 formalization specification for Tao (2019) Sections 2–5, including finite-truncation Chernoff bounds and corrections to three minor preprint details.
- [research/krasikov_lagarias_blueprint.md](research/krasikov_lagarias_blueprint.md) — Dual Lean-4 proof architecture (Engine A discrete-Mellin + Engine B `Nat.strongRecOn` Theorem 2.1), exact `2×` `3^(k-1)` state compression, `TriTree` pure-kernel certificate scheme, and the `γ_k < 1` hard-ceiling barrier proof.
- [research/AUDIT.md](research/AUDIT.md) — Complete stage-by-stage independent soundness, non-interference, cheat-grep, and `#print axioms` audit log.
- [experiments/REPORT.md](experiments/REPORT.md) — Computational exploration, stopping-time sieve tables, certificate generation scripts, exact Route C parameter verification (`experiments/route_c_params.py`), Phase 4 Fourier decay & `m = 1..18` Simons–de Weger scans (§8, `experiments/phase4_explorer.py`), Phase 5 Tao constant verification (§9, `experiments/tao_phase5_verify.py`), and Phase 6 Krasikov–Lagarias `K = 2..16` Perron–Frobenius sweep, exact integer certificate verification, and Lean pure-kernel benchmarks (§10, `experiments/krasikov_lagarias_lp.py`, `experiments/kl_compressed.c`, `experiments/kl_export.c`, `experiments/kl_power.c`, `experiments/bench_kl_lean.py`).

---

## Reproducibility & Verification

Requires Lean 4 (`elan` / `lake`) matching [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.36.0`).

```bash
# Fetch prebuilt Mathlib4 oleans (recommended on fresh clones)
lake exe cache get

# Build the unified 50-file Collatz library (37 top-level + 13 KrasikovCert sub-modules; 0 errors, 0 warnings)
lake build

# Run the standalone soundness & #print axioms verification harness
lake build Collatz.Verify
```
