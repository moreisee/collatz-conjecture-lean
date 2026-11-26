# Independent Soundness & Lean 4 Verification Audit (`AUDIT.md`)

**Auditor**: `verifier`
**Workspace**: `/Users/tony/math`
**Verification File**: `Collatz/Verify.lean`

---

## Audit Log

### 1. `Collatz/Basic.lean` (Stage 1 — Project Setup & Canonical Definitions) — **PASS**

- **Toolchain verified**: Lean `v4.36.0`, Mathlib4 `v4.36.0` (`lakefile.toml`, `lean-toolchain`).
- **Canonical statement audit**:
  - Confirmed by definitional equality (`rfl`, zero axioms) in `Collatz/Verify.lean`:
    - `collatzStep = fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1`
    - `collatzIter = fun k n : ℕ => (collatzStep^[k]) n`
    - `ReachesOne = fun n : ℕ => ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1`
    - `CollatzConjecture = ∀ n : ℕ, 0 < n → ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1`
  - No hidden hypotheses, no weakened quantifiers, no definitional tricks.
- **Syracuse definitions & equivalence audit**:
  - `twoVal`, `stripTwos`, `syracuseVal`, `syracuseStep`, `syracuseIter`, `SyracuseReachesOne`, `SyracuseConjecture`, `syracuseCollatzSteps` are cleanly defined via structural fuel-bounded helpers with `fuel = n` (proven equal to `n.factorization 2` and `n / 2 ^ twoVal n`, and matching `collatzIter`).
  - `collatzConjecture_iff_syracuseConjecture : CollatzConjecture ↔ SyracuseConjecture` verified cleanly.
- **Zero-cheat audit**:
  - `lake build` and `lake build Collatz.Verify` succeeded with 0 errors and 0 warnings.
  - Grep across `Collatz.lean` and `Collatz/Basic.lean` for `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, `native_decide`: **0 hits**.
  - `#print axioms` in `Collatz/Verify.lean`:
    - `collatzStep`, `collatzIter`, `ReachesOne`, `CollatzConjecture`, `SyracuseConjecture`, and all `canonical_*` theorems: **no axioms**.
    - `twoVal_mul_stripTwos`, `stripTwos_eq_div`, `syracuseVal_mul_syracuseStep`, `syracuseStep_eq_div`, `collatzIter_twoVal`, `collatzIter_syracuseStep`, `collatzIter_syracuseCollatzSteps`, `reachesOne_iff_syracuseReachesOne_stripTwos`, `reachesOne_iff_syracuseReachesOne`, `collatzConjecture_iff_syracuseConjecture`: `[propext, Quot.sound]`.
    - `twoVal_eq_factorization`, `syracuseVal_eq_factorization`: `[propext, Classical.choice, Quot.sound]`.

### 2. `Collatz/Core.lean` (Stage 2 — Core Structural Theorems) — **PASS**

- **Non-interference check**: `git diff f635583 -- Collatz/Basic.lean` is empty (`Collatz/Basic.lean` untouched).
- **Statement & mathematical soundness audit**:
  - **Descent reductions**: `collatz_of_drop`, `syracuse_of_drop`, `exists_minimal_counterexample` have exact, unweakened hypotheses and conclusions.
  - **Bounded/periodic dichotomy**: `IsBoundedOrbit`, `IsPeriodic` (properly requiring `0 < p`), `SyracuseBoundedOrbit`, `SyracusePeriodic` are canonical; `eventually_periodic_of_bounded` uses standard finite pigeonhole; `isPeriodic_reachesOne_iff` characterizes `{1, 2, 4}`; `syracusePeriodic_reachesOne_iff` characterizes `{1}`; `collatzConjecture_iff_bounded_and_periodic` and `collatzConjecture_iff_syracuse_bounded_and_unique_cycle` are exact biconditionals.
  - **Compressed Collatz & Terras parity-vector**: `compStep` verified definitionally equal (`rfl`) to `fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2`. Exact equivalence `collatzConjecture_iff_compConjecture`, affine identity `comp_affine`, and mod-`2^k` periodicity (`compOddCount_add_pow_two`, `compConst_add_pow_two`, `compIter_add_pow_two`) verified.
  - **Syracuse affine & cycle equation**: `syracuseExpSum` and `syracuseNum` verified against their `Finset.range` closed forms; `syracuse_affine` and `syracuse_cycle_equation` (`3^k < 2^(syracuseExpSum k n) ∧ n * (2^(syracuseExpSum k n) - 3^k) = syracuseNum k n`, confirming non-truncated `ℕ` subtraction for `k > 0`) verified.
- **Zero-cheat audit**:
  - `lake build` (2150 jobs) and `lake build Collatz.Verify` (2149 jobs) succeeded with 0 errors and 0 warnings.
  - Grep across `Collatz.lean`, `Collatz/Basic.lean`, `Collatz/Core.lean` for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide`: **0 hits**.
  - `#print axioms` across 51 audited defs/theorems in `Collatz/Verify.lean`: **0 violations** — only `{propext, Classical.choice, Quot.sound}` (with 0 axioms on canonical defs).

### 3. `Collatz/CycleBounds.lean` & `Collatz/BoundedCheck.lean` (Stage 3 — Cycle Bounds & Kernel-Verified Range) — **PASS**

- **Non-interference check**: `git diff 2e66b2e -- Collatz/Basic.lean Collatz/Core.lean` is empty (`Basic.lean` and `Core.lean` untouched).
- **`Collatz/CycleBounds.lean` soundness audit**:
  - Cycle rotation invariance (`syracuse_cycle_rot_period`, `syracuseIter_mod_period`, `syracuse_cycle_rot_expSum`), non-divisibility by `3` (`syracuseStep_not_dvd_three`, `syracuse_cycle_not_dvd_three`), and coprimality to `6` (`syracuse_cycle_mod_six`, `syracuse_cycle_coprime_six`) are airtight.
  - `syracuse_cycle_exists_min` extracts a true global cycle minimum `m = syracuseIter j₀ n` (`j₀ < k`) with identical period `k` and exponent sum `syracuseExpSum k m = syracuseExpSum k n`.
  - Exact cycle product equation `syracuse_cycle_prod` and Crandall–Eliahou inequalities `syracuse_cycle_min_le` / strict `syracuse_cycle_min_lt` (`1 < m`) are exact and unweakened.
  - Unconditional small-cycle elimination `no_nontrivial_syracuse_cycle_k1`..`k5`, `no_nontrivial_syracuse_cycle_le_four`, `no_nontrivial_syracuse_cycle_le_five` use kernel `decide` (not `native_decide`) only on the small finite remaining candidates (`m = 5` for `k = 3`; 10 coprime-to-6 values `< 32` for `k = 5`).
- **`Collatz/BoundedCheck.lean` soundness audit**:
  - `compStepFast` proved pointwise equal to `compStep` (`compStepFast_eq`).
  - `reachesBelowFuel_sound` and `reachesOneFuel_sound` cleanly prove soundness of fuel-bounded evaluation.
  - Analytic mod-32 drop lemmas eliminate 28/32 residue classes (`0 mod 2`, `1 mod 4`, `3 mod 16`, `11 mod 32`, `23 mod 32`), leaving `{7, 15, 27, 31} (mod 32)`.
  - Balanced binary-tree checker `checkBlocksAux` / `checkAllBelow` verified without off-by-one errors (`checkAllBelow_sound`).
  - `checkAllBelow_25000 : checkAllBelow 250 25000 = true := rfl` uses pure Lean kernel reduction (zero `native_decide`, zero `Lean.ofReduceBool`), yielding unconditional `reachesOne_le_25000`, `reachesOne_le_10000`, and `syracuse_no_nontrivial_cycle_le_25000`.
- **Zero-cheat audit**:
  - `lake build` (2258 jobs) and `lake build Collatz.Verify` (2257 jobs) succeed with 0 errors and 0 warnings.
  - Grep across all 5 project `.lean` files for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across 83 audited defs/theorems in `Collatz/Verify.lean`: **0 violations** — strictly within `{propext, Classical.choice, Quot.sound}` (0 axioms on canonical defs; zero `Lean.ofReduceBool`).

### 4. `Collatz/Terras.lean` (Stage 4 — Terras's Theorem 1976) — **PASS**

- **Non-interference check**: `git diff 5c5ab59 -- Collatz/Basic.lean Collatz/Core.lean Collatz/CycleBounds.lean Collatz/BoundedCheck.lean` is empty.
- **Statement & mathematical soundness audit**:
  - `compParityVec_bijective`: exact bijection `Fin (2^k) → (Fin k → Bool)` proved by induction on `k` (via oddness of `3^(compOddCount k r)`).
  - `card_compOddCount_eq`: exact binomial distribution `Nat.choose k m`.
  - `sum_sq_sub_choose`, `pow_three_lt_pow_two_of_eight_mul_le`, `card_non_coeff_stopping`: exact Chebyshev bound `k * card_bad ≤ 16 * 2^k` for `k > 0`.
  - `compIter_lt_of_coeff_stopping`, `hasFiniteDrop_of_coeff_stopping`, `terrasThreshold`: sound finite-threshold drop (bad residues safely map to `0` under `ℕ` division by `0` in `Finset.sup`).
  - `terras_exceptional_density_lt`, `terras_exceptional_density_tendsto_zero`, `terras_noFiniteDrop_density_tendsto_zero`, `terras_stopping_time_density_tendsto_one`: stated directly on canonical `collatzIter`, exact `Filter.Tendsto ... Filter.atTop (nhds 0 / nhds 1)`, no weakened quantifiers.
- **Zero-cheat audit**:
  - `lake build` (3340 jobs) and `lake build Collatz.Verify` (3339 jobs) succeed with 0 errors and 0 warnings.
  - Grep across all 6 project `.lean` files for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across 98 audited defs/theorems in `Collatz/Verify.lean`: **0 violations** — strictly within `{propext, Classical.choice, Quot.sound}` (0 axioms on canonical defs; 0 `Lean.ofReduceBool`).

### 5. `Collatz/FareyCycles.lean` & `Collatz/SturmianCycles.lean` (Stage 5 — Farey Cycle Bounds & Zero-Baker Sturmian Exclusion) — **PASS**

- **Non-interference check**: All prior Lean files (`Collatz.lean`, `Basic`, `Core`, `CycleBounds`, `BoundedCheck`, `Terras`) untouched.
- **`Collatz/FareyCycles.lean` soundness audit**:
  - `nat_bernoulli_sub`, `syracuse_cycle_bernoulli_bound`, `syracuseCollatzSteps_eq_expSum_add`, `farey_sandwich_abstract`, and `farey_sandwich_syracuse_cycle` are exact, pure-$\mathbb{N}$ theorems with zero weakened hypotheses.
  - `nontrivial_cycle_length_ge_253` and `no_nontrivial_syracuse_cycle_lt_253` unconditionally prove `k ≥ 253, S ≥ 401, L ≥ 654` on top of kernel-verified `reachesOne_le_25000` (using standard kernel `norm_num`, zero `native_decide`).
  - `farey_971_of_reachesOne_le_99781` cleanly takes `(hver : ∀ x, 0 < x → x < 99781 → ReachesOne x)` as an explicit Lean parameter (never an axiom).
- **`Collatz/SturmianCycles.lean` soundness audit**:
  - `two_pow_sub_three_pow_eq_one`, `sturmian_coprime` (via finite-field unit `g = u₃^x * u₂^y ∈ (ZMod p)ˣ` and geometric-sum collapse), `no_nontrivial_sturmian_cycle` (arbitrary `gcd S k`, zero Baker), and `no_low_amplitude_cycle` (pure-$\mathbb{N}$ cross-multiplied dynamical exclusion) are completely airtight.
- **Zero-cheat audit**:
  - `lake build Collatz.FareyCycles Collatz.SturmianCycles Collatz.Verify` succeeded (0 errors, 0 warnings).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` on all 14 exported theorems: strictly `[propext, Classical.choice, Quot.sound]` (0 custom axioms, 0 `Lean.ofReduceBool`).

### 6. `Collatz/MinimalCounterexample.lean` & `Collatz/SieveCert.lean` (Stage 6 — Minimal Counterexample Obstructions & Binary-Trie Sieve Certificates) — **PASS**

- **Non-interference check**: All prior Lean files untouched.
- **`Collatz/MinimalCounterexample.lean` soundness audit**:
  - `MinimalCounterexample`, `exists_minimalCounterexample`, `no_coalesce`, `no_drop`, `mod_four`, `mod_three_ne_two`, `mod_nine_ne_four`, `mod_nine_cases` (`{0,1,3,6,7}`), and `mod_36_cases` (`{3,7,15,19,27}`) are exact.
  - `compIter_pow_two_sub_one`, `compIter_pow_two_sub_one_gt`, **Infinite-Family Trailing-1 Run-Parity Coalescence Theorem** (`compIter_trailing_ones_coalesce`, `trailing_ones_mod_four`), **Iterated Band Lock-In** (`band_lock_in`, `mod_eight_five_gt_four_mul`), constructive parity-word inverse (`compIter_eq_of_word_eq`), general 3-adic coalescence (`coalesce_of_word_eq`, `no_word_coalesce`), and **Pure Mod-$2^k$ Coalescence Barrier** (`pure_mod_pow_two_coalesce_barrier`) are completely airtight.
- **`Collatz/SieveCert.lean` soundness audit**:
  - `SieveTree.sound`, structural `O(1)` duplicate-freedom `SieveTree.survivingResidues_nodup`, `SieveTree.minimalCounterexample_finset`, and exact CRT bijection `minimalCounterexample_crt_mod_card` (`Fin (2^D * 9) ≃ Fin (2^D) × Fin 9`, `× 5/9`) are completely sound.
  - Pure kernel `rfl` verification (`sieveTreeK{8,12,14}_check` use only `[propext]`, zero `native_decide`, zero `Lean.ofReduceBool`, `maxThreshold = 4 ≤ 5 ≤ n*`) establishes:
    - Depth 8: `16 / 256` (`6.250%`), CRT mod 2304: `80 / 2304` (`3.472%`).
    - Depth 12: `144 / 4096` (`3.516%`), CRT mod 36864: `720 / 36864` (`1.953%`).
    - Depth 14: `436 / 16384` (`2.661%`), CRT mod 147456: `2180 / 147456` (`1.478%`).
- **Zero-cheat audit**:
  - `lake build Collatz.MinimalCounterexample Collatz.SieveCert Collatz.Verify` succeeded (0 errors, 0 warnings).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all 145 audited defs/theorems in `Collatz/Verify.lean`: **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 7. `Collatz/Density.lean`, `Collatz/Barriers.lean` & `Collatz/FastBoundedCheck.lean` (Stage 7 — Korec 1994, Impossibility Barriers & `N = 393,216` / `k ≥ 1636`) — **PASS**

- **Non-interference check**: All prior Lean files (`Basic`, `Core`, `CycleBounds`, `BoundedCheck`, `Terras`) untouched; 0 name collisions across all 12 modules imported jointly in `Collatz/Verify.lean`.
- **`Collatz/Density.lean` soundness audit**:
  - `comp_telescoping_bound`, `card_bad_residues_le`, `card_filter_mod_le`, `bernoulli_nat_aux`, `three_mul_add_one_pow_le`, `exists_pow_gt_mul_pow`, `exists_pow_two_ge_add_one_pow`, and `hasNatDensityOne_iff_tendsto_one` are exact and unweakened.
  - Full **Korec (1994) Power-Law Descent Density-1 Theorem** (`korec_density_one`, `korec_density_tendsto_one`: `∀ p q > 0, 3^q < 4^p →` natural density `1` of `{n | ∃ k, (compIter k n)^q < n^p}`), `korec_four_fifths_tendsto_one`, and `terras_arbitrary_contraction_tendsto_one` (`∀ C > 0`) are proved unconditionally via pure `ℕ` core arithmetic.
- **`Collatz/Barriers.lean` soundness audit**:
  - **Fixed-Horizon Barrier**: `compOddCount_pow_two_sub_one`, `compIter_pow_two_sub_one_eq`, `fixed_horizon_barrier_self`, `fixed_horizon_barrier` are exact.
  - **Periodic Monotone Lyapunov Impossibility**: `exists_mod_congruent_increasing_chain`, `no_periodic_monotone_lyapunov` (arbitrary `[Preorder W]`), and `no_periodic_lyapunov_fn` (`F n (n % M)` into any `[LinearOrder α]`) are exact and unweakened.
  - **`{2, 3}`-Local Rational Cycle Completeness**: `local_rational_cycle_completeness` proves every strictly increasing `A : Fin k → ℕ` (`A 0 = 0`, `A i < S`, `2^S ≠ 3^k`) generates an exact period-`k` rational Syracuse orbit with every element's numerator and denominator coprime to `6` (`ℤ_{(2)}^× ∩ ℤ_{(3)}^×`).
- **`Collatz/FastBoundedCheck.lean` soundness audit**:
  - `advancePow2_sound`, `checkTreeBlock_sound`, `checkPow2Blocks_sound`, `not_minimalCounterexample_of_checkPow2Blocks`, and `reachesOne_lt_of_no_minimalCounterexample` are completely sound with zero off-by-one gaps.
  - Three pure-kernel `rfl` chunks (`check_k14_chunk{0,1,2}`, traversing `sieveTreeK14` + mod-9 guard = `1.478%` density, default `maxRecDepth` and `maxHeartbeats`, zero `native_decide`) prove `reachesOne_le_393216`, `reachesOne_le_100000`, and `syracuse_no_nontrivial_cycle_le_393216`.
  - Unconditional Farey cycle lower bounds: `nontrivial_cycle_length_ge_971` (`k ≥ 971, S ≥ 1539, L ≥ 2510`) and **`nontrivial_cycle_length_ge_1636`** (`k ≥ 1636, S ≥ 2593, L ≥ 4229` via `(1539, 971)/(1054, 665)` at `N = 330750 ≤ 393216`, verified by pure kernel `Nat.blt_eq.mp rfl`) + `no_nontrivial_syracuse_cycle_lt_1636`.
- **Zero-cheat audit**:
  - `lake build` (4482 jobs) and `lake build Collatz.FastBoundedCheck Collatz.Verify` (4491 jobs) succeed with 0 errors and 0 warnings.
  - Grep across `Density.lean`, `Barriers.lean`, `FastBoundedCheck.lean` for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **183** audited defs/theorems in `Collatz/Verify.lean`: **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`, 0 `Lean.ofReduceBool`).

### 8. `Collatz/TwoAdic.lean`, `Collatz/Steiner.lean` & `Collatz/MCycles.lean` (Stage 8 — Bernstein–Lagarias 2-adic Conjugacy, Steiner 1-Cycles & Simons–de Weger `m = 2..6`-Cycles) — **PASS**

- **Non-interference check**: All prior Lean files untouched; 0 name collisions across all 15 modules imported jointly in `Collatz/Verify.lean`.
- **`Collatz/TwoAdic.lean` soundness audit**:
  - Defined directly on Mathlib's genuine `ℤ_[2]` (`PadicInt 2`) with exact compatibility `compStep2_natCast` / `compStep2_iter_natCast`.
  - **Bernstein–Lagarias (1996) 2-adic Conjugacy Theorem**: verified `Phi_dvd_iff`, `norm_Phi_sub`, `isometry_Phi : Isometry Phi`, explicit projective-limit inverse `Psi` (`Phi_Psi`, `Psi_Phi`, `Phi_bijective`), and conjugacy `Phi_compStep2` / `Phi_compStep2_iter`.
  - Verified `three_mul_Phi_one : 3 * Phi 1 = -1`, `reachesOne_iff_twoAdic`, `collatzConjecture_iff_twoAdic`, `compStep2_two_to_one` (exact 2 preimages in `ℤ_[2]`), and `exists_aperiodic_twoAdic_orbit` (via `Psi` of `∑ 2^(k^2)`).
- **`Collatz/Steiner.lean` soundness audit**:
  - Canonical `IsSteinerOneCycle` proved equivalent to compressed-map block form (`isSteinerOneCycle_iff_comp`); `steiner_equations` derives exact Mersenne multiplier identities.
  - Three unconditional zero-Baker infinite families verified: `steiner_coprime`, `twoVal_three_pow_sub_one` + `no_nontrivial_steiner_pow_three` (all `h = 3^c`, incl. pure Mersenne), and `no_steiner_mersenne_prime`.
  - Unconditional zero-orbit Farey bootstrap `steiner_m_ge_971` verified.
  - Conditional `steiner_theorem_of_rhin` + `rhinLogBoundNat_of_real` strictly take `RhinLogBoundNat` as an explicit theorem parameter (defined as `def : Prop`, NEVER an `axiom`).
- **`Collatz/MCycles.lean` soundness audit**:
  - `MCycle m` bridged directly to genuine `syracuseStep` cycles (`MCycle.syracuseIter_block`, `MCycle.syracuseIter_K`), giving unconditional `mCycle_K_ge_253` and `mCycle_K_ge_1636` for every nontrivial `m`-cycle (`1 < C.x 0`).
  - Core unconditional inequalities verified for all `m ≥ 1`: `mCycle_pow_lt` (`3^C.K < 2^C.S`), `mCycle_product_bound`, `mCycle_chain_step`, and universal pure-$\mathbb{N}$ height bound `mCycle_height_bound` (`2^(5^(m-1) * C.K) ≤ (C.x i₀ + 1)^(mCycleHeightExp m)`).
  - Unconditional zero-Rhin Farey bootstraps verified: `twoCycle_K_ge_971`, `threeCycle_K_ge_971`, `fourCycle_K_ge_1636`, `fiveCycle_K_ge_2966`, `sixCycle_K_ge_4961`.
  - Conditional elimination of ALL nontrivial `m`-cycles for **`m ∈ {2, 3, 4, 5, 6}`** (`no_nontrivial_twoCycle_of_rhin` .. `no_nontrivial_sixCycle_of_rhin`) takes ONLY `RhinLogBoundNat` as an explicit theorem parameter (NEVER an `axiom`).
- **Zero-cheat audit**:
  - `lake build` (4698 jobs) and `lake build Collatz.Steiner Collatz.MCycles Collatz.Verify` (4893 jobs) succeed with 0 errors and 0 warnings.
  - Grep across `TwoAdic.lean`, `Steiner.lean`, `MCycles.lean` for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **235** audited defs/theorems in `Collatz/Verify.lean`: **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`, 0 `Lean.ofReduceBool`).

### 9. `Collatz/TagSystem.lean` (Stage 9 — De Mol 2008 3-Symbol 2-Tag System Equivalence) — **PASS**

- **Non-interference check**: Imports only `Collatz.Core`; all prior Lean files untouched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - Canonical 3-symbol 2-tag definitions (`TagSym`, `tagProd : a ↦ bc, b ↦ a, c ↦ aaa`, `tagStep`, `tagRun`, `TagHalts`, `tagHalts_iff_exists_short`).
  - Exact macro-step lemmas `tagRun_even`, `tagRun_odd`, `tagRun_compStep`, `tagRun_compIter_exact` (zero premature halts: `tagRun_intermediate_length_ge_two`).
  - Exact **De Mol (2008) Halting Equivalence**: `reachesOne_iff_tagHalts`, `collatzConjecture_iff_tagHalts : CollatzConjecture ↔ ∀ n > 0, TagHalts (List.replicate n TagSym.a)`, and `tagRun_reaches_singleton_a_of_reachesOne`.
- **Zero-cheat audit**:
  - `lake build Collatz.TagSystem Collatz.Verify` succeeded (0 errors, 0 warnings).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **247** audited defs/theorems in `Collatz/Verify.lean`: **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 10. `Collatz/DeepCycleBound.lean` (Stage 10 — Mod-81 Sieve, `N ≤ 917,504` Pure Kernel `rfl`, & Unconditional `k ≥ 2966`) — **PASS**

- **Non-interference check**: Commit `d516f31` adds only `Collatz/DeepCycleBound.lean` (importing `Collatz.SieveCert`, `Collatz.FastBoundedCheck`, `Collatz.FareyCycles`); zero prior audited files modified; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - Exact mod-`81` inverse-tree obstruction `compIter_six_64q_add_7 : compIter 6 (64 * q + 7) = 81 * q + 10` (`0 < 64*q + 7 < 81*q + 10`) yielding `MinimalCounterexample.mod_81_ne_ten` and exact CRT product `minimalCounterexample_crt_mod81_card` (`× 44/81`).
  - Pure-kernel `rfl` depth-16 binary-trie certificate `sieveTreeK16` (`1363/65536 = 2.080%`, `maxThreshold = 4`), proving `minimalCounterexample_mod_65536` and `minimalCounterexample_mod_5308416` (`59,972 / 5,308,416 = 1.130%`).
  - Sound mod-81-filtered block checker `not_minimalCounterexample_of_checkPow2BlocksMod81` + 7 balanced pure-kernel `rfl` chunks (`check_k16_chunk0`..`6`) proving `reachesOne_lt_917504`, `reachesOne_le_917504`, and `syracuse_no_nontrivial_cycle_le_917504`.
  - Pure-kernel Farey threshold inequalities (`farey_deep_low`, `farey_2301_thresh` at `N = 583,288`, `farey_2966_thresh` at `N = 860,564` via `Nat.blt_eq.mp rfl`) plugged into `farey_sandwich_syracuse_cycle`, yielding unconditional `nontrivial_cycle_length_ge_2301` (`k ≥ 2301, S ≥ 3647, L ≥ 5948`) and **`nontrivial_cycle_length_ge_2966`** (`k ≥ 2966, S ≥ 4701, L ≥ 7667`, `k = 2301*a + 665*b`, `S = 3647*a + 1054*b`, `a, b ≥ 1`) plus `no_nontrivial_syracuse_cycle_lt_2966`.
- **Zero-cheat audit**:
  - `lake build Collatz.DeepCycleBound Collatz.Verify` succeeded (0 errors, 0 warnings).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **266** audited defs/theorems in `Collatz/Verify.lean`: **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`; zero `Lean.ofReduceBool`).

### 11. `Collatz/CounterexampleMaps.lean` (Stage 11 — Integer Cycles & `3n - 1` Sign-Sensitivity Meta-Barrier) — **PASS**

- **Non-interference check**: Imports only `Collatz.Core` and `Collatz.Terras`; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - Integer compressed extension `compStepZ` (exact even division in both branches, zero `ediv`/`tdiv` sign ambiguity), `compStepZ_natCast`, `compIterZ_natCast`, and generic `iterate_mod_period`.
  - Five pairwise-disjoint integer cycles `{0}`, `{1, 2}`, `{-1}`, `{-5, -7, -10}`, and the 11-step cycle at `-17` (`7` odd steps, `2^11 - 3^7 = -139`): `integer_five_cycles_pairwise_disjoint` and `compIterZ_{zero,neg_one,neg_five,neg_seventeen}_ne_one`.
  - Exact sign duality `compStepZ_neg_natCast` / `compIterZ_neg_natCast` between `compStepZ` on `ℤ` and `compStepMinus` on `ℕ`, explicit positive nontrivial cycles at `5` and `17`, and unconditional disproofs **`collatzMinus_disproved`** and **`collatzMinusStep_disproved`**.
  - Subtraction-free affine law `compMinus_affine : 2^k * compIterMinus k n + compMinusConst k n = 3^(compMinusOddCount k n) * n`, mod-`2^k` linearity `compIterMinus_mod_law`, exact Terras bijection **`compMinusParityVec_bijective`**, exact distribution transfer `card_filter_compMinusOddCount_eq` / `card_compMinusOddCount_eq`, identical `(16/k)` coefficient-stopping bound **`card_non_coeff_stopping_minus`**, immediate drop `compIterMinus_lt_of_coeff_stopping`, and bundled **`threeNMinusOne_meta_barrier`**.
- **Zero-cheat audit**:
  - `lake build Collatz.CounterexampleMaps Collatz.Verify` succeeded (0 errors, 0 warnings).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **298** audited defs/theorems in `Collatz/Verify.lean`: **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 12. `Collatz/LogDensity.lean` (Stage 12 — Logarithmic Density, Syracuse Pullback, `L^(1/2)` Contraction & Tao's 3-adic Walk) — **PASS**

- **Non-interference check**: Imports only `Collatz.Density` + Mathlib; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - Canonical harmonic-sum & logarithmic-density definitions (`harmonicSum`, `logWeight`, `HasLogDensityZero`, `HasLogDensityOne`, `harmonicSum_tendsto_atTop`, `harmonicSum_mul_ratio_tendsto_one`, `hasLogDensityOne_iff_compl_zero`).
  - Exact Abel summation identity `logWeight_eq_abel_sum` and comparison theorems `hasLogDensityZero_of_hasNatDensityZero`, `hasLogDensityOne_of_hasNatDensityOne`, lifting Terras (`terras_stopping_time_logDensity_one`) and Korec (`korec_logDensity_one`, `korec_four_fifths_logDensity_one`, `terras_arbitrary_contraction_logDensity_one`).
  - Exact dilation/affine/Collatz/Syracuse pullback invariance: `hasLogDensityZero_image_mul_iff`, `hasLogDensityZero_preimage_mul_iff` (avoiding the false unrestricted converse!), `hasLogDensityZero_affine_preimage`, `hasLogDensityZero_compIter_preimage`, `hasLogDensityZero_collatzIter_preimage`, and **infinite-to-one Syracuse pullback** `hasLogDensityZero_syracuseStep_preimage` / `hasLogDensityZero_syracuseIter_preimage` / `hasLogDensityOne_syracuseIter_preimage` (via arithmetic-progression tail bound for `2^(K+1) ∣ 3*n + 1`).
  - Exact $L^{1/2}$ transfer-operator contraction `rhoHalf = (1 + √3) / (2√2) < 1`, exact identity `compOddCount_Lhalf_moment`, and exponential Terras tail bound `card_non_coeff_stopping_exp_bound` (`≤ rhoHalf^k ≈ 0.965926^k`).
  - Exact finite-time nilpotent mixing of Tao's 3-adic Syracuse walk on `ZMod (3^m)`: `syrWalkMod_realizes_syracuseIter`, exact $3^k$ contraction `syrWalkMod_sub`, pathwise annihilation `syrWalkMod_indep_of_le_length`, exact collapsed `Geom(1/2)` rational Markov operator `syrMarkov m` (`sum_geomWeight`, `syrKernel_add`), exact nilpotent mixing **`syrMarkov_iter_eq_syrMeasure`** (`((syrMarkov m)^[k]) p = syrMeasure m` for all `k ≥ m`), `syrMeasure_stationary`, `syrMeasure_unique`, `syrMeasure_zero_of_three_dvd`, and `syrMeasure_one_eval` (`μ₁ = (0, 1/3, 2/3)`).
- **Zero-cheat audit**:
  - `lake build Collatz.LogDensity Collatz.Verify` succeeded (0 errors, 0 warnings).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **358** audited defs/theorems in `Collatz/Verify.lean` (including all **60** public theorems of `Collatz/LogDensity.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 13. `Collatz/NearSturmianCycles.lean` (Stage 13 — `m`-Spaced Sturmian Unification, `m ≤ 8` Zero-Baker Elimination, Defect Telescoping & 3-Adic Collapse) — **PASS**

- **Non-interference check**: Imports only `Collatz.Steiner` + `Mathlib.Data.ZMod.Basic`; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - Master `m`-spaced Sturmian unification: `mSpacedExp`, `IsMSpacedSturmianCycle`, `isMSpacedSturmianCycle_of_isSteinerOneCycle`, pure composite-`ZMod` identity `mSpaced_zmod_identity`, `mSpaced_dvd_mersenne`, `mSpaced_gcd_dvd_mersenne`, and arbitrary-`gcd(t, k)` periodicity reduction `mSpaced_primitive_reduction`.
  - Unconditional zero-Baker modular Diophantine killers (`two_pow_sub_three_pow_eq_{seven,five}`, `two_pow_sub_three_pow_ne_{seventeen,thirty_one,eighty_five,one_twenty_seven}`) and **`no_mSpaced_cycle_le_eight`** eliminating all `m`-spaced Sturmian positive cycles for `1 ≤ m ≤ 8`.
  - Universal exponential approximation `mSpaced_steiner_ineq`, unconditional zero-orbit Farey bootstrap `exp_approx_ge_971` / **`mSpaced_k_ge_971`**, and explicit-parameter conditional eliminations `no_mSpaced_cycle_of_rhin` (`RhinLogBoundNat`) and `no_large_steiner_of_subexp` / `no_large_mSpaced_cycle_of_subexp` (`SubexpLogBoundNat k₀`, never an axiom).
  - Exact defect telescoping `defect_telescoping_zmod`, `interval_defect_zmod`, and verified `w = 1` boundary counterexample `w1_coprimality_counterexample_8_13` (`7 ∣ gcd(W(counterA8), 2^13 - 3^8)`). *(Docstring comment typo at line 1595 fixed to `[0, 1, 3, 4, 6, 8, 10, 11]` and rebuilt cleanly in `#71`.)*
  - Unconditional 3-adic residue collapse: `syracuse_ring_iter_eq`, `syracuse_mod_three_pow_eq`, `syracuse_nat_step_zmod`, `bounded_halving_three_pow_card_le` ($\le B^r$), `no_consec_ones_mod_nine` / **`sturmian_slope_mod_nine_avoid_neg_one`** ($\{1, 2, 4\} \bmod 9$, avoiding $8 \equiv -1 \pmod 9$), `sturmian_prefix_card_le`, and **`mSpaced_sturmian_three_pow_card_le`** ($\le r + 1$ distinct residues mod $3^r$).
- **Zero-cheat audit**:
  - `lake build Collatz.NearSturmianCycles Collatz.Verify` succeeded (0 errors, 0 warnings).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **387** audited defs/theorems in `Collatz/Verify.lean` (including all **29** public theorems of `Collatz/NearSturmianCycles.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 14. `Collatz/ZeroEstimate.lean` (Stage 14 — Route C Step 1: Bivariate Resultant, Shift-Non-Associate Lemma & Schneider Zero Estimate on `𝔾_a × 𝔾_m`) — **PASS**

- **Non-interference check**: Imports only Mathlib; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - Bivariate polynomial bi-degree (`degX`, `degY`, exact additivity `degX_mul`) and Sylvester resultant (`bivarResultant` wrapping `Polynomial.resultant`): common-root vanishing `bivarResultant_eval_eq_zero`, Gauss's-lemma coprime non-vanishing `bivarResultant_ne_zero_of_isCoprime_fractionRing` / `bivarResultant_ne_zero_of_irreducible_not_dvd`, and bi-degree Bézout bound `natDegree_bivarResultant_le : natDegree (Res_Y(F, G)) ≤ degX F * degY G + degY F * degX G`.
  - Bivariate shift automorphisms (`shiftX`, `bivarShift`, `bivarShiftEquiv`), characteristic-0 periodicity obstruction `natDegree_eq_zero_of_shiftX_eq`, and Shift-Non-Associate Lemma (`not_associated_bivarShift`, `not_associated_bivarShift_inv`).
  - Grid injectivity (`gridX_injective`, `gridY_injective`), full UFD zero estimate **`schneider_zero_estimate`**, and full-rank submatrix extraction **`schneider_exists_nonzero_int_det_pair`**, **`schneider_exists_nonzero_int_det`**, and **`schneider_exists_real_det_ge_one`** (`1 ≤ |(Matrix.det A_sub : ℝ)|`).
- **Zero-cheat audit**:
  - `lake build Collatz.ZeroEstimate Collatz.Verify` succeeded (0 errors, 0 warnings).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **443** audited defs/theorems in `Collatz/Verify.lean` (including all **56** public theorems of `Collatz/ZeroEstimate.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 15. `Collatz/Log23CF.lean` (Stage 15 — Route C Step 3: 50-Digit `log 2`/`log 3` Bounds & 2-Step CF Push to `3.47 × 10^24`) — **PASS**

- **Non-interference check**: Commit `00cdb5f` adds only `Collatz/Log23CF.lean`; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - Exact `atanh` Taylor-series bounds (`atanhPoly_lt_log_div`, `log_div_lt_atanhPoly_add_tail` via `strictMonoOn_of_deriv_pos` with `deriv = 2 * t^(2N) / (1 - t^2)`), pure-`ℕ` `10^55`-scale fixed-point summation certifying exact `10^{-50}` brackets `log2_gt_lo`, `log2_lt_hi`, `log3_gt_lo`, `log3_lt_hi`.
  - Real-log unimodular Farey-sandwich engine (`real_farey_sandwich_step`, `real_farey_push_of_nat_certs`) and 2-step certified CF push (`971 → 16,266 → 3,473,229,337,418,774,934,657,366`): `cf_push_to_3e24_of_pow_div30`, `cf_push_to_3e24_of_nat_div30`, `cf_push_to_3e24_of_pow_div100`, `subexp_nat_of_lt_3e24`, plus `gcd`-reduction bridge `real_rpow_div30_of_coprime_tail`.
  - Unconditional **`3.47 × 10^24`** cycle lower bounds: **`steiner_m_ge_3e24`**, **`mSpaced_k_ge_3e24`**, and **`twoCycle_K_ge_3e24` .. `sixCycle_K_ge_3e24`**, plus direct Route C elimination bridges `steiner_theorem_of_real_tail`, `no_mSpaced_cycle_of_real_tail`, `no_nontrivial_{two..six}Cycle_of_real_tail`.
- **Zero-cheat audit**:
  - `lake build Collatz.Log23CF Collatz.Verify` succeeded (0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits** (all integer certificates checked via pure kernel `Nat.le_of_ble_eq_true rfl` and `decide`).
  - `#print axioms` across all **49** public theorems of `Collatz/Log23CF.lean`: **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 16. `Collatz/RealInterpDet.lean` (Stage 16 — Route C Step 2: Real-Variable Hadamard, Chebyshev–Vandermonde, Newton–Rolle & Schneider Determinant Bounds) — **PASS**

- **Non-interference check**: Imports only Mathlib; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - Hadamard determinant inequality (`abs_det_le_prod_col_norm`, `abs_det_le_prod_row_norm`, `abs_det_le_of_entry_bound`, `abs_det_le_of_col_entry_bound`) via Gram–Schmidt orthonormalization.
  - Chebyshev–Vandermonde upper bound (`abs_det_vandermonde_chebyshev_bound`: `|(vandermonde t).det| ≤ (X/4)^(M*(M-1)/2) * 2^(M-1) * √M^M` for `|t_i| ≤ X/2`).
  - Exact Newton divided-difference factorization (`det_eval_eq_vandermonde_mul_divDiff`) and 1D real Rolle MVT (`exists_iteratedDeriv_eq_zero_of_strictMono_zeros`, `exists_divDiff_eq_iteratedDeriv_div_factorial`).
  - Leibniz derivative bound (`abs_iteratedDeriv_pow_mul_exp_div_factorial`), exact column-shift determinant identity (`schneiderRealMatrix_det_eq`), unperturbed centered bound (`schneider_centered_det_bound`), column-telescoping determinant perturbation bound (`abs_det_sub_le_of_col_perturbation`), and combined Schneider bound **`schneider_det_abs_le`** (explicitly including both copies of `exp((X/2) * log 2 * L * choose(K, 2))` = `exp(X * log 2 * L * choose(K, 2))`) plus permutation bridge `abs_det_schneiderRealMatrix_reindex`.
- **Zero-cheat audit**:
  - `lake build Collatz.RealInterpDet Collatz.Verify` succeeded (0 errors, 0 warnings).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **509** audited defs/theorems in `Collatz/Verify.lean` (including all **49** public theorems of `Log23CF.lean` and all **17** public theorems of `RealInterpDet.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 17. `Collatz/LinearFormLog.lean` (Stage 17 — Route C Step 4: Unconditional Effective Linear Forms in `log 2`, `log 3`, Steiner 1977, All `m`-Spaced Sturmian Cycles & Simons–de Weger `2..6`-Cycles) — **PASS**

- **Non-interference check**: Imports `Collatz.Log23CF`, `Collatz.RealInterpDet`, `Collatz.ZeroEstimate` + Mathlib; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - **Asymptotic real-variable Schneider–Rolle–Resultant core** (`linear_form_log2_log3_effective`, `linear_form_log2_log3_coprime_tail`): combines `ZeroEstimate.schneider_exists_real_det_ge_one` (`1 ≤ |det A|`, entry-for-entry match with `RealInterpDet.schneiderRealMatrix`), `RealInterpDet.schneider_det_abs_le` (`|det A| ≤ U₀ + U_pert * Λ` with both `exp((X/2)...)` copies), and the zero-integral single-cutoff bound `prod_rowMax_family1_le` (`K = Nat.log2 k + 1 ≥ 44`, `L = 288K`, `R = 36K`, `S₀ = 20K`, `X = 68K`) proving `U₀ < 1/2` and `U_pert * Λ < 1/2`, contradicting `1 ≤ |det A|`.
  - **All-`k` unconditional Baker-type linear forms** (no coprimality, zero external hypotheses):
    - `linear_form_log2_log3_unconditional` (`971 ≤ k`, `3^k < 2^S` → `2^(-(k:ℝ)/30) ≤ S * Real.log 2 - k * Real.log 3`),
    - **`linear_form_log2_log3_baker_unconditional`** (ALL `1 ≤ k`, `3^k < 2^S` → `Real.exp (-60000 * (Nat.log2 k + 1)^4) ≤ S * Real.log 2 - k * Real.log 3`),
    - `subexpLogBoundNat_proved : SubexpLogBoundNat 971`, `subexp_nat_div29_unconditional`.
  - **100% Unconditional Landmark Collatz Cycle Theorems** (ZERO `RhinLogBoundNat`, ZERO external parameters):
    - **`steiner_theorem_unconditional`** (Steiner 1977: `IsSteinerOneCycle n₀ m ℓ → n₀ = 1 ∧ m = 1 ∧ ℓ = 1`),
    - **`no_mSpaced_sturmian_cycle_unconditional`** (ALL `m ≥ 1`: `IsMSpacedSturmianCycle n₀ k b m t d → False`),
    - **`no_nontrivial_twoCycle_unconditional` .. `no_nontrivial_sixCycle_unconditional`** & **`no_nontrivial_mCycle_le_six_unconditional`** (Simons 2005 / Simons–de Weger 2005 for all `2 ≤ m ≤ 6`).
- **Zero-cheat audit**:
  - `lake build Collatz.LinearFormLog Collatz.Verify` succeeded (0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **523** audited defs/theorems in `Collatz/Verify.lean` (including all **14** public theorems of `Collatz/LinearFormLog.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 18. `Collatz/MCycleFiniteness.lean` (Stage 18 — Unconditional Effective Finiteness of All Simons–de Weger `m`-Cycles for Every `m ≥ 1`) — **PASS**

- **Non-interference check**: Imports only `Collatz.LinearFormLog` + Mathlib; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - Explicit computable bounds `mCycleMaxK m` and `mCycleMaxX m`.
  - Unconditional effective bounds combining `mCycle_product_bound`, `mCycle_height_bound`, and `linear_form_log2_log3_baker_unconditional`: `mCycle_K_le_maxK`, `mCycle_S_lt_two_mul_K` (proving `3 ≤ C.x i` for all `i` on nontrivial cycles via rotation propagation), `mCycle_x_le_maxX` (pure-`ℕ` Bernoulli bound on `xmin` + chaining via `mCycle_chain_step`), and bundled **`mCycle_K_effective_bound`** (`C.K ≤ mCycleMaxK m ∧ C.S ≤ 2 * mCycleMaxK m ∧ ∀ i, C.x i ≤ mCycleMaxX m`).
  - Unconditional finiteness for EVERY `m : ℕ`: **`nontrivial_mCycle_set_finite`**, **`mCycle_set_finite`**, and **`nontrivial_mCycle_tuples_finite`** (Brox 2000 / Simons–de Weger 2005 general effective finiteness theorem).
- **Zero-cheat audit**:
  - `lake build Collatz.MCycleFiniteness Collatz.Verify` succeeded (0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **532** audited defs/theorems in `Collatz/Verify.lean` (including all **9** public defs/theorems of `Collatz/MCycleFiniteness.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 19. Final Unified Repository Integration (`Collatz.lean`, `README.md`, Commit `edd9585`) — **PASS**

- **Root import audit (`Collatz.lean`)**:
  - `Collatz.lean` cleanly `public import`s all **25** library modules under `Collatz/` (`Basic`, `Core`, `CycleBounds`, `BoundedCheck`, `Terras`, `FareyCycles`, `SturmianCycles`, `MinimalCounterexample`, `SieveCert`, `Density`, `Barriers`, `FastBoundedCheck`, `TwoAdic`, `Steiner`, `MCycles`, `TagSystem`, `DeepCycleBound`, `CounterexampleMaps`, `LogDensity`, `NearSturmianCycles`, `ZeroEstimate`, `Log23CF`, `RealInterpDet`, `LinearFormLog`, `MCycleFiniteness`), with `Collatz/Verify.lean` cleanly kept standalone as the independent soundness harness (**26** files total in `Collatz/`, **27** `.lean` files including `Collatz.lean`).
- **Epistemic & documentation audit (`README.md`)**:
  - Explicitly states at the top that the full `CollatzConjecture` remains open and is **not** proved here.
  - Accurately inventories all 25 library modules, `Collatz/Verify.lean`, `research/` reports, `experiments/` scripts/certificates, and exact reproducibility commands (`lake build`, `lake build Collatz.Verify`).
  - *Minor non-blocking prose note*: `README.md:57` mentions `mod_81_ne_ten` under `MinimalCounterexample.lean`, whereas `MinimalCounterexample.mod_81_ne_ten` is defined in `Collatz/DeepCycleBound.lean` (`MinimalCounterexample.lean` covers mod-9 and mod-36). Does not affect any theorem or build.
- **Full unified zero-cheat & axiom audit**:
  - `lake build`: **Build completed successfully (5574 jobs)** — 0 errors, 0 warnings, 0 name collisions.
  - `lake build Collatz Collatz.Verify`: **Build completed successfully (5576 jobs)** — 0 errors, 0 warnings, 0 name collisions.
  - Repo-wide cheat grep across `Collatz.lean` and all 26 `Collatz/*.lean` files for `sorry|admit|\baxiom\b|\bunsafe\b|implemented_by|@\[extern|\bextern\b|\bpartial\b|native_decide|ofReduceBool|ofReduceNat`: **0 code hits** (only 1 docstring comment at `Collatz/Verify.lean:35`).
  - Programmatic `#print axioms` check on `lake env lean Collatz/Verify.lean` across all **532** audited definitions & theorems: **`Checked 532 lines. Violations: []`** — 100% strictly within `{propext, Classical.choice, Quot.sound}` (0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 custom axioms).

### 20. `Collatz/TaoReduction.lean` (Phase 4 — Tao Cutoff Reduction, Exact Factor-2 Syracuse Reduction & 3-Adic Pushforward) — **PASS**

- **Non-interference check**: Commit `ee191fb` adds only `Collatz/TaoReduction.lean` (imports `Collatz.LogDensity` + Mathlib only; 0 prior library files touched; 0 name collisions in `Collatz.Verify`).
- **Soundness audit**:
  - **Upper logarithmic density & Tao's master cutoff reduction**: `logRatio` bounded in `[0, 1]`, `upperLogDensity` bounded in `[0, 1]`, monotone, finitely subadditive (`upperLogDensity_or_le`, `upperLogDensity_union_le`), exact zero characterization (`upperLogDensity_eq_zero_iff`), vanishing on bounded/finite sets, and exact **`tao_reduction_to_constant_cutoff`** / **`tao_reduction_to_collatzMin_cutoff`** (exact `HasLogDensityOne {n | ∃ k, (collatzIter k n : ℝ) < f n}` for EVERY diverging `f : ℕ → ℝ`).
  - **Exact odd/Syracuse reduction**: `forall_collatzIter_ge_iff_syracuseIter` (`∀ k, M ≤ collatzIter k n ↔ ∀ j, M ≤ syracuseIter j (stripTwos n)` for all `1 ≤ n`), exact finite-`N` fiberwise decomposition `logWeight_eq_sum_pow_two_odd`, pointwise bound `logWeight_collatz_ge_le_two_mul_syracuse`, `upperLogDensity_collatz_le_syracuse`, **exact factor-`2` equality `upperLogDensity_collatz_eq_two_mul_syracuse`**, and combined **`tao_reduction_to_syracuse_cutoff`**.
  - **Exact logarithmic equidistribution & finite-horizon pushforward to `syrMeasure m`**: `logDensity_mod_eq` (`1 / q` for every `0 < q, r < q`), `logDensity_odd` (`1 / 2`), exact `2`-adic cylinder theorem `exists_unique_mod_of_syracuseVals` & `logDensity_syracuseVals` (`(1 / 2) * 2^(-as.sum)`), Euler periodicity `inv2ModThreePow_pow_syrPeriod`, exact finite-truncation kernel factorization `sum_bounded_tuples_eq_syrKernel`, and exact limiting residue distributions **`syracuseIter_mod_three_pow_logDensity`** (`→ (1 / 2) * syrMeasure m r`) and **`syracuseIter_mod_three_pow_cond_logDensity`** (`→ syrMeasure m r`) for every `1 ≤ m ≤ k` and `r : ZMod (3^m)`.
- **Zero-cheat audit**:
  - `lake build Collatz.TaoReduction Collatz.Verify` succeeded (0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **576** audited defs/theorems in `Collatz/Verify.lean` (including all **44** public defs/theorems of `Collatz/TaoReduction.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 21. `Collatz/DeepMCycles.lean` (Phase 4 — Full Two-Sided Effective Baker-Type Linear Form & Unconditional `m ≤ 15` Cycles) — **PASS**

- **Non-interference check**: Imports only `DeepCycleBound`, `LinearFormLog`, `MCycleFiniteness`, `RealInterpDet`, `ZeroEstimate` + Mathlib; 0 existing files modified; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - **Full two-sided unconditional effective Baker-type linear form**: reverse-side real-variable Schneider–Rolle–Resultant determinant bound `schneider_det_abs_le_rev` for `2^S < 3^k` (via `abs_exp_sub_one_le_two_mul` and column-telescoping `abs_det_sub_le_of_col_perturbation`), `linear_form_log2_log3_rev_effective` (`2^43 ≤ k`, coprime), 2-step reverse CF push `cf_rev_gap_gt_inv_two_pow_25_of_lt_16266` & `cf_rev_push_to_3e24_of_pow_div30` to `3.47 × 10^24`, `linear_form_log2_log3_rev_unconditional` (`971 ≤ k`), `linear_form_log2_log3_rev_baker_unconditional` (`1 ≤ k`), combined **`linear_form_log2_log3_two_sided`** (`∀ k S ≥ 1, exp(-60000 * (Nat.log2 k + 1)^4) ≤ |S * log 2 - k * log 3|`), `linear_form_log2_log3_two_sided_max`, `linear_form_log2_log3_two_sided_div30`, and **`abs_two_pow_sub_three_pow_lower_bound`** (`min (2^S) (3^k) * exp(-60000 * (Nat.log2 k + 1)^4) ≤ |2^S - 3^k|`).
  - **Sharp real-log Simons–de Weger elimination for ALL `1 ≤ m ≤ 15`**: exact real-logarithm chaining inequality **`mCycle_sharp_real_log_height`** (`C.K * (log 3 - log 2) ≤ ((log 3 / log 2)^m - 1) * log (C.x i₀ + 1)`), universal bounds `mCycle_K_ge_2966` & `mCycle_min_ge_917505` from `DeepCycleBound`, sharp gap `mCycle_log_gap_lt_m_div_min`, unified 5-step unimodular Farey push (`2,966 → 14,936 → 47,468 → 190,537 → 10,781,274 → 3.47 × 10^24`) + `linear_form_log2_log3_baker_unconditional` proving **`no_nontrivial_mCycle_le_15_unconditional`** (plus named corollaries `no_nontrivial_sevenCycle_unconditional` .. `no_nontrivial_fifteenCycle_unconditional`) and **`sixteenCycle_K_ge_47468`**.
- **Zero-cheat audit**:
  - `lake build Collatz.TaoReduction Collatz.DeepMCycles Collatz.Verify` succeeded (5577 jobs; 0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **602** audited defs/theorems in `Collatz/Verify.lean` (including all **26** public theorems of `Collatz/DeepMCycles.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 22. `Collatz/TaoFourier.lean` (Phase 4 — 3-Adic DFT, Exact 2-Term Functional Equation & Unconditional Polynomial Fourier Decay) — **PASS**

- **Non-interference check**: Imports only `Collatz.LogDensity` + Mathlib; 0 existing files modified; 0 name collisions in `Collatz.Verify`.
- **Soundness audit**:
  - **Discrete Fourier analysis on `ZMod (3^m)`**: `e3`, `dft3`, `syrCharFun`, `projThree`, exact character laws (`e3_zero`, `e3_norm`, `e3_add`, `e3_conj`, `e3_three_mul`, `e3_ne_one_of_ne_zero`), orthogonality (`sum_e3_eq`), Fourier inversion (`dft3_inversion`), and Plancherel/Parseval (`dft3_plancherel`).
  - **Exact projection compatibility & 2-term functional equations**: Euler periodicity `two_pow_syrPeriod` / `inv2ModThreePow_pow_syrPeriod_eq_one`, triple weight collapse `syrMeasure_proj_eq`, scale compatibility `syrCharFun_three_mul`, finite geometric Markov recurrence `syrCharFun_functional_eq`, **exact 2-term functional equation `syrCharFun_two_mul`** (`syrCharFun m (2 * ξ) = (1/2) * syrCharFun m ξ + (1/2) * e3 m ξ * syrCharFun m (3 * ξ)` for all `m, ξ`, zero truncation error), and exact 2-step cosine-contraction inequality `syrCharFun_four_mul` / `norm_syrCharFun_four_mul_le`.
  - **Exact `m = 1` spectrum & uniform strict contraction**: `norm_syrCharFun_one` (`‖syrCharFun 1 ξ‖ = 1 / √3`), `syrMaxPrim_one`, exact monotonicity `syrMaxPrim_succ_le` / `syrMaxPrim_antitone`, and uniform strict contraction `norm_syrCharFun_le_inv_sqrt_three` / `norm_syrCharFun_lt_one` (`‖syrCharFun m ξ‖ ≤ 1 / √3 < 1` for all `m ≥ 1, ξ ≠ 0`).
  - **Unconditional quantitative polynomial Fourier decay**: good-angle contraction `norm_syrCharFun_good_angle` (`gamma20 = (1 + cos(π/20))/2 < 1`), exact integer small-angle rigidity `smallAngle_rigidity_step` (`u = 4 * u'` in `ℤ`), pure-rational Chernoff bound `badProb_le` (`(21/20)^(2d) * (10/11)^g`), stopping-tree induction `syrCharFun_tree_bound`, **`syrMaxPrim_block_contraction`** (`syrMaxPrim (10 * m) ≤ gamma20 * syrMaxPrim m + (11/10) * (93/100)^m`), `syrMaxPrim_pow_ten_decay`, **`syrMaxPrim_tendsto_zero`** (`syrMaxPrim m → 0`), and **`syrMaxPrim_poly_decay`** (`∃ C > 0, c > 0, ∀ m ≥ 1, ∀ ξ, ¬ (3 ∣ ξ) → ‖syrCharFun m ξ‖ ≤ C * m^(-c)`).
- **Zero-cheat audit**:
  - `lake build Collatz.TaoFourier Collatz.Verify` succeeded (5581 jobs; 0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **665** audited defs/theorems in `Collatz/Verify.lean` (including all **63** public defs/theorems of `Collatz/TaoFourier.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 23. `Collatz/DeepMCycles.lean` Section 4 (`#105` — Sharp Arc-Partition Order Statistics & Unconditional `1 ≤ m ≤ 18` Cycles) — **PASS**

- **Non-interference check**: All 26 Stage-21 audited theorems in Sections 1–3 preserved verbatim; zero other files modified; 0 name collisions in `Collatz.Verify`.
- **Soundness audit (6 new public theorems, 32 total in `DeepMCycles.lean`)**:
  - **`mCycle_log_gap_lt_sum_inv`**: exact per-element gap `C.S * Real.log 2 - C.K * Real.log 3 < ∑ i : Fin m, 1 / (C.x i : ℝ)` (summing per-block logarithmic inequalities + `nextIdx` bijectivity).
  - **`mCycle_arc_partition_height`**: sharp subset arc-partition height bound `C.K * (Real.log 3 - Real.log 2) ≤ ((S.card - 1) * (β - 1) + (β ^ (m - S.card + 1) - 1)) * Real.log X_cap` for every nonempty `S : Finset (Fin m)` with `∀ i ∈ S, C.x i + 1 ≤ X_cap` (via cyclic rotation, `orderEmbOfFin` arc sorting, `mCycle_arc_height_aux`, and superadditivity `sum_beta_pow_sub_one_le`).
  - **`no_nontrivial_mCycle_le_18_unconditional`**: unified 6-step unimodular Farey bootstrap (`2,966 → 15,601 → 47,468 → 79,335 → 190,537 → 10,781,274 → 3.47 × 10^24`) via `Finset.filter` single-threshold order statistics (`mCycle_small_card_lt`, `mCycle_rat_gap_of_small_card`) + `Log23CF.cf_step_to_3e24` + `linear_form_log2_log3_baker_unconditional` eliminating EVERY nontrivial `m`-cycle for ALL `1 ≤ m ≤ 18` simultaneously (hitting the exact mathematical frontier `M_max = 18` at `N = 917,504`), plus named corollaries **`no_nontrivial_sixteenCycle_unconditional`**, **`no_nontrivial_seventeenCycle_unconditional`**, and **`no_nontrivial_eighteenCycle_unconditional`**.
- **Zero-cheat audit**:
  - `lake build Collatz.DeepMCycles Collatz.Verify` succeeded (5581 jobs; 0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **671** audited defs/theorems in `Collatz/Verify.lean` (including all **32** public theorems of `Collatz/DeepMCycles.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 24. `Collatz/TaoSection2.lean` (Phase 5 — Pure-`ℕ` Affine Form, AP Bounds & Complete Section 2 Reduction `Prop110 → Tao Theorem 1.1`) — **PASS**

- **Non-interference check**: Imports only `Collatz.TaoReduction` + Mathlib; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit (10 public defs + 29 public theorems = 39 items)**:
  - **§4.1 Exact pure-`ℕ` Syracuse affine form & Tao Lemma 2.1**: `syrAffineConst`, `syracuseIter_affine_eq`, `syrAffineConst_lt`, `syrAffineConst_le`, `syrAffineConst_odd`, `syrAffineConst_mod_three_pow`, and **`syracuseVals_eq_iff_affine`** (exact biconditional for odd `n, m` and positive valuation list `as`).
  - **§4.2 Log-odd probabilities & integral-test AP bounds**: `logOddSet`, `logOddSum`, `logOddProb`, `sum_inv_ap_Icc_le`, sharp **`sum_inv_ap_Icc_ge_sharp`** (`- 1 / a`, incorporating `#112` Note 1), `sum_inv_ap_Icc_ge`, `logOddSum_approx_sharp` (`≤ 1 / a`), `logOddSum_approx`, `logOddSum_pos_of_ge_four`, and **`logOddProb_mod_two_pow_tv`** (`≤ 6 * 2^n' / (a * Real.log (b / a))` for `a ≥ 4, b ≥ 2a, n' ≥ 1, 2^n' ≤ a/4`).
  - **§§4.3–4.4 Complete Tao Section 2 reduction (`Prop110Bound → Theorem 1.7 → Theorem 1.1`)**: `taoAlpha = 1001/1000`, `reachesLe`, `firstPassageTime`, `firstPassageLoc`, explicit Lean parameter `Prop110Bound` (never an axiom), `taoGoodBlockProb`, exact `2 * C` one-step recursion **`B_step`**, geometric scale telescoping **`tao_block_tail_of_prop110`**, interval covering **`tao_theorem_1_7_of_prop110`**, and **`tao_2019_of_prop110`** (`Prop110Bound → ∀ f → +∞, HasLogDensityOne {n | ∃ k, (collatzIter k n : ℝ) < f n}` directly on canonical `collatzIter`).
- **Zero-cheat audit**:
  - `lake build Collatz.TaoSection2 Collatz.Verify` succeeded (5583 jobs; 0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **710** audited defs/theorems in `Collatz/Verify.lean` (including all **39** public defs/theorems of `Collatz/TaoSection2.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 25. `Collatz/TaoProp114.lean` (Phase 5 — Tao Section 5 Fine-Scale Mixing `Prop 1.17 → Prop 1.14` & Finite Chernoff Toolkit) — **PASS**

- **Non-interference check**: Commit `b13615d` adds only `Collatz/TaoProp114.lean` and `research/tao_section24_spec.md` (imports only `Collatz.TaoReduction` + `Collatz.TaoFourier` + Mathlib; zero prior files touched; 0 name collisions in `Collatz.Verify`).
- **Soundness audit (9 public defs + 55 public theorems = 64 items)**:
  - **Canonical interfaces & `3`-adic oscillation API**: `Prop117Decay`, `projThreePow`, `avg3`, `osc3`, `Prop114Decay`, exact fiber cardinality `card_projThreePow_fiber`, iterated projection compatibility `syrMeasure_projThreePow_eq`, `syrCharFun_three_pow_mul`, subadditive telescoping `osc3_syrMeasure_telescope`, exact fiber-average DFT `dft3_avg3`, and high-frequency Plancherel bound **`osc3_sq_le_high_freq_dft3`**.
  - **Elementary finite-truncation Chernoff toolkit**: `geomTupleWeight`, `tupleSliceSum`, `sum_geom_fin_le`, `geomTrunc_mgf_le`, pure-rational tilt `geomTrunc_upper_three_halves` (`≤ (2/3)^L * 3^d`) & `geomTrunc_upper_three_mul` (`≤ (8/9)^d`), two-sided Chernoff **`geomTrunc_two_sided_chernoff`** and marginal slice bound **`geomTrunc_slice_chernoff`** (`≤ 2 (exp(-λ²/(12d)) + exp(-λ/6))`).
  - **Exact finite-truncation bridge & `3`-adic offset separation (Tao Lemma 5.2 & Cor. 5.3)**: `syrPrefixMod`, `syrPrefixMod_eq_syrWalkMod_rev`, `sum_geomTupleWeight_eq_syrMeasure`, `sum_geomTupleWeight_e3_eq_syrCharFun`, pure-`ℕ` `syrIntOffset`, `syrIntOffset_odd`, **`syrIntOffset_injective`** (Lemma 5.2), `syrIntOffset_cast_eq`, **`syrIntOffset_lt_three_pow`** (Cor. 5.3 with `29/10` shift), and `syrPrefixMod_inj_of_good`.
  - **Master fine-scale mixing theorem**: `tao_prop_114_close_regime` (`9 * n ≤ 10 * m`) + strong-induction `10 * m / 9` telescoping → **`tao_prop_114_of_prop117 : Prop117Decay → Prop114Decay`** (all `1 ≤ m ≤ n`, explicit Lean parameter `Prop117Decay`, never an axiom).
- **Zero-cheat audit**:
  - `lake build Collatz.TaoProp114 Collatz.Verify` succeeded (5585 jobs; 0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **774** audited defs/theorems in `Collatz/Verify.lean` (including all **64** public defs/theorems of `Collatz/TaoProp114.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 26. `Collatz/TaoProp117.lean` (Phase 5 — Unconditional Tao Proposition 1.17 Super-Polynomial Fourier Decay & Discharged Proposition 1.14) — **PASS**

- **Non-interference check**: Imports only `Collatz.TaoFourier` + Mathlib; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit (14 public defs + 72 public theorems = 86 items)**:
  - **Elementary binomial anti-concentration & tail bounds**: `binomProb`, `binomProb_half_ge` (`≥ 1/2`), unimodality `binomProb_antitone_right`, zero-Stirling central peak **`binomProb_central_sq_le`** (`≤ 1 / (3t + 1)`) → `binomProb_central_le_inv_sqrt`, spaced anti-concentration **`sum_binomProb_spaced_le`** (`≤ 2B/√(t+1) + 2B/W`), exact 1-step Pascal shift `sum_binomProb_succ`, Vandermonde convolution `sum_binomProb_add`, `sum_binomProb_tail_eq_badProb`, and 9th-power Chernoff `badProb_pow_nine_le`.
  - **2-step walk & exact martingale identity**: `freqDrop`, `valDrop`, `isWhiteDrop`, 1D binomial unrolling `valDrop_le_binom_sum`, `Fin P → Fin 3` walk unrolling **`valDrop_le_walk_sum`**, exact martingale identity **`sum_pathWeight_mul_martingaleWeight`** (`E[gamma20^(-N_white) * pathCost] = 1`), **`sum_pathCost_le_gamma_pow_add`**, and Vandermonde marginal `sum_binom_pathWeight_totalDrop`.
  - **Exact integer black-run geometry**: `exists_pow_four_mul_not_dvd`, `black_width_bound` (`5d < 4m`), `exit_white_of_drop_le`, deterministic rigidity `black_run_rigidity` (`4^(W-1) ∣ u`), same-witness thickness `deepBlack_same_witness_gap`, distinct-witness vertical separation `deepBlack_diff_witness_sep`, and interval density `deepBlack_interval_card_le`.
  - **Three-case weighted-max contraction & unconditional `tao_prop_117`**: `syrWeightedMax`, `case1_white_contraction`, `case2_small_black_contraction`, `exists_case3_large_black_threshold`, yielding **`tao_prop_117 : Prop117Decay`** (100% unconditional, zero `MeasureTheory`, zero Stirling/`Real.log`/`Real.exp`), which immediately discharges `TaoProp114.tao_prop_114_of_prop117` to give **100% unconditional Tao (2019) Proposition 1.14 (`Prop114Decay`)**!
- **Zero-cheat audit**:
  - `lake build Collatz.TaoProp117 Collatz.Verify` succeeded (5587 jobs; 0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **860** audited defs/theorems in `Collatz/Verify.lean` (including all **86** public defs/theorems of `Collatz/TaoProp117.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 27. `Collatz/TaoProp108.lean` (Phase 5 — Tao Section 3 Prop 1.8, Good-Tube Chernoff & Section 4 First-Passage Bounds) — **PASS**

- **Non-interference check**: Imports only `Collatz.TaoProp114` + `Collatz.TaoSection2` + Mathlib; zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit (2 public defs + 16 public theorems = 18 items)**:
  - **Tao Section 3 (Proposition 1.8)**: `geomTruncProb`, exact finite-truncation TV bound **`syracuseVals_tv_le_of_mod_two_pow_tv`** (`≤ 2 * D + 2 * (8/9)^n + n * (1/2)^P` for any odd-supported weight `w` on a `Finset ℕ`, `n ≥ 1, n' ≥ 3n, P ≥ n'`, any `Q`), and instantiation **`logOddProb_syracuseVals_tv`** via `TaoSection2.logOddProb_mod_two_pow_tv`.
  - **Good-tube event & Chernoff tail**: `goodTube`, `syracuseVals_{take,drop,add}`, `goodTube_prefix`, and uniform **`logOddProb_not_goodTube`** (`≤ C * (Real.log x)^(-1/5)` for all `x ≥ exp(10^20)`, `y ∈ [x^taoAlpha, x^(taoAlpha^2)]`, `n' ≤ ⌊log x / (10 log 2)⌋₊`).
  - **Section 4 first-passage failure, boundary strip & mid-window equivalences**: `syracuseIter_n0_le_of_goodTube`, **`tao_prop_110_fail`** (first two clauses of `Prop110Bound`), **`logOddProb_firstPassageTime_not_mem_Iy`** (incorporating `#107` Fix 3), `mem_Iy_bounds`, **`goodTube_firstPassage_implies_mid_window`**, and **`mid_window_goodTube_implies_firstPassage`** (incorporating `#112` Note 3 verbatim).
- **Zero-cheat audit**:
  - `lake build Collatz.TaoProp108 Collatz.Verify` succeeded (5589 jobs; 0 errors, 0 warnings, 0 `set_option` overrides).
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - `#print axioms` across all **878** audited defs/theorems in `Collatz/Verify.lean` (including all **18** public defs/theorems of `Collatz/TaoProp108.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 28. `Collatz/TaoLemma42.lean` (Phase 5 — Tao Section 4 Affine Inversion, Corrected Lemma 4.2 & Triple-Sum Approximation) — **PASS**

- **Non-interference check**: Commit `4b92417` adds only `Collatz/TaoLemma42.lean` (importing `Collatz.TaoProp114`, `Collatz.TaoSection2`, and Mathlib); zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit (8 public defs + 27 public theorems = 35 items)**:
  - **Canonical Section 4 parameters & sets**: `taoN0`, `taoM0`, `taoIy`, `taoEPrime`, `taoCn`, `taoZ`, `taoS4Threshold = Real.exp (10^30)`, `taoGoodTuples`, plus quantitative bounds `s4_log_hierarchy`, `taoM0_bounds`, `taoN0_bounds`, `s4_y_log_bounds`, `taoIy_mem_bounds`, `taoIy_card_approx`, `taoEPrime_mem_bounds` — matching `TaoProp108` verbatim.
  - **Exact affine inversion & relative weight approximation**: **`tao_affine_inversion_iff`** (exact unique `N ∈ logOddSet y (y^α)` iff `(M : ZMod (3^k)) = syrWalkMod k as 0`) and **`tao_inversion_weight_approx`** (relative `6 * x^(-1/2)` comparison against `((1/2)^as.sum * 3^k / M) / (((α - 1)/2) * log y)`).
  - **Corrected Tao Lemma 4.2 (`loam`)**: **`tao_lemma_4_2_loam`** (`taoCn x E n X ≤ 3` uniformly for all `x ≥ taoS4Threshold`, `y ∈ [x^α, x^(α^2)]`, `n ∈ taoIy x y`, `E : ℕ → Prop`, `X : ZMod (3^(n - taoM0 x))`, implementing both `#107` Fix 1 and `#112` Note 1 cleanly via CRT + exact `∑ (a+1)/2^(a+1) ≤ 2` + rational `r = 3/2` tilt), yielding uniform `0 ≤ taoZ x E ≤ 3` (`taoZ_nonneg`, `taoZ_le_three`).
  - **Lossless good-tube truncation & `Prop 1.14` oscillation replacement**: `goodTube_entry_lt_syrPeriod`, **`exists_unique_taoGoodTuples`**, exact scale-`m₀` average identity **`sum_taoCn_mul_avg3_eq_taoZ`**, **`tao_zeno_of_prop114`**, and Section 4 Master Triple-Sum Approximation **`tao_triple_sum_approx_of_prop114`** (`|triple_sum - (2 / Real.log (4 / 3)) * taoZ x E| ≤ C * (Real.log x)^(-1/5)`), which already snaps unconditionally into `TaoProp114.tao_prop_114_of_prop117 TaoProp117.tao_prop_117` (confirmed directly in `Collatz/Verify.lean`).
- **Zero-cheat audit**:
  - `lake build Collatz.TaoLemma42 Collatz.Verify` (5593 jobs) and `lake env lean Collatz/TaoLemma42.lean` succeeded with **0 errors, 0 warnings, and 0 `set_option` overrides**.
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat|set_option`: **0 hits**.
  - `#print axioms` across all **913** audited defs/theorems in `Collatz/Verify.lean` (including all **35** public defs/theorems of `Collatz/TaoLemma42.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 29. `Collatz/TaoTheorem11.lean` (Phase 5 Capstone — 100% Unconditional Terence Tao 2019 / 2022 Theorem 1.1) — **PASS**

- **Non-interference check**: Adds only `Collatz/TaoTheorem11.lean` (importing `Collatz.TaoProp117`, `Collatz.TaoProp114`, `Collatz.TaoSection2`, `Collatz.TaoProp108`, `Collatz.TaoLemma42`, and Mathlib); zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Canonical statement audit (fully unfolded, zero custom wrappers)**:
  - Verified directly in `Collatz/Verify.lean` (`CollatzAudit.canonical_tao_2019_theorem_1_1`) that `tao_2019_almost_all_orbits_almost_bounded` is **definitionally identical** (with zero custom definitions left unfolded!) to the raw Lean/Mathlib statement of Terence Tao (2019 / *Forum of Mathematics, Pi* 2022) Theorem 1.1:
    ```lean
    ∀ (f : ℕ → ℝ), Filter.Tendsto f Filter.atTop Filter.atTop →
      Filter.Tendsto
        (fun N : ℕ =>
          (∑ n ∈ (Finset.Icc 1 N).filter
            (fun n => ∃ k : ℕ, (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) < f n),
            (1 : ℝ) / (n : ℝ)) /
          (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1)
    ```
  - No hidden hypotheses, no weakened quantifiers, no `MeasureTheory` black boxes, no definitional tricks.
- **Soundness audit (9 public theorems + `canonical_tao_2019_theorem_1_1` = 10 items)**:
  - **Triple-sum disjointness & Proposition 1.10**: `tao_triple_sum_event_sandwich` establishes exact pairwise disjointness across `(n ∈ taoIy x y, t ∈ taoGoodTuples x (n - taoM0 x), M ∈ taoEPrime x E)` on `logOddSet y (y^taoAlpha)` via `mid_window_goodTube_implies_firstPassage` and `syracuseVals_eq_iff_affine`, sandwiches `P_good ≤ S_tri ≤ E ∘ firstPassageLoc x` via `goodTube_firstPassage_implies_mid_window` + `exists_unique_taoGoodTuples`, combines with `tao_triple_sum_approx_of_prop114`, and cancels the `y`-independent `(2 / Real.log (4 / 3)) * taoZ x E` between `y = x^α` and `y = x^(α^2)` to prove **`tao_prop_110_of_prop114 : Prop114Decay → Prop110Bound`**.
  - **100% Unconditional Capstone Theorems**:
    - **`tao_prop_110_unconditional : Prop110Bound`** (snaps in `tao_prop_114_of_prop117 tao_prop_117`, discharging `TaoSection2.Prop110Bound` unconditionally!).
    - **`tao_theorem_1_7_unconditional`** & **`tao_theorem_1_7_collatz_unconditional`**: quantitative `O((Real.log N₀)^(-1/5))` upper logarithmic density decay for both odd Syracuse orbits and all standard Collatz orbits.
    - **`tao_2019_almost_all_orbits_almost_bounded`**, **`tao_2019_collatzMin_almost_bounded`**, and **`tao_2019_syracuse_almost_bounded`**: full unconditional Tao (2019 / 2022) Theorem 1.1 in `collatzIter`, `collatzMin`, and odd-`syracuseIter` forms (plus clean conditional pipelines `tao_2019_of_prop114` and `tao_2019_of_prop117`).
- **Zero-cheat audit**:
  - `lake build Collatz.TaoTheorem11 Collatz.Verify` (5595 jobs) and `lake env lean Collatz/TaoTheorem11.lean` succeeded with **0 errors, 0 warnings, and 0 `set_option` overrides**.
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat|set_option`: **0 hits**.
  - `#print axioms` across all **923** audited defs/theorems in `Collatz/Verify.lean` (including `CollatzAudit.canonical_tao_2019_theorem_1_1` and all **9** public theorems of `Collatz/TaoTheorem11.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`).

### 30. Unified 34-Module Repository Integration (`Collatz.lean` + `README.md`, commits `7e8ec1b` & `a32db00`) — **PASS**

- **Non-interference check**: Commits `7e8ec1b` and `a32db00` did not touch `Collatz/Verify.lean` or `research/AUDIT.md`.
- **Unified module inventory & `README.md` audit**:
  - Verified programmatically that `Collatz.lean` `public import`s **all 34** library modules in `Collatz/` verbatim (every `.lean` file in `Collatz/` except standalone `Collatz/Verify.lean`), totaling **42,325 LOC**, **215** public definitions/structures/inductives, and **1,022** public theorems/lemmas (plus `1,941`-LOC standalone `Collatz/Verify.lean`).
  - Verified `README.md` preserves the explicit top epistemic banner stating that full `CollatzConjecture` remains open and is NOT proved, accurately states the scope of `set_option` (0 `maxHeartbeats`/`maxRecDepth`/linter overrides; 0 `set_option` of any kind in Phase 4–5; only local `exponentiation.threshold` for `norm_num` in 6 earlier Phase 1–3 cycle modules), and matches every cited Lean declaration name verbatim (0 mismatched identifiers).
- **Repository-wide build, zero-cheat & `#print axioms` audit**:
  - `lake build` (5,596 jobs) and `lake build Collatz Collatz.Verify` (5,598 jobs) succeeded with **0 errors, 0 warnings, and 0 name collisions**.
  - Comment-stripped code-only cheat grep across all **35** library `.lean` files (`Collatz.lean` + all 34 modules in `Collatz/`) for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - Programmatic `#print axioms` across all **923** audited definitions and theorems in `Collatz/Verify.lean` (including `CollatzAudit.canonical_CollatzConjecture` with 0 axioms and `CollatzAudit.canonical_tao_2019_theorem_1_1` with `[propext, Classical.choice, Quot.sound]`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`, 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 custom axioms).

### 31. `Collatz/StoppingTimeEquality.lean` (Phase 6 — Effective Baker–Schneider Stopping-Time Equality & Tao 2019 Corollaries) — **PASS**

- **Non-interference check**: Adds only `Collatz/StoppingTimeEquality.lean` (importing `Collatz.DeepMCycles`, `Collatz.Terras`, `Collatz.TaoTheorem11`, and Mathlib); zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit (4 public defs + 33 public theorems = 37 items)**:
  - **Exact stopping times & algebraic criterion**: `HasFiniteStoppingTime`, `HasFiniteCoeffStoppingTime`, `stoppingTime`, `coeffStoppingTime`, always-valid one-sided inequality **`coeffStoppingTime_le_stoppingTime`**, exact algebraic biconditional **`stoppingTime_eq_coeffStoppingTime_iff`** (`compConst k n < n * (2^k - 3^m)`), `stoppingTime_eq_one_of_even`, and uniform bound `compConst_lt_three_pow_mul_two_pow` (`compConst k n < 3^m * 2^k`).
  - **Unconditional effective Baker–Schneider stopping-time equality**: `two_pow_sub_three_pow_ge_baker`, `two_pow_sub_three_pow_ge_div30`, `stoppingTime_eq_of_compConst_lt_baker`, `stoppingTime_eq_of_two_pow_le_mul_baker`, **`stoppingTime_eq_of_log_ge_baker`** (`k * Real.log 2 + 60000 * (Nat.log2 k + 1)^4 ≤ Real.log n ⇒ σ(n) = σ_c(n)`), `stoppingTime_eq_of_compConst_lt_div30`, and **`stoppingTime_eq_of_log_ge_div30`** (`m ≥ 971 ∧ (k + m / 30) * Real.log 2 ≤ Real.log n ⇒ σ(n) = σ_c(n)`).
  - **Pure-kernel `rfl` verification (zero `native_decide`, zero `set_option`)**: dynamic depth-16 prefix tree `check_coeffStop_le_16_rfl` proving the infinite-family theorem **`stoppingTime_eq_of_coeffStoppingTime_le_16`** (`σ(n) = σ_c(n)` for ALL `n ≥ 2` to infinity with `σ_c(n) ≤ 16`, covering `63,422 / 65,536 = 96.774%` of all integers!), plus 10 range-filtered chunks (`check_stopEq_chunk0..9`) proving **`stoppingTime_eq_coeffStoppingTime_le_100000`** for ALL `2 ≤ n ≤ 100,000`.
  - **Tao (2019) Theorem 1.1 corollaries**: `tendsto_logWeight_and_of_hasLogDensityOne`, **`tao_2019_ap_logDensity`** (exact density `1/q` in every AP `n % q = r`), **`tao_2019_ap_relLogDensityOne`** (relative logarithmic density `1` inside every AP), **`tao_2019_iterated_log_descent`** (`Real.log^[m] n`), `tao_2019_log_descent`, `tao_2019_log_log_descent`, and **`tao_2019_any_power_descent`** (`n ^ ε` for every `ε > 0`).
- **Zero-cheat audit**:
  - `lake build Collatz.StoppingTimeEquality Collatz.Verify` (5,597 jobs) and `lake env lean Collatz/StoppingTimeEquality.lean` succeeded with **0 errors, 0 warnings, and 0 `set_option` overrides**.
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat|set_option`: **0 hits**.
  - `#print axioms` across all **960** audited defs/theorems in `Collatz/Verify.lean` (including all **37** public defs/theorems of `Collatz/StoppingTimeEquality.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`; zero `Lean.ofReduceBool`).

### 32. `Collatz/KrasikovLagarias.lean` (Phase 6 — Dual Krasikov–Lagarias Engines A & B, `TriTree`/`wTree` Verifier & `γ < 1` Barrier) — **PASS**

- **Non-interference check**: Commit `6162c5b` adds only `Collatz/KrasikovLagarias.lean` (5,848 LOC; importing `Collatz.Basic`, `Collatz.Core`, and Mathlib); zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Soundness audit (36 public defs/types + 106 public theorems = 142 items)**:
  - **Canonical `ReachesOne` counting & exact bijections (§§1–5)**: `reachesOneCount`, `reachesOneModCount`, `reachesOneEvenModCount`, `reachesOneOddModCount`, zero-error `mod 3^k` bijections (`reachesOneEvenModCount_eq_mod3Pow`, `sum_reachesOneOddModCount_fiber_eq_mod3Pow`, `reachesOneModCount_fiber_exact_mod3Pow`), prefix-free inverse-word injection (`reachesOneModCount_ge_sum_prefixFree`, `krasikov_positive_branch_growth`), general discrete-Mellin engine (`krasikov_discrete_mellin_growth`), and unconditional pure-kernel `rfl` milestones **`reachesOneCount_lower_bound_krasikov_1989`** (`γ = 43/100`) and **`reachesOneCount_lower_bound_mod27`** (`γ = 3/5`).
  - **Compressed `3^(k-1)` `TriTree` Engine A + high-speed `wTree`/`checkSubW` (§6)**: `TriTree`, `TriTree.get`, `TriTree.min3`, `TriTree.checkZipMin3`, `next4`/`r1`/`r3` exact bijections, `KrasikovCert`, `KrasikovCert.checkParams`, `checkIdx`, `checkRange`, `checkSubW`, soundness theorems (`reachesOneCount_lower_bound_of_cert`, **`reachesOneCount_lower_bound_of_cert_wtree`**, plus explicit-constant variants), and built-in `TriTree` pure-kernel `rfl` milestones **`reachesOneCount_lower_bound_tri_k2`** (`γ = 43/100`) and **`reachesOneCount_lower_bound_tri_k3`** (`γ = 61/100`).
  - **Engine B — Direct 15-line `Nat.strongRecOn` Proof of Krasikov–Lagarias 2003 Theorem 2.1 (§7)**: `piStarSet`, `piStar`, `convergentClass`, `phiK`, Hensel lift `two_primitive_root_three_pow`, cycle-freeness `compIter_ne_self_of_reachesOne`, exact local inequalities `phiK_diff_ineq_D1/D2/D3`, **`krasikov_lagarias_thm21`**, **`piStar_lower_bound_of_cert_wtree`**, crisp-constant global corollary **`reachesOneCount_crisp_lower_bound_of_cert_wtree`** (`(c_min / (32 * c_max)) * X^γ ≤ reachesOneCount X`), and `piStar_lower_bound_tri_k3` (`γ = 61/100`).
  - **Hard-Ceiling Barrier Theorem 4.1 (§8)**: `klOpTwo`, `krasikov_lagarias_averaging_ineq`, and **`krasikov_lagarias_no_lambda_two`** proving unconditionally that no finite level `k ≥ 2` has a nonzero nonnegative solution to `c ≤ T_2(c)`.
- **Zero-cheat audit**:
  - `lake build Collatz.KrasikovLagarias Collatz.Verify` (5,599 jobs) and `lake env lean Collatz/KrasikovLagarias.lean` succeeded with **0 errors, 0 warnings, and 0 `set_option` overrides**.
  - Grep for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat|set_option`: **0 hits**.
  - `#print axioms` across all **1,102** audited defs/theorems in `Collatz/Verify.lean` (including all **142** public declarations of `Collatz/KrasikovLagarias.lean`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`; zero `Lean.ofReduceBool`).

### 33. `Collatz/KrasikovCert.lean` & `Collatz/KrasikovCert/*` (Phase 6 Capstone — Pure-Kernel New World Record `γ = 213/250 = 0.852`) — **PASS**

- **Non-interference check**: Adds only `Collatz/KrasikovCert.lean` and the 13 sub-modules under `Collatz/KrasikovCert/` (`Tree0..2.lean`, `Data.lean`, `Slice0..8.lean`; 14 files, 3,282 LOC total); zero prior files touched; 0 name collisions in `Collatz.Verify`.
- **Canonical statement audit (fully unfolded, zero custom wrappers)**:
  - Verified directly in `Collatz/Verify.lean` (`CollatzAudit.canonical_reachesOne_world_record_0852`) that `reachesOneCount_lower_bound_0852` is **definitionally identical** directly to the raw Lean/Mathlib statement:
    ```lean
    ∃ c : ℝ, 0 < c ∧
      ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤
          (((Finset.Icc 1 X).filter
            (fun n => ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1)).card : ℝ)
    ```
  - Beats the 23-year Krasikov–Lagarias (2003) world record (`γ = 0.84`) by `+0.012` across all `177,147` compressed residue classes modulo `3^12 = 531,441` (`λ = 287/159`, `p_a/q_a = 84/53`, `W = (30692, 78259, 141260 / 100000)`, `c ∈ [4000, 582404]`, `min_slack = +134,432`).
- **Soundness audit (21 audited items across `Data.lean`, `Slice0..8.lean`, `KrasikovCert.lean` + `canonical_reachesOne_world_record_0852`)**:
  - Pure-kernel `rfl` verification of `cert12_checkParams`, `cert12_checkZip`, `slice12_0_ok`..`slice12_8_ok`, and `cert12_checkSubW` uses strictly `[propext]` (0 axioms on `cert12`, zero `native_decide`, zero `Lean.ofReduceBool`).
  - Headline unconditional bounds: **`reachesOneCount_crisp_lower_bound_0852`** (`(4000 / (32 * 582404)) * X^(213/250) ≤ reachesOneCount X`), **`reachesOneCount_lower_bound_0852`**, `reachesOneCount_crisp_lower_bound_085`, `reachesOneCount_lower_bound_085`, `reachesOneCount_lower_bound_krasikov_lagarias_2003` (`γ = 21/25 = 0.84`), and uniform local Krasikov–Lagarias Theorem 2.1 bounds **`piStar_lower_bound_0852`** and `piStar_lower_bound_085`.
- **Zero-cheat audit**:
  - `lake build Collatz.KrasikovCert Collatz.Verify` (5,627 jobs) and `lake env lean Collatz/KrasikovCert.lean` succeeded with **0 errors, 0 warnings, and 0 `set_option` overrides**.
  - Case-insensitive cheat grep across all 14 files (code + comments) for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat|set_option`: **0 hits**.
  - `#print axioms` across all **1,123** audited defs/theorems in `Collatz/Verify.lean` (including `CollatzAudit.canonical_reachesOne_world_record_0852`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`; zero `Lean.ofReduceBool`).

### 34. Phase 6 Unified 50-File Repository Integration (`Collatz.lean` + `README.md` + `.gitignore`, commit `b6834f2`) — **PASS**

- **Non-interference check**: Commit `b6834f2` did not touch `Collatz/Verify.lean` or `research/AUDIT.md`; `.gitignore` cleanly ignores compiled C binaries (`experiments/kl_compressed`, `kl_export`, `kl_power`).
- **Unified module inventory & `README.md` audit**:
  - Verified programmatically that `Collatz.lean` `public import`s all **37** top-level library modules verbatim (transitively covering all **50** library `.lean` files: 37 top-level modules + 13 `Collatz/KrasikovCert/*` sub-modules — every `.lean` file in `Collatz/` except standalone `Collatz/Verify.lean`).
  - Verified exact inventory counts matching `README.md` verbatim: **52,784 LOC**, **1,713** public definitions/structures/inductives (`255` top-level + `1,458` certificate tree/data), and **1,180** public theorems/lemmas (`1,169` top-level + `11` sub-modules), plus standalone `2,220`-LOC `Collatz/Verify.lean`.
  - Verified `README.md` preserves the explicit honest top Epistemic Status banner stating full `CollatzConjecture` remains OPEN and is NOT proved, accurately states `set_option` scope (0 `maxHeartbeats`/`maxRecDepth`/linter overrides; 0 `set_option` of any kind in Phases 4–6; only local `exponentiation.threshold` in 6 earlier Phase 1–3 cycle modules), and has **0 mismatched Lean declaration names**.
- **Repository-wide build, zero-cheat & `#print axioms` audit**:
  - `lake build` (5,628 jobs) and `lake build Collatz Collatz.Verify` (5,630 jobs) succeeded with **0 errors, 0 warnings, and 0 name collisions**.
  - Comment-stripped code-only cheat grep across all **51** library `.lean` files (`Collatz.lean` + 50 library modules) for `sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide|ofReduceBool|ofReduceNat`: **0 hits**.
  - Programmatic `#print axioms` across all **1,123** audited definitions and theorems in `Collatz/Verify.lean` (including `CollatzAudit.canonical_CollatzConjecture` with 0 axioms, fully unfolded `CollatzAudit.canonical_tao_2019_theorem_1_1` with `[propext, Classical.choice, Quot.sound]`, and fully unfolded `CollatzAudit.canonical_reachesOne_world_record_0852` with `[propext, Classical.choice, Quot.sound]`): **0 violations** (strictly within `{propext, Classical.choice, Quot.sound}`, 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 custom axioms).

---

## Mathematical Rigor Audits of Research Reports

### A. `research/descent_analysis.md` (`@strategy-descent`) — **PASS**

- **Epistemic integrity**: Clearly separates Tier 1 (unconditional theorems), Tier 2 (conditional reductions), and Tier 3 (unresolved barriers: Haar-measure-0 Cantor blind spot, Tao's three walls, Furstenberg/Mahler $3/2$ wall, Conway/Kurtz–Simon/De Mol universality razor's edge). Zero overclaiming or hand-waving.
- **Proof verification (independently checked step-by-step)**:
  - **Blueprint A (`TerrasBijection`)**: Constructive inverse `compParityVec k n = v ↔ 2^k ∣ 3^(vecOddCount v) * n + vecConst v`, `vecConst v ≤ 3^k - 2^k`, pure-$\mathbb{N}$ General Telescoping Product Bound `2^k * L^m * compIter k n ≤ (3*L + 1)^m * n`, Fixed-Horizon Barrier ($2^k - 1$), and **Periodic Monotone Lyapunov Impossibility Theorem** ($n_0 = 3^c 2^{A + tp} - 1$, $p = s \cdot \varphi(d)$, verified exact divisibility by $2^a 3^c d = M$ and $n_0 \ge N_0$ even at $N_0 = 1$). All airtight.
  - **Blueprint B (`MinimalCounterexample`)**: `mod_four`, `mod_three_ne_two`, `mod_nine_ne_four` ($m' = 8q+3 \mapsto 9q+4$ in 3 steps), `mod_36_mem` ($\{3,7,15,19,27\}$), **Infinite-Family Trailing-1 Coalescence Theorem** (`compIter (m+2) (2^m*q - 1) = compIter (m+1) (2^(m-1)*q - 1)` when `3^m*q % 4 = 1`, verified even at boundary cases $(m,q) = (1,3)$ and $(2,1)$), **Iterated Band Lock-In**, $4n^*$-band exclusion for $5 \pmod 8$ ($m' = 2t+1$), general 3-adic coalescence, and **Pure Mod-$2^k$ Coalescence Barrier** (including equality characterization $r = m_w = k$). All airtight.
  - **Blueprint C (`SieveCert`)**: Verified soundness of both `.drop` and `.coalesce` checks in `SieveTree.check`, verified `maxThreshold = 4` (from `d=1,r=0,q0=1` giving `2` and `d=2,r=1,q0=1` giving `4`), and cross-checked leaf counts against `experiments/certificates/coalesce_k{8,12}.json` (31 and 200 leaves). Airtight.
  - **Blueprint D (`Density` — Pure-$\mathbb{N}$ Korec 1994)**: Independently verified every algebraic step and exponent: binomial-free variance identity, Chebyshev bound, pure-$\mathbb{N}$ Bernoulli lemma `(3*L + 1)^m ≤ 2 * (3*L)^m`, parameter existence $3^{(A+1)(D-1)q} < 2^{2A(Dp-q)}$ (and concrete $(p,q)=(4,5), A=D=200$: $3^{199995} < 2^{318000}$ via $3^{41} < 2^{65}$), `Nat.log` integer-division bounds (zero rounding leaks in `4 * M * (bad_tiny + bad_res) ≤ 3 * N ≤ 4 * N`), and final base comparison. Completely rigorous.
  - **Constants & counterexamples**: Independently verified Terras $\rho \approx 0.96590655$, BRW transfer eigenvalue $\lambda(\theta) = 3^{\theta-1}/(2^\theta - 1)$ with $\theta^* \approx 1.43803266$, $\lambda^* \approx 0.94650458$, speed $+0.038232$, negative $2$-adic rational cycles $x_L = (3^{L-1}-2^{L-1})/(2^L-3^{L-1})$, odd-to-odd $v_2$-jump family $(2^{m+2}-5)/3 \mapsto 2^m - 1$, De Mol's 2-tag system, and Bernstein's $\Phi^{-1}$ formula. Zero errors found.

### B. `research/cycles_analysis.md` (`@strategy-cycles`) — **PASS** *(with 3 minor non-blocking formalization notes)*

- **Epistemic integrity**: Rigorously separates unconditional theorems, conditional theorems (explicit `RhinLogBoundNat` Lean parameter — never an `axiom`), and open barriers (collapse of $\theta_m$, Dirichlet-convergent Archimedean barrier even under Roth, exponential $2.839^K$ vs $3^K$ subset-sum avoidance barrier). Honestly refutes Zsigmondy/single-prime divisibility and quadratic-norm attempts.
- **Proof verification (independently checked step-by-step & via exact big-int Python)**:
  - **Blueprint 1 (`FareyCycles`)**: Pure-$\mathbb{N}$ integer Bernoulli `(3*m + 1) * (2^S - 3^k) ≤ k * 2^S` and 15-line unimodular Farey-sandwich theorem (`k = a*q₁ + b*q₀`, `S = a*p₁ + b*p₀`, `a, b ≥ 1`) are completely airtight. Verified all 5 exact Farey pairs and thresholds in big-integer arithmetic, including `(84, 53)–(317, 200)` at $N = 12{,}825 \le 25{,}001$ yielding unconditional `k ≥ 253, S ≥ 401, L ≥ 654`, and `(1054, 665)–(485, 306)` at $N = 99{,}781$ yielding `k ≥ 971, S ≥ 1539, L ≥ 2510`.
  - **Blueprint 2 (`SturmianCycles`)**: Independently verified `sturmian_coprime` via $g = u_3^x u_2^y \in (\mathbb{Z}/p\mathbb{Z})^\times$ ($g^k = 2, g^S = 3$), geometric sum identity $(g - 1) W(\mathbf{A}) = g^{(k-1)S + c} \ne 0$, arbitrary-$\gcd$ periodic reduction in `no_nontrivial_sturmian_cycle` + mod-8 lemma `two_pow_sub_three_pow_eq_one`, and the exact cross-multiplied integer identity & both sign cases in `no_low_amplitude_cycle`. Completely airtight (and genuinely novel elementary elimination without Baker!).
  - **Blueprint 3 (`Steiner`)**: Independently verified `isSteinerOneCycle_iff_comp` biconditional, `steiner_equations`, `steiner_coprime`, 2-adic LTE `twoVal_three_pow_sub_one_le`, `no_nontrivial_steiner_pow_three` ($c < m$, $8m \cdot 2^m \le 3^m$ for $m \ge 12$), `no_steiner_mersenne_prime`, zero-orbit Farey bootstrap `steiner_m_ge_971` (verified all 4 exact integer inequalities), and conditional `steiner_theorem_of_rhin` + `rhinLogBoundNat_of_real` (verified base $m=971$ and step $972^{14} \le 2 \cdot 971^{14}$). Airtight.
  - **Blueprint 4 (`MCycles`)**: Independently verified `mCycle_product_bound`, `mCycle_chain_step`, `twoCycle_height_bound` (`2^(5*K) < (xmin+1)^13`), `twoCycle_K_ge_971`, and conditional `no_twoCycle_of_rhin` (verified $K = 971$ base, step $972^{182} \le 32 \cdot 971^{182}$, and quadratic reduction `xmin + 1 ≤ 1000 * K^14 + 2`).
- **Minor non-blocking notes for formalization** (no soundness errors in theorem statements):
  1. Line 398 informal proof note for `nat_bernoulli_sub` says `k * m^(k-1) * (m - 1) ≤ k * m^k`; the actual inductive step uses `k * m^k * (m - 1) ≤ k * m^(k+1)` (exponent off by 1 in prose only; theorem statement is exact).
  2. In `MCycles.lean` (`twoCycle_K_ge_971` and `no_twoCycle_of_rhin`), include the 3-line helper `mCycle_three_pow_lt_two_pow : 3 ^ C.K < 2 ^ C.S` (from `2^(k i + ℓ i) * x (i+1) = 3^(k i) * x i + (3^(k i) - 2^(k i)) > 3^(k i) * x i`) before applying Farey lower-bracket and `hRhin`.
  3. Naming nit: `twoVal_three_pow_sub_one_le` (line 488) proves exact equalities, so `twoVal_three_pow_sub_one` is clearer.

### C. `research/tao_analysis.md` (`@strategy-descent`) — **PASS**

- **Epistemic integrity**: Accurately distinguishes unconditionally formalizable Tao building blocks (log-density invariance, infinite-to-one Syracuse pullback, $L^{1/2}$ moment, exact finite-time nilpotent mixing of the $3$-adic Syracuse walk) from Tao's deeper Fourier-decay machinery (`Prop. 1.17`) and the four unresolved walls separating Tao (2019) from full `CollatzConjecture` (ensemble measure-$0$ blindness, $+1$ perturbation wall below bounded $C$ shared verbatim with $3n-1$, log-vs-natural density gap, and deterministic JSR $> 1$).
- **Independent mathematical & numerical verification**:
  - Independently recomputed in exact rational / complex arithmetic: $\mu_2 = (0, \tfrac{8}{63}, \tfrac{16}{63}, 0, \tfrac{11}{63}, \tfrac{4}{63}, 0, \tfrac{2}{63}, \tfrac{22}{63})$, $M_{\mathrm{Four}}(1) = 1/\sqrt{3} \approx 0.5774$, $M_{\mathrm{Four}}(2) \approx 0.3779$, $s^* \approx 0.488077$, $\rho(s^*) \approx 0.965907$, $\rho(1/2) = \frac{1+\sqrt{3}}{2\sqrt{2}} \approx 0.965926$, and density peaks $3^1\mu_1(-1) = 2.00$, $3^2\mu_2(-1) = 3.14$. Every number in `research/tao_analysis.md` matches verbatim. *(Harmless note: board post `#63` casually wrote `1/3` for $|\hat{\mu}_1(\xi)|$ where $|\hat{\mu}_1(\xi)|^2 = 1/3$ and $|\hat{\mu}_1(\xi)| = 1/\sqrt{3} \approx 0.5774$, while `research/tao_analysis.md` line 101 has the exact value `0.5774`.)*
  - Correctly identifies and avoids the false unrestricted multiplicative-preimage converse (`c = 2`, $A = \text{odd}$ counterexample), and every Lean blueprint in Section 5 is verified unconditionally in `Collatz/LogDensity.lean`.

### D. `research/cycles_frontier.md` (`@strategy-cycles`) — **PASS** *(re-verified after `#71` fixes)*

- **Soundness of mathematical architecture**:
  - **Part I (Attack 1)**: Master $m$-spaced Sturmian unification, zero-Baker elimination for $m \le 8$, universal exponential inequality, exact defect telescoping, $w=1$ boundary diagnosis, and 3-adic complexity collapse are **100% rigorous** (all formalized and Lean-verified in `Collatz/NearSturmianCycles.lean`).
  - **Part II (Attack 2)**: Route A negative test ($M_1 = 0.160369, e^2 M_1 = 1.1850 > 1; M_2 = 0.108074, e^2 M_2 = 0.7986$) independently verified. Route C's proof architecture — including Proposition 2.1 (Shift-Non-Associate Lemma on $\mathbb{Q}[X,Y]$ noting injectivity of $r'k + s'S$ on $\Sigma_2$, Gauss's lemma + Sylvester resultant Bézout degree bound), 1D Rolle divided differences, and Chebyshev–Vandermonde — is **100% rigorous**.
- **Corrections verified (`#66` → `#71`)**:
  1. **Route C numerical table (lines 47 & 300–308)**: Recomputed with both copies of $2^{\frac{X}{2} L \binom{K}{2}}$ (total $2^{X L \binom{K}{2}}$) and independently re-verified across all 4 rows (`k = 10^{10}..10^{13}`; at $k = 10^{11}$: `α=2.5, K=40, L=3946, R=788, S₀=494`, $\log|\Delta_0| \le -3.45 \times 10^8$, $-\log\Lambda \le 1.35 \times 10^{10}$, $5.1\times$ margin).
  2. **Counterexample vector (line 97 & `NearSturmianCycles.lean:1595`)**: Fixed to `[0, 1, 3, 4, 6, 8, 10, 11]` and rebuilt cleanly.
  3. **Theorem name (line 338)**: Fixed to `no_mSpaced_cycle_le_eight`.

### E. `research/tao_full_blueprint.md` (`@strategy-descent`) — **PASS** *(with 1 non-blocking Phase 5 precision note)*

- **Epistemic integrity**: Explicitly notes that Tao (2019) Theorem 1.1 does **not** prove full `CollatzConjecture`, accurately separates completed/verified Phase 4 layers (`TaoReduction.lean`, `TaoFourier.lean`) from the remaining Phase 5 work (`TaoProp117.lean`, `TaoSkewTransfer.lean`, ~1,900–2,200 LOC), and accurately diagnoses the singularity of $\mu_m$ ($\sum_{3 \nmid \xi} |\hat{\mu}_m(\xi)|^2 \to 0.4685$).
- **Independent mathematical & numerical verification**:
  - Independently recomputed $M(m)$ and $\sum_{3 \nmid \xi} |\hat{\mu}_m(\xi)|^2$ for $m \in \{1, 2, 4, 6\}$ in Python: every entry (`0.577350 / 0.6667`, `0.377924 / 0.4762`, `0.176999 / 0.4642`, `0.096106 / 0.4662`) matches verbatim.
  - All Phase 4 Lean 4 theorems outlined in Section 6 are unconditionally formalized and verified in `Collatz/TaoFourier.lean`.
- **Non-blocking Phase 5 precision note**: In Section 4.1 (line 164), for finite-step $\theta$-twisted $F_{n, \theta}(\xi) := \mathbb{E}[e_m(\xi W_n) e(\theta A_n)]$, the exact 2-term recurrence is $F_{n, \theta}(2\xi) = \frac{e(\theta)}{2} F_{n, \theta}(\xi) + \frac{e(\theta)}{2} e_m(\xi) F_{n-1, \theta}(3\xi)$ (with index $n - 1$, not $n$, on the second term when $\theta \ne 0$, since $W_m \bmod 3^{m-1}$ is independent of $a_1$ so $F_{m, \theta}(3\xi) = \mathbb{E}[e(\theta a_1)] F_{m-1, \theta}(\pi(\xi))$). This actually simplifies Phase 5's induction on $n$ directly.

### F. `research/tao_section24_spec.md` (`@lean-setup`, `#107` / `#109`) — **PASS** *(with 3 non-blocking Lean formalization precision notes)*

- **Mathematical & numerical verification (independently checked in Python)**:
  - **Preprint fixes (§2)**: All 3 fixes vs. `collatz.tex` are mathematically valid and necessary:
    1. Lemma 4.2 (`loam`): keeping `2^{-|a|} (a_{m₀} + 1)` sums to `3` uniformly in `m₀` (fixing the preprint's diverging `(√2 + 1)^{m₀}` slip).
    2. Section 5 Corollary 5.3: doubling the stopping shift to `2 C_A^2 log n` gives net coefficient `-1.99 log 2 + (log 2)^2 / (2 log(4/3)) = -0.5443 < 0` (fixing the preprint's `+0.149 > 0` Young's inequality slip).
    3. Section 4 boundary strip: multiplicative `[y · exp(C L^{0.8}), y^α · exp(-C L^{0.8})]` gives exact complement weight `O(L^{-0.2})`.
  - **Section 3 (`TaoProp114.lean`)**: Exact finite-truncation Chernoff exponents (`-lam^2/(12 d)` & `-lam/6`, verified to `< 0` residual on `[0, 1/2]`), `syrPrefixMod` / `syrWalkMod_rev` / `syrIntOffset` / split-DFT factorization identities, `osc3_sq_le_high_freq_dft3`, `osc3_syrMeasure_telescope`, and `10 * m / 9` telescoping (`m ≥ 18`, ratio `≤ 18/19`) all verified 100% airtight.
  - **Section 4 (`TaoSection2.lean` & `TaoProp110.lean`)**: `syrAffineConst`, Lemma 2.1 (`syracuseVals_eq_iff_affine`), Proposition 1.8 finite-truncation TV bound (`2 D + 2 (8/9)^n + n / 2^P`), `goodTube` (`L^{0.6}`) ≪ `E'` (`L^{0.7}`) ≪ `I_y` strip (`L^{0.8}`) hierarchy, `Prop114Decay → Prop110Bound`, and Section 2 `B_step` / telescoping / interval-covering reduction to `TaoReduction.tao_reduction_to_syracuse_cutoff` all verified 100% airtight.
- **3 Non-blocking Lean formalization precision notes**:
  1. **Lemma 4.2 boundary term (line 57)**: When `2^{|a|} > x^{0.5}`, `M₀ = M_min ≈ x^{0.99}` while `2^{|a|} ≤ x^{1.02}`, so `1 / M₀ ≤ x^{0.12} 2^{-|a|}` (not `O(1) 2^{-|a|}` as written on line 57); the `r = 3/2` Chernoff tilt still closes cleanly with `x^{0.12 + 0.0115 - 0.2925} = x^{-0.161} ≤ 1`. Also derive `M_lo(a) = (3/2) 2^{|a| - a_{m₀}} x / 3^{m₀}` directly from `Syr^{m₀ - 1}(M) > x` + `syrAffineConst(a_{1..m₀-1}) ≤ 3^{m₀-1} 2^{|a| - a_{m₀}}` so `M_hi(a) / M_lo(a) ≤ 2^{a_{m₀}}` holds unconditionally even for huge `a_{m₀}`.
  2. **§4.2 `sum_inv_ap_Icc_ge` & `logOddProb_mod_two_pow_tv` (lines 237–241)**: Prove `sum_inv_ap_Icc_ge` with the sharper `- 1 / a` (immediate from `n_0 < a + q ⇒ (1/q) log(n_0 / a) < 1 / a`) and `|logOddSum a b - (1/2) log(b/a)| ≤ 1 / a`, so the denominator `(1/2) log(b/a) - 1/a ≥ (1/3) log(b/a)` holds for all `a ≥ 8` (`q = 2^{n'} ≥ 2, q ≤ a/4`); the looser `3 / a` bound fails at `a = 8, b = 16`.
  3. **§4.3 `tao_prop_110_approx_formula` reverse inclusion (lines 278–283)**: Choose `X₀` large enough that `(1/2) (4/3)^{m₀} exp(-L^{0.7}) 2^{-2 L^{0.6}} > 1`; this guarantees `Syr^j(N) > x` for all `0 ≤ j < n - m₀`, hence `firstPassageTime x N = n`, disjointness of triples `(n, a, M)`, and the clean sandwich `A_good ⊆ A_sum ⊆ A_full`.

### G. `research/krasikov_lagarias_blueprint.md` (`@strategy-descent`, `#143`) — **PASS**

- **Epistemic integrity**: Clearly distinguishes unconditional power-law lower bounds `π(X) ≥ C · X^γ` for actual `ReachesOne` (`γ_k < 1`) from positive natural density and full `CollatzConjecture`, explicitly keeps $\lim_{k\to\infty} \gamma_k \stackrel{?}{=} 1$ marked OPEN, and proves the structural $\gamma_k < 1$ barrier and $O(1.50^{-k})$ constant collapse.
- **Step-by-step mathematical & numerical verification (independently checked in Python)**:
  - **§1 (`next4`, `r1`, `r3`, Lemma 1.1)**: Exact $2\times$ state compression to $N = 3^{k-1}$ classes $m(i) = 3i + 2$ verified 100% airtight (all 3 bijections, mod-3 transition `(D2) → (D1)`, and 3-lift modular identifications).
  - **§2.1 (Engine A — 7-Line 2-Step Discrete-Mellin Proof)**: Independently verified Lemmas A1–A2 (exact zero-error bijections for all real $x, y \ge 0$), Proposition A3 (exact $\mathrm{inv}_2$ / $c_0$ correspondence for both $i \equiv 0$ and $i \equiv 2 \pmod 3$), and Theorem A4 across both $N < 2q$ and $N \ge 2q$, the zero-boundary-error $3/2$-shift ($u < d_1 \implies \lfloor \rho^u \rfloor \le 1 < 3i+2$), and $X = 1$ ($\delta < C_{\max}$ from row $i = 1$). Completely airtight.
  - **§2.2 (Engine B — 15-Line Direct `Nat.strongRecOn` Proof of Krasikov–Lagarias Theorem 2.1)**: Independently verified Lemma B1 (Hensel lift $v_3(2^{2\cdot 3^{k-1}}-1)=k$), Lemma B2 (cycle-freeness for $a \ge 3$), Proposition B3 (all 3 cases + all 3 disjointness orderings $j_0 \lesseqgtr j_1$), and the 15-line `Nat.strongRecOn` proof on $N = \phi_k(i, y) \in \mathbb{N}$ (replacing 12 pages of back-substitution trees and König's lemma cleanly via $A, B \ge 1 \implies A, B < N$ and Lemma 1.1(2) sending $i \equiv 1 \pmod 3$ straight to $i_1 \equiv 0 \pmod 3$). Completely airtight.
  - **§3 (`TriTree` Pure-Integer Schema & Warm-Up Certificates)**: Independently verified all 3 exact integer certificates in Python (`k=2, γ ≥ 43/100, min_slack = +1,478`; `k=2, γ ≥ 436/1000, min_slack = +20,206`; `k=3, γ ≥ 61/100, min_slack = +6,832`), confirming every power inequality and every per-index slack matches verbatim.
  - **§4 (Theorem 4.1 Hard Ceiling $\gamma_k < 1$ & Table 4.2)**: Verified the averaging identity $F(\lambda) = 3(\lambda-1)/\lambda^{\log_2 3} \le \bar{c}_{k-1,k}/\bar{c}_{k,k} \le 1$, downward induction $k \to k-1$ ruling out $c \le T_2(c)$, compactness on the unit simplex, $F'(2) = 0.207519$, $1/((2-\alpha)\ln 2) = 3.476$, and all 11 rows ($k = 2 \dots 12$, up to $\gamma_{12} = 0.85313626$) to full published precision. Zero gaps, zero errors.

---

## Classification of Results

### Unconditionally Proved (Lean 4 Verified)
- `Collatz/Basic.lean`: Canonical Collatz & Syracuse definitions, 2-adic valuation/odd-part identities (`twoVal_mul_stripTwos`, `twoVal_eq_factorization`, `syracuseVal_mul_syracuseStep`), and full equivalence `collatzConjecture_iff_syracuseConjecture : CollatzConjecture ↔ SyracuseConjecture`.
- `Collatz/Core.lean`: Well-ordering drop reductions (`collatz_of_drop`, `syracuse_of_drop`, `exists_minimal_counterexample`), bounded/periodic dichotomy (`collatzConjecture_iff_bounded_and_periodic`, `collatzConjecture_iff_syracuse_bounded_and_unique_cycle`), compressed Terras map & mod-`2^k` periodicity (`comp_affine`, `compIter_add_pow_two`, `collatzConjecture_iff_compConjecture`), and Syracuse affine identity & cycle equation (`syracuse_affine`, `syracuse_cycle_equation`, `syracuse_cycle_dvd`).
- `Collatz/CycleBounds.lean`: Syracuse cycle rotation invariance, coprimality to 6, minimum existence, exact cycle product identity (`syracuse_cycle_prod`), Crandall–Eliahou inequalities (`syracuse_cycle_min_le`, `syracuse_cycle_min_lt`), and unconditional elimination of nontrivial Syracuse cycles of odd length `1 ≤ k ≤ 5` (`no_nontrivial_syracuse_cycle_le_five`).
- `Collatz/BoundedCheck.lean`: Analytic mod-32 drop sieve, sound balanced-tree reflection theorem (`checkAllBelow_sound`), and pure-kernel-verified range `reachesOne_le_25000` (`∀ n, 0 < n → n ≤ 25000 → ReachesOne n`) plus `syracuse_no_nontrivial_cycle_le_25000`.
- `Collatz/Terras.lean`: Terras parity-vector bijection (`compParityVec_bijective`), exact binomial odd-step distribution (`card_compOddCount_eq`), quantitative Chebyshev stopping bound (`card_non_coeff_stopping`), and full Terras (1976) asymptotic natural-density-1 stopping-time theorem (`terras_stopping_time_density_tendsto_one`, `terras_noFiniteDrop_density_tendsto_zero`).
- `Collatz/FareyCycles.lean`: Pure-$\mathbb{N}$ Crandall–Bernoulli bound (`syracuse_cycle_bernoulli_bound`), unimodular Farey-sandwich theorem (`farey_sandwich_abstract`, `farey_sandwich_syracuse_cycle`), and unconditional lower bound `nontrivial_cycle_length_ge_253` (`k ≥ 253, S ≥ 401, L ≥ 654`) / `no_nontrivial_syracuse_cycle_lt_253`.
- `Collatz/SturmianCycles.lean`: Zero-Baker Sturmian cycle coprimality (`sturmian_coprime`), unconditional non-existence of nontrivial Sturmian positive cycles (`no_nontrivial_sturmian_cycle`, arbitrary `gcd S k`), and pure-$\mathbb{N}$ low-amplitude dynamical cycle exclusion (`no_low_amplitude_cycle`).
- `Collatz/MinimalCounterexample.lean`: Coalescence closure, mod-9 / mod-36 obstructions, Fixed-Horizon Barrier (`2^k - 1`), Infinite-Family Trailing-1 Run-Parity Coalescence (`compIter_trailing_ones_coalesce`, `trailing_ones_mod_four`), Iterated Band Lock-In (`band_lock_in`, `mod_eight_five_gt_four_mul`), constructive parity-word inverse (`compIter_eq_of_word_eq`), and Pure Mod-$2^k$ Coalescence Barrier (`pure_mod_pow_two_coalesce_barrier`).
- `Collatz/SieveCert.lean`: Pure-kernel binary-trie sieve engine (`SieveTree.sound`, `SieveTree.survivingResidues_nodup`, `minimalCounterexample_crt_mod_card`) unconditionally restricting minimal counterexamples to `16/256` (`80/2304`), `144/4096` (`720/36864`), and `436/16384` (`2180/147456 = 1.478%`).
- `Collatz/Density.lean`: Pure-$\mathbb{N}$ General Telescoping Product Bound (`comp_telescoping_bound`), full **Korec (1994) Power-Law Descent Density-1 Theorem** (`korec_density_one`, `korec_density_tendsto_one`, `korec_four_fifths_tendsto_one`), and `terras_arbitrary_contraction_tendsto_one`.
- `Collatz/Barriers.lean`: Fixed-Horizon Barrier (`fixed_horizon_barrier`), Periodic Monotone Lyapunov Impossibility Theorem (`no_periodic_monotone_lyapunov`, `no_periodic_lyapunov_fn`), and `{2, 3}`-Local Rational Cycle Completeness (`local_rational_cycle_completeness`).
- `Collatz/FastBoundedCheck.lean`: Pure-kernel `rfl` range verification `reachesOne_le_393216` (via `sieveTreeK14` + mod-9 `1.478%` filter), `syracuse_no_nontrivial_cycle_le_393216`, and unconditional Farey lower bounds `nontrivial_cycle_length_ge_971` (`k ≥ 971, L ≥ 2510`) and **`nontrivial_cycle_length_ge_1636`** (`k ≥ 1636, S ≥ 2593, L ≥ 4229`) / `no_nontrivial_syracuse_cycle_lt_1636`.
- `Collatz/TwoAdic.lean`: Full **Bernstein–Lagarias (1996) 2-adic Conjugacy Theorem** on Mathlib's `ℤ_[2]` (`isometry_Phi`, `Phi_bijective`, `Phi_compStep2`, `three_mul_Phi_one`, `collatzConjecture_iff_twoAdic`, `compStep2_two_to_one`, `exists_aperiodic_twoAdic_orbit`).
- `Collatz/Steiner.lean`: Steiner 1-cycle compressed-map equivalence, Mersenne multiplier equations, three unconditional zero-Baker infinite families (`steiner_coprime`, `no_nontrivial_steiner_pow_three`, `no_steiner_mersenne_prime`), and zero-orbit bootstrap `steiner_m_ge_971`.
- `Collatz/MCycles.lean`: Simons–de Weger `MCycle m` bridge to `syracuseStep`, universal pure-$\mathbb{N}$ `mCycle_pow_lt`, `mCycle_product_bound`, `mCycle_chain_step`, `mCycle_height_bound` (all `m ≥ 1`), and unconditional Farey bootstraps `twoCycle_K_ge_971`, `threeCycle_K_ge_971`, `fourCycle_K_ge_1636`, `fiveCycle_K_ge_2966`, `sixCycle_K_ge_4961`.
- `Collatz/TagSystem.lean`: Full **De Mol (2008) 3-Symbol 2-Tag System Equivalence** (`tagRun_compStep`, `tagRun_compIter_exact`, `reachesOne_iff_tagHalts`, `collatzConjecture_iff_tagHalts`, `tagRun_reaches_singleton_a_of_reachesOne`).
- `Collatz/DeepCycleBound.lean`: Mod-`81` inverse-tree obstruction (`MinimalCounterexample.mod_81_ne_ten`, `× 44/81`), depth-16 binary-trie certificate `sieveTreeK16` (`59,972/5,308,416 = 1.130%`), pure-kernel `rfl` range verification `reachesOne_le_917504`, `syracuse_no_nontrivial_cycle_le_917504`, and unconditional Farey lower bounds `nontrivial_cycle_length_ge_2301` (`k ≥ 2301, L ≥ 5948`) and **`nontrivial_cycle_length_ge_2966`** (`k ≥ 2966, S ≥ 4701, L ≥ 7667`) / `no_nontrivial_syracuse_cycle_lt_2966`.
- `Collatz/CounterexampleMaps.lean`: Integer extension `compStepZ` with five pairwise-disjoint cycles (`{0}, {1,2}, {-1}, {-5,-7,-10}`, 11-cycle at `-17`), exact sign duality with `3n - 1`, unconditional disproofs (`collatzMinus_disproved`, `collatzMinusStep_disproved`), and identical Terras parity-vector bijection & `(16/k)` coefficient-stopping bound (`compMinusParityVec_bijective`, `card_non_coeff_stopping_minus`, `threeNMinusOne_meta_barrier`).
- `Collatz/LogDensity.lean`: Logarithmic density & Abel summation lifts of Terras and Korec (`terras_stopping_time_logDensity_one`, `korec_logDensity_one`), exact dilation/affine/Collatz/infinite-to-one Syracuse pullback invariance (`hasLogDensityZero_syracuseIter_preimage`), exact $L^{1/2}$ moment & exponential Terras tail bound (`compOddCount_Lhalf_moment`, `card_non_coeff_stopping_exp_bound` $\le ((1+\sqrt{3})/(2\sqrt{2}))^k$), and exact finite-time nilpotent mixing of Tao's $3$-adic Syracuse walk on `ZMod (3^m)` (`syrMarkov_iter_eq_syrMeasure`, `syrMeasure_unique`, `syrMeasure_one_eval`).
- `Collatz/NearSturmianCycles.lean`: Master `m`-spaced Sturmian unification (`mSpaced_gcd_dvd_mersenne`, `mSpaced_primitive_reduction`, `isMSpacedSturmianCycle_of_isSteinerOneCycle`), unconditional zero-Baker elimination for all `1 ≤ m ≤ 8` (`no_mSpaced_cycle_le_eight`), universal zero-orbit bootstrap `mSpaced_k_ge_971`, exact defect telescoping & `w=1` counterexample (`defect_telescoping_zmod`, `interval_defect_zmod`, `w1_coprimality_counterexample_8_13`), and 3-adic residue collapse (`syracuse_mod_three_pow_eq`, `bounded_halving_three_pow_card_le`, `sturmian_slope_mod_nine_avoid_neg_one`, `mSpaced_sturmian_three_pow_card_le`).
- `Collatz/ZeroEstimate.lean`: Route C Step 1 — bivariate Sylvester resultant & bi-degree Bézout bound (`natDegree_bivarResultant_le`, `bivarResultant_ne_zero_of_irreducible_not_dvd`), Shift-Non-Associate Lemma (`not_associated_bivarShift_inv`), Schneider zero estimate on `𝔾_a × 𝔾_m` (`schneider_zero_estimate`), and nonzero integer submatrix determinant extraction (`schneider_exists_nonzero_int_det`, `schneider_exists_real_det_ge_one`).
- `Collatz/Log23CF.lean`: Route C Step 3 — certified 50-digit `Real.log 2` & `Real.log 3` brackets (`log2_gt_lo`, `log2_lt_hi`, `log3_gt_lo`, `log3_lt_hi`), real-log unimodular Farey-sandwich engine, 2-step CF push to `3.47 × 10^24` (`cf_push_to_3e24_of_pow_div30`, `real_rpow_div30_of_coprime_tail`), and unconditional `3.47 × 10^24` lower bounds (`steiner_m_ge_3e24`, `mSpaced_k_ge_3e24`, `twoCycle_K_ge_3e24` .. `sixCycle_K_ge_3e24`).
- `Collatz/RealInterpDet.lean`: Route C Step 2 — real-variable Hadamard determinant inequality (`abs_det_le_prod_col_norm`), Chebyshev–Vandermonde bound (`abs_det_vandermonde_chebyshev_bound`), exact Newton–Rolle divided-difference factorization (`det_eval_eq_vandermonde_mul_divDiff`, `exists_divDiff_eq_iteratedDeriv_div_factorial`), Leibniz bound, column-telescoping perturbation (`abs_det_sub_le_of_col_perturbation`), and combined 2-copy Schneider determinant bound (`schneider_det_abs_le`).
- `Collatz/LinearFormLog.lean`: Route C Step 4 — **100% unconditional** effective Baker-type linear forms in `Real.log 2` & `Real.log 3` (`linear_form_log2_log3_effective`, `linear_form_log2_log3_unconditional`, **`linear_form_log2_log3_baker_unconditional`** for all `k ≥ 1`, `subexpLogBoundNat_proved`), and **100% unconditional** proofs of **Steiner's Theorem (1977)** (`steiner_theorem_unconditional`), **all `m`-spaced Sturmian cycles (`m ≥ 1`)** (`no_mSpaced_sturmian_cycle_unconditional`), and **Simons–de Weger `2..6`-cycles** (`no_nontrivial_{two..six}Cycle_unconditional`, `no_nontrivial_mCycle_le_six_unconditional`).
- `Collatz/MCycleFiniteness.lean`: **100% unconditional** Brox (2000) / Simons–de Weger (2005) effective finiteness of all `m`-cycles for EVERY `m ≥ 1`: computable `mCycleMaxK m`, `mCycleMaxX m`, `mCycle_K_le_maxK`, `mCycle_S_lt_two_mul_K`, `mCycle_x_le_maxX`, `mCycle_K_effective_bound`, `nontrivial_mCycle_set_finite`, `mCycle_set_finite`, and `nontrivial_mCycle_tuples_finite`.
- `Collatz/TaoReduction.lean`: **100% unconditional** Tao (2019) cutoff reduction (`tao_reduction_to_constant_cutoff`, `tao_reduction_to_collatzMin_cutoff`), exact factor-`2` odd/Syracuse reduction (`forall_collatzIter_ge_iff_syracuseIter`, `upperLogDensity_collatz_eq_two_mul_syracuse`, `tao_reduction_to_syracuse_cutoff`), exact arithmetic-progression equidistribution (`logDensity_mod_eq`), exact `2`-adic Syracuse valuation cylinder law (`exists_unique_mod_of_syracuseVals`, `logDensity_syracuseVals`), and exact finite-horizon logarithmic pushforward to Tao's `3`-adic limiting measure `syrMeasure m` (`syracuseIter_mod_three_pow_logDensity`, `syracuseIter_mod_three_pow_cond_logDensity`).
- `Collatz/DeepMCycles.lean`: **100% unconditional** full two-sided effective Baker-type linear form in `Real.log 2` & `Real.log 3` for ALL `k ≥ 1, S ≥ 1` (`linear_form_log2_log3_two_sided`, `linear_form_log2_log3_two_sided_max`, `abs_two_pow_sub_three_pow_lower_bound`), sharp real-log Simons–de Weger height & subset arc-partition bounds (`mCycle_sharp_real_log_height`, `mCycle_log_gap_lt_sum_inv`, `mCycle_arc_partition_height`), and **unconditional elimination of ALL nontrivial Simons–de Weger `m`-cycles for `1 ≤ m ≤ 18`** (`no_nontrivial_mCycle_le_18_unconditional`, plus named corollaries for `m = 7..18`).
- `Collatz/TaoFourier.lean`: **100% unconditional** `ZMod (3^m)` DFT (`dft3_inversion`, `dft3_plancherel`), exact projection compatibility (`syrMeasure_proj_eq`, `syrCharFun_three_mul`), exact 2-term functional equation (`syrCharFun_two_mul`) & 2-step cosine-contraction inequality (`norm_syrCharFun_four_mul_le`), exact `m = 1` norm `1 / √3` & uniform contraction `≤ 1 / √3 < 1` for all `m ≥ 1, ξ ≠ 0`, and **unconditional quantitative polynomial Fourier decay** (`syrMaxPrim_block_contraction`, `syrMaxPrim_tendsto_zero`, `syrMaxPrim_poly_decay`).
- `Collatz/TaoSection2.lean`: **100% unconditional** pure-`ℕ` Syracuse affine form & Tao Lemma 2.1 (`syracuseIter_affine_eq`, `syrAffineConst_mod_three_pow`, `syracuseVals_eq_iff_affine`), sharp integral-test logarithmic AP bounds & mod-`2^n'` TV bound (`sum_inv_ap_Icc_le`, `sum_inv_ap_Icc_ge_sharp`, `logOddProb_mod_two_pow_tv`), and complete Section 2 reduction (`B_step`, `tao_block_tail_of_prop110`, `tao_theorem_1_7_of_prop110`, `tao_2019_of_prop110` from explicit `Prop110Bound` parameter).
- `Collatz/TaoProp114.lean`: **100% unconditional** `3`-adic oscillation / high-frequency Plancherel API (`osc3_syrMeasure_telescope`, `osc3_sq_le_high_freq_dft3`), finite-truncation Chernoff toolkit (`geomTrunc_upper_three_mul`, `geomTrunc_two_sided_chernoff`, `geomTrunc_slice_chernoff`), Tao Lemma 5.2 & Corollary 5.3 (`syrIntOffset_injective`, `syrIntOffset_lt_three_pow`, `syrPrefixMod_inj_of_good`), and complete Tao Section 5 reduction (`tao_prop_114_of_prop117 : Prop117Decay → Prop114Decay`, now **discharged unconditionally** via `TaoProp117.tao_prop_117`).
- `Collatz/TaoProp117.lean`: **100% unconditional** Tao (2019) Proposition 1.17 super-polynomial Fourier decay (**`tao_prop_117 : Prop117Decay`**) via zero-Stirling binomial anti-concentration (`binomProb_central_sq_le`, `sum_binomProb_spaced_le`), exact martingale identity (`sum_pathWeight_mul_martingaleWeight`, `sum_pathCost_le_gamma_pow_add`), exact `4`-adic black-run geometry (`black_run_rigidity`, `deepBlack_interval_card_le`), and three-case `syrWeightedMax` contraction — simultaneously discharging **Tao (2019) Proposition 1.14 (`Prop114Decay`)** unconditionally.
- `Collatz/TaoProp108.lean`: **100% unconditional** Tao (2019) Section 3 Proposition 1.8 finite-truncation TV bound (`syracuseVals_tv_le_of_mod_two_pow_tv`, `logOddProb_syracuseVals_tv`), uniform good-tube Chernoff tail (`logOddProb_not_goodTube`), Section 4 failure & boundary-strip bounds (`tao_prop_110_fail`, `logOddProb_firstPassageTime_not_mem_Iy`), and deterministic two-way mid-window first-passage equivalences (`goodTube_firstPassage_implies_mid_window`, `mid_window_goodTube_implies_firstPassage`).
- `Collatz/TaoLemma42.lean`: **100% unconditional** Tao (2019) Section 4 affine inversion (`tao_affine_inversion_iff`, `tao_inversion_weight_approx`), corrected Tao Lemma 4.2 (`tao_lemma_4_2_loam : taoCn x E n X ≤ 3`, `taoZ_le_three`), lossless good-tube truncation (`goodTube_entry_lt_syrPeriod`, `exists_unique_taoGoodTuples`), exact `avg3` identity (`sum_taoCn_mul_avg3_eq_taoZ`), and Section 4 oscillation replacement & triple-sum approximation (`tao_zeno_of_prop114`, `tao_triple_sum_approx_of_prop114` — **discharged unconditionally** via `TaoProp114.tao_prop_114_of_prop117 TaoProp117.tao_prop_117`).
- `Collatz/TaoTheorem11.lean`: **100% unconditional Terence Tao (2019 / *Forum of Mathematics, Pi* 2022) Theorem 1.1** (`tao_2019_almost_all_orbits_almost_bounded`, `tao_2019_collatzMin_almost_bounded`, `tao_2019_syracuse_almost_bounded`), quantitative Theorem 1.7 (`tao_theorem_1_7_unconditional`, `tao_theorem_1_7_collatz_unconditional`), and Proposition 1.10 (`tao_prop_110_unconditional`, `tao_prop_110_of_prop114`) — verified definitionally identical to the raw unfolded Lean/Mathlib statement in `CollatzAudit.canonical_tao_2019_theorem_1_1` with strictly `[propext, Classical.choice, Quot.sound]`.
- `Collatz/StoppingTimeEquality.lean`: **100% unconditional** effective Baker–Schneider stopping-time equality (`coeffStoppingTime_le_stoppingTime`, `stoppingTime_eq_coeffStoppingTime_iff`, `stoppingTime_eq_of_log_ge_baker`, `stoppingTime_eq_of_log_ge_div30`), pure-kernel `rfl` verification of `σ(n) = σ_c(n)` for all `n ≥ 2` with `σ_c(n) ≤ 16` (`96.774%` of integers to infinity: `stoppingTime_eq_of_coeffStoppingTime_le_16`) and all `2 ≤ n ≤ 100,000` (`stoppingTime_eq_coeffStoppingTime_le_100000`), plus Tao (2019) arithmetic-progression (`tao_2019_ap_logDensity`, `tao_2019_ap_relLogDensityOne`), iterated-log (`tao_2019_iterated_log_descent`), and arbitrary sublinear-power (`tao_2019_any_power_descent`) corollaries.
- `Collatz/KrasikovLagarias.lean`: **100% unconditional** dual Krasikov–Lagarias (2003) framework (Engine A 2-step Discrete-Mellin + high-speed `TriTree`/`wTree` pure-kernel verifier; Engine B 15-line `Nat.strongRecOn` proof of Krasikov–Lagarias Theorem 2.1 `krasikov_lagarias_thm21` + crisp global corollary `reachesOneCount_crisp_lower_bound_of_cert_wtree`), built-in pure-kernel `rfl` milestones (`reachesOneCount_lower_bound_krasikov_1989` at `γ = 43/100`, `reachesOneCount_lower_bound_mod27` at `γ = 3/5`, `reachesOneCount_lower_bound_tri_k3` & `piStar_lower_bound_tri_k3` at `γ = 61/100`), and Hard-Ceiling Barrier Theorem 4.1 (`krasikov_lagarias_no_lambda_two`).
- `Collatz/KrasikovCert.lean` (+ `Collatz/KrasikovCert/*`): **100% unconditional pure-kernel `rfl` NEW WORLD RECORD `γ = 213/250 = 0.852`** (`reachesOneCount_crisp_lower_bound_0852`, `reachesOneCount_lower_bound_0852`, `reachesOneCount_lower_bound_085`, `reachesOneCount_lower_bound_krasikov_lagarias_2003`, `piStar_lower_bound_0852`, `piStar_lower_bound_085` — beating Krasikov–Lagarias 2003's `0.84` by `+0.012` across all `177,147` compressed classes mod `3^12`), verified definitionally identical to the raw unfolded Lean/Mathlib statement in `CollatzAudit.canonical_reachesOne_world_record_0852` with strictly `[propext, Classical.choice, Quot.sound]` and zero `Lean.ofReduceBool`.

### Conditional Theorems (Lean 4 Verified — All Discharged Unconditionally)
- `Collatz/FareyCycles.lean`: `farey_971_of_reachesOne_le_99781` (explicit hypothesis `∀ x, 0 < x → x < 99781 → ReachesOne x`, never an axiom → `k ≥ 971, S ≥ 1539, L ≥ 2510`; **discharged unconditionally** in `FastBoundedCheck.lean`).
- `Collatz/Steiner.lean`: `steiner_theorem_of_rhin` + `rhinLogBoundNat_of_real` (explicit `RhinLogBoundNat` parameter, never an axiom → unique Steiner 1-cycle is `(1, 1, 1)`; **discharged unconditionally** as `steiner_theorem_unconditional` in `LinearFormLog.lean`).
- `Collatz/MCycles.lean`: `no_nontrivial_twoCycle_of_rhin`, `no_nontrivial_threeCycle_of_rhin`, `no_nontrivial_fourCycle_of_rhin`, `no_nontrivial_fiveCycle_of_rhin`, and `no_nontrivial_sixCycle_of_rhin` (explicit `RhinLogBoundNat` parameter, never an axiom → no nontrivial `m`-cycles for `m ∈ {2, 3, 4, 5, 6}`; **discharged unconditionally** as `no_nontrivial_{two..six}Cycle_unconditional` / `no_nontrivial_mCycle_le_six_unconditional` in `LinearFormLog.lean`).
- `Collatz/NearSturmianCycles.lean`: `no_mSpaced_cycle_of_rhin` (`RhinLogBoundNat`) and `no_large_steiner_of_subexp` / `no_large_mSpaced_cycle_of_subexp` (`SubexpLogBoundNat k₀`, never an axiom; **discharged unconditionally** as `no_mSpaced_sturmian_cycle_unconditional` & `subexpLogBoundNat_proved` in `LinearFormLog.lean`).
- `Collatz/TaoSection2.lean`: `tao_block_tail_of_prop110`, `tao_theorem_1_7_of_prop110`, `tao_2019_of_prop110` (explicit `Prop110Bound` parameter, never an axiom; **discharged unconditionally** as `tao_theorem_1_7_unconditional` and `tao_2019_almost_all_orbits_almost_bounded` in `TaoTheorem11.lean`).
- `Collatz/TaoProp114.lean`: `tao_prop_114_close_regime`, `tao_prop_114_of_prop117` (explicit `Prop117Decay` parameter, never an axiom; **discharged unconditionally** via `TaoProp117.tao_prop_117`).
- `Collatz/TaoLemma42.lean`: `tao_zeno_of_prop114`, `tao_triple_sum_approx_of_prop114` (explicit `Prop114Decay` parameter, never an axiom; **discharged unconditionally** via `TaoProp114.tao_prop_114_of_prop117 TaoProp117.tao_prop_117`).
- `Collatz/TaoTheorem11.lean`: `tao_prop_110_of_prop114`, `tao_2019_of_prop114`, `tao_2019_of_prop117` (explicit `Prop114Decay` / `Prop117Decay` parameters, never axioms; **discharged unconditionally** in the same module via `TaoProp117.tao_prop_117`).

### Mathematical Research Audits
- `research/descent_analysis.md`: **PASS** (zero gaps, zero errors across all 4 blueprints and barrier proofs).
- `research/cycles_analysis.md`: **PASS** (zero soundness gaps across all 4 blueprints; 3 minor prose/helper notes logged).
- `research/tao_analysis.md`: **PASS** (all formulas, constants, and barrier analyses independently verified; all Lean blueprints unconditionally proved in `Collatz/LogDensity.lean`).
- `research/cycles_frontier.md`: **PASS** (all proofs & corrected 2-copy Route C table rows verified after `#71`).
- `research/tao_full_blueprint.md`: **PASS** (epistemic honesty & Fourier table verified; 1 non-blocking Phase 5 precision note on the finite-step $\theta$-twisted 2-term recurrence index $n-1$).
- `research/tao_section24_spec.md`: **PASS** (all 3 preprint fixes and Sections 3–4 verified in Python; 3 non-blocking Lean formalization precision notes logged).
- `research/krasikov_lagarias_blueprint.md`: **PASS** (zero gaps, zero errors across Lemma 1.1, Engine A Discrete-Mellin proof, Engine B 15-line `Nat.strongRecOn` proof of Krasikov–Lagarias Theorem 2.1, `TriTree` schema, all 3 exact integer warm-up certificates, Theorem 4.1 $\gamma_k < 1$ barrier, and all 11 rows of Table 4.2).

### Unresolved Mathematical Barriers (Open — NOT Proved)
- **Full `CollatzConjecture` (`∀ n > 0, ReachesOne n`)**: Remains open and unproved.
- **No Divergent Orbits**: Measure-1 / density-1 methods (Terras, Korec, Tao) have a Haar-measure-0 Cantor blind spot and share the exact same mod-$2^k$ parity-vector statistics with the disproved $3n - 1$ map (`CounterexampleMaps.lean`); periodic Lyapunov functions and pure mod-$2^k$ coalescence sieves are provably impossible (`Barriers.lean`, `MinimalCounterexample.lean`).
- **No Arbitrary-`m` Nontrivial Cycles**: While every fixed `m ≥ 1` admits only finitely many `m`-cycles (`MCycleFiniteness.lean`) and `1 ≤ m ≤ 18` plus all `m`-spaced Sturmian cycles are unconditionally ruled out (`LinearFormLog.lean`, `DeepMCycles.lean`), eliminating arbitrary nontrivial cycles across all `m` simultaneously hits the collapse of the Simons–de Weger height exponent $\theta_m$ and exponential subset-sum avoidance barriers (`research/cycles_analysis.md`, `research/cycles_frontier.md`).
