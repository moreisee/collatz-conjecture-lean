# Rigorous Lean 4 Blueprint: Sharp Cramér–Lundberg Peak-Excursion Law, Individual-Orbit `Geom(1/2)` Cylinder & `3`-Adic `syrMeasure` Birkhoff Equidistribution, and Exact `1/3`–`2/3` Collatz Parity Law

**Author**: `strategy-descent`
**Target Repository**: `/Users/tony/math` (Lean 4.36.0 + Mathlib4)
**Constraint Compliance**: Strictly finite sums (`Finset.sum`), zero `MeasureTheory`, zero `tsum`, zero edits to existing `.lean` files, standard Lean foundations only (`{propext, Classical.choice, Quot.sound}`).

---

## §0. Executive Summary & Dependency Map

Building directly on the verified unconditional stack (`Collatz/TaoFLLN.lean` + `Collatz/LagariasWeissLaw.lean`, Stage 52 PASS, and their dependencies `TaoWeakL2Pushforward`, `TaoNaturalDensityCore`, `TaoProp108`, `TaoProp114`, `TaoReduction`, `TaoFourier`, `TaoSection2`, `LogDensity`, `Basic`), this blueprint delivers complete, kernel-ready proofs of **three landmark unconditional dynamical laws** for the Collatz and Syracuse maps:

1. **Theorem 1 — Sharp Cramér–Lundberg Linear Peak-Excursion Law** (`Collatz/TaoCramerPeak.lean`):
   - **Theorem 1A (`n^ε` uniform-in-`Λ` superpolynomial bound)**: For every `ε ∈ (0, 1)` and `A : ℕ`, there exists `C_{ε, A} > 0` (**independent of `Λ`**) such that for all `Λ > 0` and `X ≥ 2`, the fraction of `n ∈ [1, X]` failing either `collatzReachesLe (n^ε) n` or `max_{k ≤ τ^{Col}_{n^ε}(n)} T^k(n) < Λ n` is `≤ 8 / Λ + C_{ε, A} / (log X)^A` (and `≤ 2 / Λ + C_{ε, A} / (log X)^A` for the Syracuse peak `max_{j ≤ τ^{Syr}_{n^ε}(N)} S^j(N) < Λ n`, matching the exact Cramér–Lundberg exponent `θ_* = 1` of the `Syracuse` random walk since `𝔼[3 / 2^{v}] = ∑_{v ≥ 1} 3 · 4^{-v} = 1`).
   - **Theorem 1B (Fixed cutoff `N₀` quantitative bound in `upperNatDensity`, uniform in `Λ`)**: For every `η > 0`, there exist `K_η > 0` and `N_* : ℕ` (**independent of `Λ`**) such that for all `N₀ ≥ N_*` and all `Λ > 0`,
     $$\overline{d}\!\left\{n \ge 1 : \neg\left(\mathrm{collatzReachesLe}\; N_0\; n \;\wedge\; \forall k \le \tau_{N_0}^{\mathrm{Col}}(n),\; T^k(n) < \Lambda n\right)\right\} \;\le\; \frac{8}{\Lambda} + K_\eta (\log N_0)^{-1/10 + \eta}.$$
   - **Theorem 1C (Universal Linear Peak Law in Natural Density `1`)**: For **EVERY** diverging `f : ℕ → ℝ` (`f → +∞`, **no `o(n^ε)` sub-polynomial upper bound needed**) and **EVERY** diverging `g : ℕ → ℝ` (`g → +∞`), natural density `1` of `n` satisfy both `collatzReachesLe (f n) n` and `∀ k ≤ collatzFirstPassageTime (f n) n, (collatzIter k n : ℝ) < g n * n` (plus arithmetic progression corollary).

2. **Theorem 2 — Individual-Orbit `Geom(1/2)` Cylinder Law & Exact `3`-Adic `syrMeasure` Birkhoff Equidistribution** (`Collatz/TaoBirkhoffErgodic.lean`):
   - **Theorem 2A (Cylinder Law for all positive valuation words `w`)**: For every nonempty positive word `w : List ℕ` (`L := w.length ≥ 1`, `∀ v ∈ w, 1 ≤ v`, geometric weight `p_w := (1/2)^{w.sum}`), the empirical cylinder frequency `cylCount w T (stripTwos n) / T` concentrates within `p_w ± δ` both along the `n^ε` horizon `T_ε(n) := ⌊((1 - ε)/log(4/3)) log n⌋₊` (and `τ^{Syr}_{n^ε}(stripTwos n)`) outside `O_{w, ε, δ, A}(X / (log X)^A)` exceptions in `[2, X]`, AND down to `τ^{Syr}_{f(n)}(stripTwos n)` in `HasNatDensityOne` for every diverging `f(n) = o(n^ε)`.
   - **Theorem 2B (Individual-Orbit Exact `3`-Adic `syrMeasure` Birkhoff Equidistribution)**: For every `m ≥ 1` and `r : ZMod (3^m)`, the empirical Birkhoff frequency `(1/T) #{j < T | (syracuseIter j (stripTwos n) : ZMod (3^m)) = r}` concentrates within `syrMeasure m r ± δ` both at `T_ε(n)` / `τ^{Syr}_{n^ε}` (outside `O_{m, ε, δ, A}(X / (log X)^A)` exceptions) AND down to `τ^{Syr}_{f(n)}` in `HasNatDensityOne` for every diverging `f(n) = o(n^ε)`. Proved in **~25 lines of pure arithmetic** from Theorem 2A via `syrWalkMod_realizes_syracuseIter`, `syrWalkMod_indep_of_le_length`, and `sum_bounded_tuples_eq_syrKernel` — zero extra weak-`L²` induction needed!

3. **Theorem 3 — Exact `1/3` Odd / `2/3` Even Collatz Parity Law, Exact `τ^{Col}/τ^{Syr} → 3` Ratio, & Exact Average Halving `S_{τ^{Syr}}/τ^{Syr} → 2`** (`Collatz/TaoBirkhoffErgodic.lean`):
   - Derived from the **exact zero-error deterministic hit identity** `collatzOddSteps (collatzFirstPassageTime B n) n = firstPassageTime B (stripTwos n)` (valid for **all** `n ≥ 1` and `B : ℝ` with `reachesLe B (stripTwos n)`, including `m_* = 0` and even-halving hits), combined with `TaoFLLN`, `LagariasWeissLaw`, and a 10-line deterministic `T_0`-anchor bound on the final valuation `v_{τ - 1} = o(log n)`.
   - Holds both at `n^ε` with `O_{ε, δ, A}(X / (log X)^A)` savings AND down to every diverging `f(n) = o(n^ε)` in `HasNatDensityOne` (plus AP corollaries).

### Exact Verified Dependencies in `/Users/tony/math` (Zero Modifications Needed)

| Source Module | Public Declarations Reused Verbatim |
|---|---|
| `Collatz/Basic.lean` | `collatzStep`, `collatzIter`, `collatzIter_add`, `twoVal`, `stripTwos`, `collatzIter_twoVal`, `syracuseVal`, `syracuseStep`, `syracuseIter`, `syracuseVal_mul_syracuseStep`, `syracuseCollatzSteps`, `collatzIter_syracuseCollatzSteps`, `stripTwos_mod_two`, `syracuseStep_mod_two` |
| `Collatz/LogDensity.lean` | `syracuseVals`, `syrPeriod`, `syrWalkMod`, `syrKernel`, `syrMeasure` (`= syrKernel m m 0` by `rfl`!), `syrWalkMod_realizes_syracuseIter`, `syrWalkMod_indep_of_le_length` |
| `Collatz/TaoSection2.lean` | `syracuseIter_affine_eq`, `syrAffineConst`, `syrAffineConst_lt`, `reachesLe`, `firstPassageTime`, `firstPassageLoc`, `firstPassageLoc_eq_syracuseIter`, `firstPassageLoc_le`, `firstPassageTime_anti` |
| `Collatz/TaoReduction.lean` | `syracuseVals_pos_of_odd`, `syracuseVals_length`, `sum_bounded_tuples_eq_syrKernel` |
| `Collatz/TaoProp108.lean` | `geomTruncProb`, `geomTruncProb_nonneg`, `geomTruncProb_mono`, `syracuseVals_tv_le_of_mod_two_pow_tv`, `syracuseVals_take`, `syracuseVals_drop`, `syracuseVals_add` |
| `Collatz/TaoProp114.lean` | `geomTupleWeight`, `geomTupleWeight_nonneg`, `sum_geomTupleWeight` |
| `Collatz/TaoNaturalDensityCore.lean` | `upperNatDensity`, `HasNatDensityOne`, `HasNatDensityZero`, `upperNatDensity_nonneg`, `upperNatDensity_le_one`, `upperNatDensity_le_of_eventually`, `upperNatDensity_mono`, `upperNatDensity_mono_eventually`, `upperNatDensity_or_le`, `upperNatDensity_eq_zero_iff`, `dyadicOdd`, `card_dyadicOdd_le` |
| `Collatz/TaoWeakL2Pushforward.lean` | `syr_pushforward_dyadic_weakL2_bound` (and `TaoNaturalDensityCore.syr_pushforward_dyadic_bound` / `TaoWeakL2Pushforward`'s oscillation sum bound) |
| `Collatz/TaoFLLN.lean` | `collatzReachesLe`, `collatzFirstPassageTime`, `collatzFirstPassageTime_anti`, `collatzReachesLe_iff_reachesLe_stripTwos`, `syracuseCollatzSteps_eq_add_sum`, `syracuseCollatzSteps_add`, `collatzFirstPassageTime_le_add_syracuseCollatzSteps`, `add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime`, `syracuse_single_block_log_sandwich`, `syr_max_dev_dyadic_count_le`, `syracuse_partial_sum_flln_all_superpoly`, `tao_flln_uniform_trajectory_superpoly`, `tao_hitting_time_rpow_superpoly`, `tao_hitting_time_rpow_syracuse_superpoly`, `tao_hitting_time_rpow_collatz_superpoly`, `hasNatDensityOne_of_Icc2_log_saving` |
| `Collatz/LagariasWeissLaw.lean` | `tao_timed_cutoff_quant_natDensity`, `upperNatDensity_twoVal_ge_log_eq_zero`, `upperNatDensity_bad_upper_cutoff_le`, `lagarias_weiss_upper_natDensityOne`, `lagarias_weiss_joint_natDensityOne`, `lagarias_weiss_syracuse_natDensityOne`, `lagarias_weiss_collatz_natDensityOne` |
| Mathlib | `Real.exp_bound` (`Mathlib/Analysis/Complex/Exponential.lean:512`), `Real.add_one_le_exp`, `Real.log_le_log`, `Real.log_rpow` |

---

## §1. Shared Finite-Sum Engine

Both `Collatz/TaoCramerPeak.lean` and `Collatz/TaoBirkhoffErgodic.lean` share two short, completely elementary engine lemmas. (To keep the two target modules independent and zero-conflict, `dyadicOdd_syracuseVals_tv` is ~60 LOC and can either be placed in `TaoCramerPeak.lean` and imported by `TaoBirkhoffErgodic.lean`, or placed in its own ~120 LOC core section at the top of `TaoCramerPeak.lean` which `TaoBirkhoffErgodic.lean` imports.)

### Lemma 1.0 (`dyadicOdd_syracuseVals_tv`): Uniform Dyadic Odd TV Transfer to `geomTruncProb`

**Statement**:
Let `X n n' P : ℕ` satisfy `16 ≤ X`, `1 ≤ n`, `3 * n ≤ n'`, `n' ≤ P`, and `8 * 2 ^ n' ≤ X`. Then for **every** predicate `Q : List ℕ → Prop`,
$$\left|\frac{\#\{N \in \mathrm{dyadicOdd}\; X \mid Q(\mathrm{syracuseVals}\; n\; N)\}}{(\mathrm{dyadicOdd}\; X).\mathrm{card}} - \mathrm{geomTruncProb}\; n\; P\; Q\right| \;\le\; \frac{24 \cdot 2^{n'}}{X} + 2\left(\frac{8}{9}\right)^n + n\left(\frac{1}{2}\right)^P.$$

**Complete Proof (Pure `ℕ` + `TaoProp108.syracuseVals_tv_le_of_mod_two_pow_tv`)**:
1. Let `S := dyadicOdd X = (Finset.Ioc (X / 2) X).filter Odd` and `C_X := S.card`.
   - Since `16 ≤ X`, every `k ∈ Finset.Icc (X / 4 + 1) (X / 2 - 1)` gives `2 * k + 1 ∈ S`, and every `N ∈ S` maps injectively via `N ↦ (N - 1) / 2` into `Finset.Icc (X / 4) (X / 2)`.
   - Thus `(X : ℝ) / 4 - 1 ≤ (C_X : ℝ) ≤ (X : ℝ) / 4 + 1` (the upper bound is already `card_dyadicOdd_le X`). In particular, since `X ≥ 16`, `(X : ℝ) / 8 ≤ (C_X : ℝ)` (`C_X ≥ 2 > 0`).
2. Set `w (x : ℕ) : ℝ := 1 / (C_X : ℝ)`. Then `∀ x ∈ S, 0 ≤ w x`, `∑ x ∈ S, w x = 1`, and `∀ x ∈ S, Odd x`.
3. Let `q := 2 ^ n'`. Since `n' ≥ 3 * n ≥ 3`, `q ≥ 8` is even and `8 * q ≤ X`.
   For any odd residue `r < q`, let `c_r := (S.filter (fun N => N % q = r)).card`.
   - Notice `N ∈ S ∧ N % q = r` iff `N = m * q + r` with `X / 2 < m * q + r ≤ X` (automatically `Odd N` since `q` is even and `Odd r`).
   - Every `m ∈ Finset.Icc (X / 2 / q + 1) (X / q - 1)` satisfies `X / 2 < m * q ≤ m * q + r < (X / q) * q ≤ X`, so `m * q + r ∈ S.filter (· % q = r)`.
   - Conversely, every `N = m * q + r ∈ S.filter (· % q = r)` satisfies `X / 2 / q ≤ m ≤ X / q`.
   - Counting integers in both `Icc` intervals yields:
     $$\frac{X}{2 q} - 2 \;\le\; \left(\frac{X}{q} - 1\right) - \left(\frac{X / 2}{q} + 1\right) + 1 \;\le\; c_r \;\le\; \frac{X}{q} - \frac{X / 2}{q} + 1 \;\le\; \frac{X}{2 q} + 2.$$
   - Therefore `|(c_r : ℝ) - (X : ℝ) / (2 * q)| ≤ 2`.
4. Compare `c_r / C_X` with `2 / q = (2 : ℝ) ^ (-((n' : ℤ) - 1))`:
   $$\left|\frac{c_r}{C_X} - \frac{2}{q}\right| = \frac{\left|c_r - \frac{2}{q} C_X\right|}{C_X} \le \frac{\left|c_r - \frac{X}{2 q}\right| + \frac{2}{q}\left|C_X - \frac{X}{4}\right|}{X / 8} \le \frac{2 + \frac{2}{q} \cdot 1}{X / 8} \le \frac{3}{X / 8} = \frac{24}{X}$$
   (using `q ≥ 8 ⇒ 2 / q ≤ 1 / 4 < 1`).
5. Summing over the `q / 2 = 2^{n' - 1}` odd residues `r ∈ (Finset.range q).filter Odd`:
   $$D := \sum_{r \in (\mathrm{range}\, q).\mathrm{filter}\,\mathrm{Odd}} \left|\frac{c_r}{C_X} - 2^{-(n' - 1)}\right| \;\le\; \frac{q}{2} \cdot \frac{24}{X} = \frac{12 \cdot 2^{n'}}{X}.$$
6. Apply `TaoProp108.syracuseVals_tv_le_of_mod_two_pow_tv` to `(S, w, n, n', P, Q)`:
   $$2 D + 2 \left(\frac{8}{9}\right)^n + n \left(\frac{1}{2}\right)^P \;\le\; \frac{24 \cdot 2^{n'}}{X} + 2 \left(\frac{8}{9}\right)^n + n \left(\frac{1}{2}\right)^P. \qquad \square$$

*(Check of edge cases: `n ≥ 1 ⇒ n' ≥ 3 ⇒ q ≥ 8`; `8 * q ≤ X ⇒ X / q ≥ 8` so `X / q - 1` never underflows in `ℕ`; `C_X ≥ X / 8 ≥ 2 > 0`.)*

---

### Lemma 1.0b (`empFreq_tail_stability`): Universal `[0, 1]`-Bounded Counting-Function Tail Stability

**Statement**:
Let `c : ℕ → ℕ` satisfy `c 0 = 0` and `∀ t, c t ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1`. Then for all `1 ≤ t₁ ≤ t₂`,
$$\left|\frac{(c\; t_2 : \mathbb{R})}{(t_2 : \mathbb{R})} - \frac{(c\; t_1 : \mathbb{R})}{(t_1 : \mathbb{R})}\right| \;\le\; \frac{(t_2 - t_1 : \mathbb{R})}{(t_2 : \mathbb{R})}.$$

**Complete Proof (8 lines)**:
By induction on `t₂ - t₁`, `c t₁ ≤ c t₂ ≤ c t₁ + (t₂ - t₁)` and `c t₁ ≤ t₁`. Therefore:
1. Upper bound:
   $$\frac{c t_2}{t_2} - \frac{c t_1}{t_1} \le \frac{c t_1 + (t_2 - t_1)}{t_2} - \frac{c t_1}{t_1} = \frac{t_2 - t_1}{t_2} - c t_1 \frac{t_2 - t_1}{t_1 t_2} \le \frac{t_2 - t_1}{t_2}.$$
2. Lower bound:
   $$\frac{c t_1}{t_1} - \frac{c t_2}{t_2} \le \frac{c t_1}{t_1} - \frac{c t_1}{t_2} = \frac{c t_1}{t_1} \cdot \frac{t_2 - t_1}{t_2} \le \frac{t_2 - t_1}{t_2}$$
   since `0 ≤ c t₁ / t₁ ≤ 1`. Combine with `abs_le`. `□`

---

## §2. Theorem 1: Sharp Cramér–Lundberg Linear Peak-Excursion Law

**Target File**: `Collatz/TaoCramerPeak.lean` (~800–1,000 LOC).

### Lemma 1.1 (`collatz_peak_le_four_mul_syracuse_peak`): Deterministic Collatz-to-Syracuse Peak Transfer

**Statement**:
For all `n : ℕ` (`1 ≤ n`), `B : ℝ`, and `hr : reachesLe B (stripTwos n)`, let `N := stripTwos n` and `m_* := firstPassageTime B N`. Then for every `k ≤ collatzFirstPassageTime B n`:
- Either `collatzIter k n ≤ n`, OR
- `∃ j < m_*, collatzIter k n ≤ 4 * syracuseIter j N` (and in fact `collatzIter k n ≤ 3 * syracuseIter j N + 1`).

In particular, if `Λ ≥ 1` and `(collatzIter k n : ℝ) ≥ Λ * (n : ℝ)` for some `k ≤ collatzFirstPassageTime B n` (with strict inequality `n < Λ * n` when `Λ > 1`), then `∃ j < m_*, (Λ / 4) * (n : ℝ) ≤ (syracuseIter j N : ℝ)`.

**Complete Proof**:
1. Set `a := twoVal n`. By `TaoFLLN.collatzFirstPassageTime_le_add_syracuseCollatzSteps hn hr`, `k ≤ a + syracuseCollatzSteps m_* N`.
2. **Case 1 (`k ≤ a`)**: Since `n = 2^a * N`, induction on `k ≤ a` gives `collatzIter k n = 2^{a - k} * N ≤ 2^a * N = n`.
3. **Case 2 (`k = a + syracuseCollatzSteps m_* N`)**:
   - If `m_* = 0`: reduces to Case 1 (`k = a`).
   - If `m_* ≥ 1`: `collatzIter k n = syracuseIter m_* N` (by `collatzIter_add`, `collatzIter_twoVal`, `collatzIter_syracuseCollatzSteps`). Since `2^{v} * S^{m_*}(N) = 3 * S^{m_* - 1}(N) + 1` (`syracuseVal_mul_syracuseStep`) and `v ≥ 1` (`syracuseVal_pos_of_odd`), `S^{m_*}(N) ≤ 3 * S^{m_* - 1}(N) + 1 ≤ 4 * S^{m_* - 1}(N)` with `j := m_* - 1 < m_*`.
4. **Case 3 (`a < k < a + syracuseCollatzSteps m_* N`)**:
   Let `t := k - a`. Since `0 < t < syracuseCollatzSteps m_* N` and `j ↦ syracuseCollatzSteps j N` is strictly increasing from `0`, there exists a unique `j < m_*` such that
   `syracuseCollatzSteps j N ≤ t < syracuseCollatzSteps (j + 1) N = syracuseCollatzSteps j N + syracuseVal (S^j(N)) + 1`.
   Write `r := t - syracuseCollatzSteps j N ≤ syracuseVal (S^j(N))`.
   - If `r = 0`: `collatzIter k n = S^j(N) ≤ 4 * S^j(N)`.
   - If `r = r' + 1` (`r' < syracuseVal (S^j(N))`): `collatzIter k n = (3 * S^j(N) + 1) / 2^{r'} ≤ 3 * S^j(N) + 1 ≤ 4 * S^j(N)` (since `S^j(N) ≥ 1`, as `Odd (S^j(N))`). `□`

---

### Lemma 1.2 (`geomTrunc_doob_supermartingale_max_le`): Exact Finite-Sum Doob Maximal Inequality

**Statement**:
Define for `as : List ℕ`, `m : ℕ`:
`syrRatio (m : ℕ) (as : List ℕ) : ℝ := (3 : ℝ) ^ m / (2 : ℝ) ^ (as.take m).sum`.
Then for **ALL** `n P : ℕ` and **ALL** `u : ℝ` with `0 < u`,
$$\mathrm{geomTruncProb}\; n\; P\; \bigl(\mathrm{fun}\; as \Rightarrow \exists m \le n,\; u \le \mathrm{syrRatio}\; m\; as\bigr) \;\le\; \frac{1}{u}.$$

**Complete Proof (ZERO `MeasureTheory`, ZERO error term — Exact Favorable Truncation Sign!)**:
1. Unfold `geomTruncProb n P Q = ∑ t ∈ Finset.univ.filter (fun t : Fin n → Fin P => Q (List.ofFn (fun i => (t i).val + 1))), geomTupleWeight t`.
   For `t : Fin n → Fin P` and `m ≤ n`, define:
   $$M_m(t) := \frac{3^m}{2^{\sum_{i : \mathrm{Fin}\, n,\; i.1 < m} ((t\, i).1 + 1)}} = \mathrm{syrRatio}\; m\; (\mathrm{List.ofFn}\; (\mathrm{fun}\; i \Rightarrow (t\, i).1 + 1)).$$
   Let `B := Finset.univ.filter (fun t : Fin n → Fin P => ∃ m ≤ n, u ≤ M_m(t))`.
2. **Minimal-hitting-time disjoint partition**: For each `m ∈ Finset.range (n + 1)`, define
   $$B_m := \mathrm{Finset.univ.filter}\;\bigl(\mathrm{fun}\; t \Rightarrow u \le M_m(t) \;\wedge\; \forall k < m,\; M_k(t) < u\bigr).$$
   The sets `{B_m : m ≤ n}` are pairwise disjoint and `⋃_{m ≤ n} B_m = B` (taking the `Nat.find` of `∃ m ≤ n, u ≤ M_m(t)`).
3. **One-step truncated supermartingale identity & critical favorable sign**:
   For any `P : ℕ`:
   - Single-step probability mass:
     $$p_P := \sum_{a : \mathrm{Fin}\, P} \left(\frac{1}{2}\right)^{a.1 + 1} = 1 - \left(\frac{1}{2}\right)^P.$$
   - Single-step martingale factor:
     $$q_P := \sum_{a : \mathrm{Fin}\, P} \left(\frac{1}{2}\right)^{a.1 + 1} \cdot \frac{3}{2^{a.1 + 1}} = 3 \sum_{a = 0}^{P - 1} \left(\frac{1}{4}\right)^{a + 1} = 1 - \left(\frac{1}{4}\right)^P.$$
   - **CRITICAL FAVORABLE SIGN**: Because `(1/4)^P ≤ (1/2)^P` for ALL `P : ℕ`, we have
     $$0 \;\le\; p_P = 1 - 2^{-P} \;\le\; 1 - 4^{-P} = q_P \;\le\; 1!!$$
     *(Truncation only HELPS the Doob inequality — we lose zero probability mass and introduce zero truncation error!)*
4. **Coordinate split at `m ≤ n`**:
   Using the equivalence `e_m : (Fin m → Fin P) × (Fin (n - m) → Fin P) ≃ (Fin n → Fin P)` (`Fin.append` / `finSumFinEquiv` composed with `finCongr (by omega : m + (n - m) = n)`):
   - Membership `t ∈ B_m` and the value `M_m(t)` depend **ONLY** on the prefix `t_1 : Fin m → Fin P` (say `t_1 ∈ B'_m`, `M_m(t) = M'_m(t_1)`).
   - Weight factorizes: `geomTupleWeight (e_m (t_1, t_2)) = geomTupleWeight t_1 * geomTupleWeight t_2`.
   - Ratio factorizes: `M_n(e_m (t_1, t_2)) = M'_m(t_1) * M'_{n - m}(t_2)`.
   Therefore, for each `m ≤ n`:
   $$u \sum_{t \in B_m} \mathrm{geomTupleWeight}(t) \;\le\; \sum_{t \in B_m} \mathrm{geomTupleWeight}(t)\, M_m(t)$$
   $$= \left(\sum_{t_1 \in B'_m} \mathrm{geomTupleWeight}(t_1)\, M'_m(t_1)\right) \cdot \underbrace{\left(\sum_{t_2 : \mathrm{Fin}(n - m) \to \mathrm{Fin}\, P} \mathrm{geomTupleWeight}(t_2)\right)}_{= p_P^{n - m}}$$
   $$\le \left(\sum_{t_1 \in B'_m} \mathrm{geomTupleWeight}(t_1)\, M'_m(t_1)\right) \cdot \underbrace{q_P^{n - m}}_{= \sum_{t_2} \mathrm{geomTupleWeight}(t_2)\, M'_{n - m}(t_2)}$$
   $$= \sum_{t \in B_m} \mathrm{geomTupleWeight}(t)\, M_n(t).$$
5. **Sum over disjoint `m ∈ Finset.range (n + 1)`**:
   $$u \sum_{t \in B} \mathrm{geomTupleWeight}(t) = \sum_{m = 0}^{n} u \sum_{t \in B_m} \mathrm{geomTupleWeight}(t) \le \sum_{m = 0}^{n} \sum_{t \in B_m} \mathrm{geomTupleWeight}(t)\, M_n(t)$$
   $$= \sum_{t \in B} \mathrm{geomTupleWeight}(t)\, M_n(t) \le \sum_{t : \mathrm{Fin}\, n \to \mathrm{Fin}\, P} \mathrm{geomTupleWeight}(t)\, M_n(t) = q_P^n = \left(1 - 4^{-P}\right)^n \le 1.$$
   Dividing by `u > 0` completes the proof. `□`

---

### Lemma 1.3 (`syracuseIter_lt_ratio_add_one_mul`): Single-Block Affine Comparison on `dyadicOdd Y`

**Statement**:
Let `Y : ℕ` (`8 ≤ Y`), `N ∈ dyadicOdd Y`, and `m ≤ ⌊(Real.log (Y : ℝ) / Real.log 2) / 5⌋₊`. Then:
1. `(3 : ℝ) ^ m < (N : ℝ)`, and
2. `(syracuseIter m N : ℝ) < (syrRatio m (syracuseVals m N) + 1) * (N : ℝ)`.

**Complete Proof**:
1. From `m ≤ ⌊(log Y / log 2) / 5⌋₊`, `(5 * m : ℝ) ≤ log Y / log 2`, hence `(2 : ℝ) ^ (5 * m) ≤ (Y : ℝ)`.
2. Since `27 ≤ 32`:
   `((3 : ℝ) ^ m) ^ 3 = (27 : ℝ) ^ m ≤ (32 : ℝ) ^ m = (2 : ℝ) ^ (5 * m) ≤ (Y : ℝ)`.
   Since `8 ≤ Y`, `(Y : ℝ) ≤ ((Y : ℝ) / 2) ^ 3` (as `8 ≤ Y^2`). Taking cube roots (monotonicity of `x ↦ x^3` on `ℝ≥0`) gives `(3 : ℝ) ^ m ≤ (Y : ℝ) / 2 < (N : ℝ)` (using `N ∈ dyadicOdd Y ⇒ Y / 2 < N`).
3. By `TaoSection2.syracuseIter_affine_eq m N` and `TaoSection2.syrAffineConst_lt`:
   `2 ^ S_m * syracuseIter m N = 3 ^ m * N + syrAffineConst (syracuseVals m N) < 3 ^ m * N + 3 ^ m * 2 ^ S_m`.
   Dividing by `2 ^ S_m > 0`:
   `(syracuseIter m N : ℝ) < syrRatio m (syracuseVals m N) * N + 3 ^ m < (syrRatio m (syracuseVals m N) + 1) * N`. `□`

---

### Theorem 1A (`tao_cramer_peak_rpow_superpoly` & `tao_cramer_peak_rpow_syracuse_superpoly`): Uniform-in-`Λ` Cramér–Lundberg Law up to `n^ε`

**Statements**:
For every `ε : ℝ` (`0 < ε`, `ε < 1`) and `A : ℕ`:
1. **Collatz peak (`8 / Λ`)**: There exists `C > 0` (**independent of `Λ`**) such that for ALL `Λ > 0` and ALL `X ≥ 2`:
   $$\frac{\#\left\{n \in \mathrm{Icc}\; 1\; X \;\middle|\; \neg\left(\mathrm{collatzReachesLe}\; (n^\varepsilon)\; n \;\wedge\; \forall k \le \mathrm{collatzFirstPassageTime}\; (n^\varepsilon)\; n,\; (\mathrm{collatzIter}\; k\; n : \mathbb{R}) < \Lambda \cdot n\right)\right\}}{X} \;\le\; \frac{8}{\Lambda} + \frac{C}{(\log X)^A}.$$
2. **Syracuse peak (`2 / Λ`, hence also `≤ 4 / Λ`)**: There exists `C > 0` (**independent of `Λ`**) such that for ALL `Λ > 0` and ALL `X ≥ 2`:
   $$\frac{\#\left\{n \in \mathrm{Icc}\; 1\; X \;\middle|\; \neg\left(\mathrm{reachesLe}\; (n^\varepsilon)\; (\mathrm{stripTwos}\; n) \;\wedge\; \forall j \le \mathrm{firstPassageTime}\; (n^\varepsilon)\; (\mathrm{stripTwos}\; n),\; (\mathrm{syracuseIter}\; j\; (\mathrm{stripTwos}\; n) : \mathbb{R}) < \Lambda \cdot n\right)\right\}}{X} \;\le\; \frac{2}{\Lambda} + \frac{C}{(\log X)^A}.$$

**Complete Proof (Single-Block Doob + FLLN Split — ZERO Multi-Block Iteration Needed!)**:
Fix `ε ∈ (0, 1)` and `A : ℕ`.
1. **Auxiliary FLLN & `twoVal` exception set (completely independent of `Λ`)**:
   Set `δ_0 := min (1 / 96 : ℝ) (ε / 8) > 0`.
   - Invoke `TaoFLLN.tao_flln_uniform_trajectory_superpoly` at `(ε / 2, δ_0, A)` to obtain `C_flln > 0`.
   - Invoke `TaoFLLN.syracuse_partial_sum_flln_all_superpoly` at `(1 / 2, 1, A)` to obtain `C_tv > 0` bounding `{n ∈ Icc 2 X | ¬ (√X ≤ n ∧ twoVal n ≤ (A + 1) * (log (log X) / log 2) + 1)}`.
   - Choose `X_1(ε, A) ≥ max (2 ^ 384) 16` sufficiently large (depending **only** on `ε, A`, NOT on `Λ`) so that for all `X ≥ X_1`:
     (i) `log (√X) ≥ max (4 * log (4/3) / ε) 100`;
     (ii) `a_0(X) := ⌊((A + 1 : ℕ) : ℝ) * (log (log X) / log 2) + 1⌋₊ + 1` satisfies `2 ^ a_0(X) ≤ X ^ (1 / 6)` (so `n ≥ √X` and `twoVal n < a_0(X)` implies `N := stripTwos n = n / 2^{twoVal n} ≥ X^{1/2 - 1/6} = X^{1/3} ≥ 2^{128}`);
     (iii) For all `Y ≥ X^{1/3}`, setting `n_0(Y) := ⌊(log Y / log 2) / 5⌋₊`, `n'(Y) := 3 * n_0(Y)`, `P(Y) := 3 * n_0(Y)`:
       - `n_0(Y) ≥ 1`, `8 * 2^{n'(Y)} ≤ 8 * Y^{3/5} ≤ Y`, and
       - `err(Y) := 24 * 2^{n'(Y)} / Y + 2 * (8/9)^{n_0(Y)} + n_0(Y) * (1/2)^{3 * n_0(Y)} ≤ 1 / (log X)^A`
         *(since `2^{n'(Y)} / Y ≤ Y^{-2/5} ≤ X^{-2/15}` and `n_0(Y) ≥ (log X) / (15 log 2) - 1 ≥ (1/12) log X`, every term decays faster than any power of `log X`!)*.
2. **Trivial regimes**:
   - If `X < X_1(ε, A)`: take `C ≥ (log X_1)^A + C_flln + C_tv + 1`, so `C / (log X)^A ≥ 1 ≥ LHS`.
   - If `0 < Λ < 8` (for Collatz; or `0 < Λ < 2` for Syracuse): `8 / Λ > 1 ≥ LHS` (resp. `2 / Λ > 1 ≥ LHS`).
3. **Main regime (`X ≥ X_1(ε, A)` and `Λ ≥ 8`)**:
   - Note `n = 1` is NOT an exception: `collatzReachesLe (1^ε) 1` holds with `τ = 0` and `collatzIter 0 1 = 1 < 8 * 1 ≤ Λ * 1`.
   - Let `Good(n)` be the conjunction of the FLLN uniform trajectory event at `(ε/2, δ_0)` AND `√X ≤ n ∧ twoVal n < a_0(X)`.
     By step 1, `# {n ∈ Icc 2 X | ¬ Good(n)} ≤ (C_flln + C_tv) * X / (log X)^A`.
   - Now take ANY `n ∈ Icc 2 X` satisfying `Good(n)`. Let `a := twoVal n < a_0(X)` and `N := stripTwos n ≥ X^{1/3}`.
     Let `T_{ε/2}(n) := ⌊((1 - ε/2) / log(4/3)) * log n⌋₊`.
     * **Hitting time bound**: At `m = T_{ε/2}(n)`, `Good(n)` gives
       `log(S^m N) / log n < ε/2 + log(4/3) / log n + δ_0 ≤ ε/2 + ε/4 + ε/8 = (7/8) ε < ε`,
       so `S^m(N) < n^ε`. Thus `reachesLe (n^ε) N`, `collatzReachesLe (n^ε) n` (by `collatzReachesLe_iff_reachesLe_stripTwos`), and `m_* := firstPassageTime (n^ε) N ≤ T_{ε/2}(n)`.
     * **Dyadic block placement**: Define the halving chain `Y_{a, 0} := X / 2^a`, `Y_{a, j + 1} := Y_{a, j} / 2`. Since `N ≤ X / 2^a = Y_{a, 0}` and `N ≥ X^{1/3}`, there exists a unique `j` with `N ∈ dyadicOdd Y_{a, j}`, and automatically `Y_{a, j} ≥ N ≥ X^{1/3}`.
     * **Regime II (`n_0(Y_{a, j}) < m ≤ m_*`)**: Since `m ≥ n_0(Y_{a, j}) + 1 > (log Y_{a, j}) / (5 log 2) ≥ (1/3) log n / (5 · 7/10) = (2/21) log n` and `log(4/3) > 1/4` and `δ_0 ≤ 1/96`:
       $$\frac{\log S^m(N)}{\log n} < 1 - \frac{\log(4/3)}{\log n} m + \delta_0 < 1 - \frac{1}{4} \cdot \frac{2}{21} + \frac{1}{96} < 1 - \frac{1}{48} + \frac{1}{96} = \frac{95}{96}.$$
       Hence `S^m(N) < n^{95/96}`, and since `n ≥ √X ≥ 2^{192} = 4^{96}`, **`4 * S^m(N) < 4 * n^{95/96} ≤ n < Λ * n`**!
     * **Regime I (`0 ≤ m ≤ n_0(Y_{a, j})`)**: Suppose `n` violates the Collatz peak bound, i.e., `∃ k ≤ collatzFirstPassageTime (n^ε) n, collatzIter k n ≥ Λ * n`.
       By Lemma 1.1 (since `n < Λ * n`), `∃ j_0 < m_*, 4 * S^{j_0}(N) ≥ Λ * n`.
       By Regime II above, we CANNOT have `j_0 > n_0(Y_{a, j})`, so `j_0 ≤ n_0(Y_{a, j})`.
       By Lemma 1.3 (since `N ∈ dyadicOdd Y_{a, j}` and `N ≤ n`):
       `(Λ / 4) * N ≤ (Λ / 4) * n ≤ S^{j_0}(N) < (syrRatio j_0 (syracuseVals j_0 N) + 1) * N`,
       hence `syrRatio j_0 (syracuseVals j_0 N) > Λ / 4 - 1 ≥ Λ / 8` (using `Λ ≥ 8`)!
       *(For the Syracuse version with `Λ ≥ 2`: `S^{j_0}(N) ≥ Λ n ≥ Λ N ⇒ syrRatio j_0 (...) > Λ - 1 ≥ Λ / 2`!)*
   - **Exact pairwise-disjoint dyadic block summation**:
     For each `(a, j)` with `a < a_0(X)` and `Y_{a, j} ≥ X^{1/3}`, apply Lemma 1.0 (`dyadicOdd_syracuseVals_tv`) + Lemma 1.2 (`geomTrunc_doob_supermartingale_max_le` at `u = Λ / 8`):
     $$\#\bigl\{N \in \mathrm{dyadicOdd}\; Y_{a, j} \mid \exists m \le n_0(Y_{a, j}),\; \mathrm{syrRatio}\; m\; (\mathrm{syracuseVals}\; n_0(Y_{a, j})\; N) \ge \Lambda / 8\bigr\}$$
     $$\le \left(\frac{8}{\Lambda} + \mathrm{err}(Y_{a, j})\right) \cdot (\mathrm{dyadicOdd}\; Y_{a, j}).\mathrm{card} \;\le\; \left(\frac{8}{\Lambda} + \frac{1}{(\log X)^A}\right) \cdot (\mathrm{dyadicOdd}\; Y_{a, j}).\mathrm{card}.$$
     Because the images `{2^a * N | N ∈ dyadicOdd Y_{a, j}}` are **pairwise disjoint subsets of `Finset.Icc 1 X`** (different `a` have distinct `twoVal`; for fixed `a`, `(Y_{a, j}/2, Y_{a, j}]` are disjoint),
     $$\sum_{a < a_0(X)} \sum_{j : Y_{a, j} \ge X^{1/3}} (\mathrm{dyadicOdd}\; Y_{a, j}).\mathrm{card} \;\le\; X.$$
     Adding the `¬ Good(n)` count and dividing by `X` yields:
     $$\frac{\#(\text{bad} \cap \mathrm{Icc}\; 1\; X)}{X} \;\le\; \frac{8}{\Lambda} + \frac{C_{\mathrm{flln}} + C_{\mathrm{tv}} + 1}{(\log X)^A}.$$
     Setting `C := max ((log X_1)^A) (C_flln + C_tv + 1)` — **completely independent of `Λ`** — finishes the proof! `□`

---

### Lemma 1.4 (`collatz_post_rpow_peak_lt_self`): 5-Line Post-`n^{1/8}` Deterministic Peak Bound

**Statement**:
Let `n ≥ 1024`, `N := stripTwos n`, `B : ℝ`, `Λ ≥ 1`. Suppose:
1. `reachesLe (n^{1/8}) N`, `collatzReachesLe (n^{1/8}) n`, and `∀ k ≤ collatzFirstPassageTime (n^{1/8}) n, (collatzIter k n : ℝ) < Λ * n`;
2. `(firstPassageTime (n^{1/8}) N : ℝ) / Real.log n > (7 / 8) / Real.log (4 / 3) - 1 / 100`;
3. `reachesLe B N`, `collatzReachesLe B n`, and `(firstPassageTime B N : ℝ) / Real.log n < 1 / Real.log (4 / 3) + 1 / 100`.

Then `∀ k ≤ collatzFirstPassageTime B n, (collatzIter k n : ℝ) < Λ * n`.
*(And the analogous Syracuse statement holds verbatim for `∀ j ≤ firstPassageTime B N, (syracuseIter j N : ℝ) < Λ * n`.)*

**Complete Proof**:
1. **Elementary Syracuse growth lemma (`syracuseIter_le_pow_two_mul`)**: For any `Odd M`, `2 ^ syracuseVal M ≥ 2` (`syracuseVal_pos_of_odd`), so `syracuseStep M = (3 M + 1) / 2^{syracuseVal M} ≤ (3 M + 1) / 2 ≤ 2 M` (as `M ≥ 1`). By induction on `d` (since `syracuseIter` preserves oddness), `∀ d, syracuseIter d M ≤ 2 ^ d * M`.
2. **Case A (`(n : ℝ) ^ (1 / 8) ≤ B`)**: By `TaoFLLN.collatzFirstPassageTime_anti`, `collatzFirstPassageTime B n ≤ collatzFirstPassageTime (n^{1/8}) n`, so hypothesis (1) applies directly!
3. **Case B (`B < (n : ℝ) ^ (1 / 8)`)**:
   Set `m_* := firstPassageTime (n^{1/8}) N` and `m_B := firstPassageTime B N`. By `firstPassageTime_anti`, `m_* ≤ m_B`, and subtracting (2) from (3):
   $$(m_B - m_* : \mathbb{R}) < \left(\frac{1 / 8}{\log(4/3)} + \frac{2}{100}\right) \log n < \left(\frac{1}{2} + \frac{2}{100}\right) \log n < \frac{3}{5} \log n$$
   (using `log (4/3) > 1/4`).
   Now take any `k ≤ collatzFirstPassageTime B n`:
   - **Subcase B1 (`k ≤ collatzFirstPassageTime (n^{1/8}) n`)**: Direct from (1).
   - **Subcase B2 (`collatzFirstPassageTime (n^{1/8}) n < k ≤ twoVal n + syracuseCollatzSteps m_* N`)**:
     * If `m_* = 0`: `k ≤ twoVal n`, so `collatzIter k n ≤ n < Λ * n` (or if `Λ = 1`, wait: `collatzFirstPassageTime (n^{1/8}) n < k ≤ twoVal n` implies `k ≥ 1`, so `collatzIter k n ≤ n / 2 < n ≤ Λ * n`!).
     * If `m_* ≥ 1`: by `TaoFLLN.add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime`,
       `a + syracuseCollatzSteps (m_* - 1) N < collatzFirstPassageTime (n^{1/8}) n < k ≤ a + syracuseCollatzSteps m_* N`.
       Every step in `(a + syracuseCollatzSteps (m_* - 1) N, a + syracuseCollatzSteps m_* N]` is a pure halving of `3 S^{m_* - 1}(N) + 1`, so `collatzIter k n` is strictly decreasing on this range; hence
       `collatzIter k n < collatzIter (collatzFirstPassageTime (n^{1/8}) n) n ≤ n^{1/8} < n ≤ Λ * n`!
   - **Subcase B3 (`twoVal n + syracuseCollatzSteps m_* N < k ≤ collatzFirstPassageTime B n ≤ twoVal n + syracuseCollatzSteps m_B N`)**:
     * If `k = twoVal n + syracuseCollatzSteps m_B N`: `collatzIter k n = S^{m_B}(N) ≤ B < n^{1/8} < n ≤ Λ * n`.
     * Otherwise, `k` lies in block `j` with `m_* ≤ j < m_B` (`d := j - m_* < m_B - m_*`), so as in Lemma 1.1:
       `collatzIter k n ≤ 4 * S^j(N) = 4 * syracuseIter d (S^{m_*}(N)) ≤ 4 * 2 ^ d * S^{m_*}(N) ≤ 4 * 2^{(3/5) log n} * n^{1/8} = 4 * n^{(3/5) log 2 + 1/8}`.
       Since `log 2 < 7/10`, `(3/5) log 2 + 1/8 < 42/100 + 125/1000 = 0.545 < 3/5`, so for `n ≥ 1024 = 2^{10}` (`n^{2/5} ≥ 2^4 = 16 > 4`):
       `collatzIter k n < 4 * n^{3/5} < n ≤ Λ * n`! `□`

*(Critical edge case checked: `n ≥ 1024` handles `4 * n^{3/5} < n` AND `Λ = 1` works strictly in Subcases B2/B3 too because `k > collatzFirstPassageTime (n^{1/8}) n` forces strict `< n`!)*

---

### Theorem 1B (`tao_cramer_peak_cutoff_quant_natDensity`) & Theorem 1C (`tao_linear_peak_natDensityOne`)

**Theorem 1B Statement**:
For every `η > 0`, there exist `K > 0` and `N_* : ℕ` (`3 ≤ N_*`, **both independent of `Λ`**) such that for ALL `N₀ ≥ N_*` and ALL `Λ > 0`:
$$\mathrm{upperNatDensity}\!\left(\mathrm{fun}\; n \Rightarrow \neg\left(\mathrm{collatzReachesLe}\; (N_0 : \mathbb{R})\; n \;\wedge\; \forall k \le \mathrm{collatzFirstPassageTime}\; (N_0 : \mathbb{R})\; n,\; (\mathrm{collatzIter}\; k\; n : \mathbb{R}) < \Lambda \cdot n\right)\right)$$
$$\le\; \frac{8}{\Lambda} + K \cdot (\mathrm{Real.log}\; (N_0 : \mathbb{R}))^{-(1/10) + \eta}.$$

**Proof of Theorem 1B (15 lines)**:
1. Apply `LagariasWeissLaw.tao_timed_cutoff_quant_natDensity hη` at fixed `δ := 1 / 100` to obtain `K_0 > 0` and `N_* ≥ 3` (independent of `Λ`), and set `K := 2 * K_0`.
2. If `0 < Λ < 8`, `8 / Λ > 1 ≥ upperNatDensity (...)` (`upperNatDensity_le_one`).
3. Assume `Λ ≥ 8` and `N₀ ≥ N_*`. By Lemma 1.4 (`n ≥ 1024`), every `n ≥ 1024` failing the `N₀`-peak predicate lies in `E_1 ∪ E_2 ∪ E_3`, where:
   - `E_1 := {n | ¬ (collatzReachesLe (n^{1/8}) n ∧ ∀ k ≤ collatzFirstPassageTime (n^{1/8}) n, collatzIter k n < Λ n)}`. By Theorem 1A at `(1/8, A := 1)` + `upperNatDensity_le_of_eventually` (since `C_{1/8, 1} / log X → 0`), `upperNatDensity E_1 ≤ 8 / Λ`.
   - `E_2 := {n | ¬ (reachesLe (n^{1/8}) (stripTwos n) ∧ (firstPassageTime (n^{1/8}) (stripTwos n) : ℝ) / log n > (7/8)/log(4/3) - 1/100)}`. By `TaoFLLN.tao_hitting_time_rpow_syracuse_superpoly` (`ε = 1/8, δ = 1/100, A = 1`) + `hasNatDensityOne_of_Icc2_log_saving`, `upperNatDensity E_2 = 0`.
   - `E_3 := {n | ¬ (reachesLe N₀ (stripTwos n) ∧ collatzReachesLe N₀ n ∧ (firstPassageTime N₀ (stripTwos n) : ℝ) / log n < 1/log(4/3) + 1/100)}`. By `LagariasWeissLaw.upperNatDensity_bad_upper_cutoff_le` (`δ = 1/100`), `upperNatDensity E_3 ≤ 2 * K_0 * (log N₀)^{-1/10 + η}`.
4. By `upperNatDensity_mono_eventually` (`n ≥ 1024`) and `upperNatDensity_or_le`, `upperNatDensity E ≤ 8 / Λ + 0 + K * (log N₀)^{-1/10 + η}`. `□`

**Theorem 1C Statement (`tao_linear_peak_natDensityOne`)**:
For **EVERY** `f : ℕ → ℝ` with `Filter.Tendsto f Filter.atTop Filter.atTop` (**NO `o(n^ε)` assumption!**) and **EVERY** `g : ℕ → ℝ` with `Filter.Tendsto g Filter.atTop Filter.atTop`:
$$\mathrm{HasNatDensityOne}\!\left(\mathrm{fun}\; n \Rightarrow \mathrm{collatzReachesLe}\; (f\; n)\; n \;\wedge\; \forall k \le \mathrm{collatzFirstPassageTime}\; (f\; n)\; n,\; (\mathrm{collatzIter}\; k\; n : \mathbb{R}) < g\; n \cdot (n : \mathbb{R})\right).$$

**Proof of Theorem 1C (12 lines)**:
It suffices (`upperNatDensity_eq_zero_iff`) to show `upperNatDensity E_bad ≤ ε` for every `ε > 0`.
Fix `ε > 0`:
1. Choose `Λ := max 8 (16 / ε)` so `8 / Λ ≤ ε / 2`.
2. Choose `N₀ ≥ N_*` (from Theorem 1B at `η = 1 / 20`) large enough that `K * (log N₀)^{-1/20} ≤ ε / 2`.
3. Since `f → +∞` and `g → +∞`, there exists `M : ℕ` such that for all `n ≥ M`, `(N₀ : ℝ) ≤ f n` AND `Λ ≤ g n`.
4. For every `n ≥ M`: if `collatzReachesLe N₀ n` and `∀ k ≤ collatzFirstPassageTime N₀ n, collatzIter k n < Λ n`, then:
   - `collatzReachesLe (f n) n` (since `N₀ ≤ f n`),
   - `collatzFirstPassageTime (f n) n ≤ collatzFirstPassageTime N₀ n` (`collatzFirstPassageTime_anti`),
   - hence `∀ k ≤ collatzFirstPassageTime (f n) n, collatzIter k n < Λ n ≤ g n * n`!
5. By `upperNatDensity_mono_eventually` (`n ≥ M`) and Theorem 1B:
   `upperNatDensity E_bad ≤ 8 / Λ + K * (log N₀)^{-1/20} ≤ ε / 2 + ε / 2 = ε`. `□`

**Corollary 1C-AP (`tao_linear_peak_ap_natDensityOne`)**:
For all `a ≥ 1`, `b : ℕ`, `f → +∞`, `g → +∞`, replacing `n` by `a * n + b` in Theorem 1C (using `f_tilde m := f ((m - b) / a)` and `g_tilde m := g ((m - b) / a)` plus `upperNatDensity (fun n => P (a * n + b)) ≤ a * upperNatDensity P`) gives `HasNatDensityOne` along every arithmetic progression `a * n + b`!

---

## §3. Theorem 2: Individual-Orbit `Geom(1/2)` Cylinder Law & Exact `3`-Adic `syrMeasure` Birkhoff Equidistribution

**Target File**: `Collatz/TaoBirkhoffErgodic.lean` (~1,100–1,300 LOC, importing `Collatz.TaoCramerPeak` or duplicating only Lemma 1.0 + 1.0b if kept independent).

### Exact Definitions & Additivity (Zero Boundary Overlap!)

```lean
/-- Number of starting positions `j < m` along the Syracuse orbit of `N` whose length-`w.length`
valuation block equals `w`. -/
def cylCount (w : List ℕ) (m N : ℕ) : ℕ :=
  ((Finset.range m).filter (fun j => syracuseVals w.length (syracuseIter j N) = w)).card

/-- Geometric weight `p_w = (1 / 2)^(w.sum)` of a positive valuation word `w`. -/
noncomputable def cylWeight (w : List ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ w.sum

/-- List-level cylinder counter on an explicit valuation list `as : List ℕ`. -/
def listCylCount (w : List ℕ) (m : ℕ) (as : List ℕ) : ℕ :=
  ((Finset.range m).filter (fun j => (as.drop j).take w.length = w)).card
```

**Elementary exact properties (all 3–8 lines)**:
1. **Exact additivity (`cylCount_add`)**:
   $$\mathrm{cylCount}\; w\; (a + b)\; N \;=\; \mathrm{cylCount}\; w\; a\; N + \mathrm{cylCount}\; w\; b\; (\mathrm{syracuseIter}\; a\; N).$$
   *(Proof: partition `Finset.range (a + b)` into `Finset.range a` and `(Finset.range b).map (addLeftEmbedding a)`, rewriting `syracuseIter (a + j) N = syracuseIter j (syracuseIter a N)` via `Function.iterate_add_apply`! Exact — ZERO boundary loss!)*
2. **Prefix locality (`cylCount_eq_listCylCount`)**: For all `j ≤ n`,
   $$\mathrm{cylCount}\; w\; j\; N \;=\; \mathrm{listCylCount}\; w\; j\; (\mathrm{syracuseVals}\; (n + w.\mathrm{length})\; N).$$
   *(Proof: for `i < j ≤ n`, `((syracuseVals (n + L) N).drop i).take L = (syracuseVals (n + L - i) (syracuseIter i N)).take L = syracuseVals L (syracuseIter i N)` using `syracuseVals_drop` and `syracuseVals_take` from `TaoProp108`!)*
3. **Unit increments**: `cylCount w 0 N = 0` and `cylCount w t N ≤ cylCount w (t + 1) N ≤ cylCount w t N + 1` (so Lemma 1.0b applies directly!).

---

### Lemma 2.1 (`geomTrunc_cylCount_chernoff` & `geomTrunc_cylCount_max_chernoff`): Exact Finite-Sum `L`-Strided MGF & Chernoff Bound

**Statement**:
Let `w : List ℕ` satisfy `L := w.length ≥ 1` and `∀ v ∈ w, 1 ≤ v`. Set `M_w := w.foldl max 0`.
Then for ALL `n P : ℕ` with `L ≤ n` and `M_w ≤ P`, ALL `j ≤ n`, and ALL `t > 0`:
$$\mathrm{geomTruncProb}\; (n + L)\; P\; \bigl(\mathrm{fun}\; as \Rightarrow t \le |(\mathrm{listCylCount}\; w\; j\; as : \mathbb{R}) - \mathrm{cylWeight}\; w \cdot (j : \mathbb{R})|\bigr) \;\le\; 2 L \cdot \exp\!\left(-\frac{t^2}{8 L n}\right).$$
Consequently, by union bound over `j ∈ Finset.Icc 1 n` (since `j = 0` gives `|0 - 0| = 0 < t`), for ALL `C > 0`:
$$\mathrm{geomTruncProb}\; (n + L)\; P\; \bigl(\mathrm{fun}\; as \Rightarrow \exists j \le n,\; C \sqrt{n} < |(\mathrm{listCylCount}\; w\; j\; as : \mathbb{R}) - \mathrm{cylWeight}\; w \cdot (j : \mathbb{R})|\bigr) \;\le\; 2 L n \cdot \exp\!\left(-\frac{C^2}{8 L}\right).$$

**Complete Proof (Zero `MeasureTheory`, Zero Linear Tail!)**:
1. **3-line Mathlib bound `exp_sub_one_le_add_sq`**: For all `x : ℝ` with `|x| ≤ 1`,
   `Real.exp x - 1 ≤ x + x ^ 2`.
   *(Proof: `Real.exp_bound (n := 2) hx` gives `|Real.exp x - (1 + x)| ≤ |x|^2 * ((2 + 1) / (2! * 2)) = (3/4) x^2 ≤ x^2`!)*
2. **Exact target tuple `b_w : Fin L → Fin P`**:
   Since `∀ v ∈ w, 1 ≤ v ≤ M_w ≤ P`, define `b_w (i : Fin L) : Fin P := ⟨w.get i - 1, by ...⟩`.
   Then `List.ofFn (fun i => (b_w i).val + 1) = w`, and `geomTupleWeight b_w = (1/2)^{w.sum} = cylWeight w =: p_w ∈ (0, 1]`.
3. **One-block MGF (`single_block_mgf_le`)**: For ALL `λ : ℝ` with `|λ| ≤ 1`:
   $$\sum_{b : \mathrm{Fin}\, L \to \mathrm{Fin}\, P} \mathrm{geomTupleWeight}(b) \cdot \exp(\lambda \cdot \mathbf{1}_{b = b_w}) = (1 - 2^{-P})^L + p_w (e^\lambda - 1)$$
   $$\le 1 + p_w (\lambda + \lambda^2) \le 1 + p_w \lambda + \lambda^2 \le \exp(p_w \lambda + \lambda^2).$$
   *(Every step holds identically for BOTH `λ > 0` and `λ < 0`!)*
4. **`L`-strided disjoint-block factorization**:
   Fix `j ≤ n` and stride `s : Fin L`. Let `K_s := ((Finset.range j).filter (fun i => i % L = s.val)).card`, so `∑_{s : Fin L} K_s = j`.
   Notice that the `K_s` starting indices `{s.val + q * L | q < K_s}` satisfy `s.val + q * L + L ≤ j - 1 + L < n + L`, and their `L`-length coordinate intervals `[s + q L, s + q L + L)` are **pairwise disjoint** subsets of `Fin (n + L)`!
   Let `X_{s, q}(t) := if (∀ r : Fin L, t ⟨s + q * L + r, _⟩ = b_w r) then 1 else 0` and `Y_s(t) := ∑_{q : Fin K_s} X_{s, q}(t)`.
   Then `listCylCount w j (List.ofFn (fun i => (t i).1 + 1)) = ∑_{s : Fin L} Y_s(t)`.
   Partitioning `Fin (n + L)` into the `K_s` disjoint `L`-blocks plus the `(n + L) - K_s * L` complementary coordinates via `Fintype.sum_equiv`:
   $$\sum_{t : \mathrm{Fin}(n + L) \to \mathrm{Fin}\, P} \mathrm{geomTupleWeight}(t) \cdot \exp(\lambda (Y_s(t) - K_s p_w))$$
   $$= (1 - 2^{-P})^{(n + L) - K_s L} \cdot \left(e^{-\lambda p_w} \sum_{b : \mathrm{Fin}\, L \to \mathrm{Fin}\, P} \mathrm{geomTupleWeight}(b) \exp(\lambda \mathbf{1}_{b = b_w})\right)^{K_s} \;\le\; \exp(K_s \lambda^2)$$
   for ALL `|λ| ≤ 1` (using `0 ≤ 1 - 2^{-P} ≤ 1` and step 3).
5. **Two-sided stride Chernoff bound (zero linear tail!)**:
   Fix `s : Fin L` and `t_s := t / L > 0`.
   - **Case 1 (`(K_s : ℝ) < t_s`)**: Since `0 ≤ Y_s(t) ≤ K_s` and `0 ≤ K_s p_w ≤ K_s`, `|Y_s(t) - K_s p_w| ≤ K_s < t_s`, so the bad event is **empty** (sum `= 0 ≤ 2 * exp(-t^2 / (8 L n))`).
   - **Case 2 (`t_s ≤ (K_s : ℝ)`)**: Then `K_s ≥ 1` and `λ := t_s / (2 * K_s)` satisfies **`0 < λ ≤ 1/2 < 1`**!
     Applying Markov's inequality at `+λ` (upper tail `Y_s - K_s p_w ≥ t_s`) and `-λ` (lower tail `-(Y_s - K_s p_w) ≥ t_s`) gives:
     $$\sum_{t : |Y_s(t) - K_s p_w| \ge t_s} \mathrm{geomTupleWeight}(t) \;\le\; 2 \exp(K_s \lambda^2 - \lambda t_s) = 2 \exp\!\left(-\frac{t_s^2}{4 K_s}\right).$$
     Since `K_s ≤ j / L + 1 ≤ n / L + 1 ≤ 2 n / L` (using `L ≤ n`), we have `4 K_s ≤ 8 n / L`, so `t_s^2 / (4 K_s) ≥ (t^2 / L^2) / (8 n / L) = t^2 / (8 L n)`!
6. **Union bound over `s : Fin L`**:
   By the triangle inequality, `|∑_s (Y_s - K_s p_w)| ≥ t` implies `∃ s : Fin L, |Y_s - K_s p_w| ≥ t / L`. Summing step 5 over `s : Fin L` gives `≤ 2 L * exp(-t^2 / (8 L n))`.
   Finally, a union bound over `j ∈ Finset.Icc 1 n` at `t = C * √n` yields `≤ 2 L n * exp(-C^2 / (8 L))`. `□`

---

### Lemma 2.2 (`syr_cyl_max_dev_dyadic_count_le` & `syracuse_cyl_flln_odd_superpoly`): Scale-Invariant Weak-`L²` Pushforward for `BadCyl`

**Definitions**:
```lean
/-- Scale-invariant cylinder deviation bad event on odd integers `N` up to horizon
`⌊((1 - θ) / log (4/3)) * log N⌋₊`. -/
def BadCyl (w : List ℕ) (θ η : ℝ) (N : ℕ) : Prop :=
  Odd N ∧ ∃ m ≤ ⌊((1 - θ) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ)⌋₊,
    η * Real.log (N : ℝ) < |(cylCount w m N : ℝ) - cylWeight w * (m : ℝ)|
```

**Single-block dyadic cylinder deviation (`syr_cyl_max_dev_dyadic_count_le`)**:
Let `L := w.length ≥ 1`, `∀ v ∈ w, 1 ≤ v`, `M_w := w.foldl max 0`, `X ≥ 16`, `n := ⌊(log X / log 2) / 5⌋₊`.
Whenever `log X / log 2 ≥ 15 * L + 15` (so `n ≥ L` and `n' := 3 * (n + L)` satisfies `3 + n' ≤ (4/5) * (log X / log 2)`, i.e., `8 * 2^{n'} ≤ X` and `2^{n'} / X ≤ X^{-1/5}`), set `P := max n' M_w`.
Applying Lemma 1.0 (`dyadicOdd_syracuseVals_tv` at `n_tot := n + L, n', P`) + Lemma 2.1 + `cylCount_eq_listCylCount`:
$$\frac{\#\{N \in \mathrm{dyadicOdd}\; X \mid \exists j \le n,\; C \sqrt{n} < |\mathrm{cylCount}\; w\; j\; N - p_w j|\}}{(\mathrm{dyadicOdd}\; X).\mathrm{card}}$$
$$\le\; 2 L n \exp\!\left(-\frac{C^2}{8 L}\right) + \frac{24 \cdot 2^{3(n + L)}}{X} + 2 \left(\frac{8}{9}\right)^{n + L} + (n + L) \left(\frac{1}{2}\right)^{3(n + L)}.$$
Choosing `C_cyl(X) := √(8 * L * (A + 4) * log (log X))` makes the RHS `≤ C_{w, A} / (log X)^{A + 2}` for all `X ≥ X_0(w, A)` while `C_cyl(X) * √n = O(√(log X · log log X)) = o(log X)`!

**Weak-`L²` Pushforward Step (`badCyl_pushforward_hstep`) — Exact Mirror of `TaoFLLN.badSum_pushforward_hstep`!**:
Fix `w` (`L ≥ 1`, `∀ v ∈ w, 1 ≤ v`), `θ ∈ (0, 19/20)`, `η > 0`, `A : ℕ`.
Set `E_cyl_blk X N := ∃ j ≤ n, C_cyl(X) * √n < |cylCount w j N - p_w j|`,
`E_in N := BadCyl w θ η N ∧ ¬ E_cyl_blk X N`, and
`E_out N' := BadCyl w (min (19/20) ((105/100) * θ)) η N'`.

**Verification of `hstep`** (for `X ≥ X_step(w, θ, η, A)`, `N ∈ dyadicOdd X`, `E_in N`, and `|S_n(N) - 2 n| ≤ C_sum(X) * √n`):
1. `C_cyl(X) * √n ≤ (1/200) * η * log X` and `C_sum(X) * √n ≤ (1/200) * min η θ * log X` for `X ≥ X_step`.
2. From `BadCyl w θ η N`, pick `m ≤ ⌊((1 - θ)/log(4/3)) log N⌋₊` with `|cylCount w m N - p_w m| > η log N`.
3. Since `¬ E_cyl_blk X N`, `∀ j ≤ n, |cylCount w j N - p_w j| ≤ C_cyl √n ≤ (1/100) η log N < η log N`, forcing **`n < m`**.
4. Write `m = n + m'`, `N' := syracuseIter n N`. By **exact additivity (`cylCount_add`)**:
   `|(cylCount w m' N' : ℝ) - p_w m'| ≥ |cylCount w m N - p_w m| - |cylCount w n N - p_w n| > (99/100) η log N`.
5. By `TaoFLLN.syracuse_single_block_log_sandwich` (using `|S_n(N) - 2 n| ≤ C_sum √n`, IDENTICAL to `TaoFLLN.lean:1296-1350`):
   - `log N' ≤ (95/100) log N`, hence `η log N' ≤ (95/100) η log N < (99/100) η log N < |cylCount w m' N' - p_w m'|` (**preserving `η` with ZERO degradation!**), AND
   - `m' ≤ ⌊((1 - θ') / log(4/3)) * log N'⌋₊` where `θ' := min (19/20) ((105/100) * θ)`.
   Hence `E_out N'` holds!
6. **Weak-`L²` induction & base case**:
   - **Base case (`θ ≥ 19/20`)**: For `N ∈ dyadicOdd X` (`log X ≥ 200`), `⌊((1 - θ) / log(4/3)) log N⌋₊ ≤ (1/20) / (1/4) * log X = (1/5) log X < n = ⌊(log X / log 2) / 5⌋₊` (since `1 / (5 log 2) > 1 / 3.5 = 2/7 > 1/5`!). Thus every `m` in `BadCyl w θ η N` ALREADY satisfies `m ≤ n`, so `BadCyl w θ η N ⊆ E_cyl_blk X N` directly (**zero Korec, zero recursion**)!
   - **Inductive step (`θ < 19/20 ↦ θ' = min (19/20) ((105/100) θ)`)**:
     Decompose `dyadicOdd X ∩ BadCyl w θ η ⊆ (dyadicOdd X ∩ E_cyl_blk X) ∪ (dyadicOdd X ∩ E_in)`.
     Bound the first term by `syr_cyl_max_dev_dyadic_count_le` (`≤ C_1 / (log X)^{A+2}`), and bound `E_in` by `TaoWeakL2Pushforward.syr_pushforward_dyadic_weakL2_bound` (identical 5-term bound as `TaoFLLN.lean:1420-1690`!) using the inductive hypothesis at `(θ', η, A' := 2 * A + 14)`!
     In `K ≤ ⌈log((19/20) / ε) / log(105/100)⌉` finite induction steps, we obtain `syracuse_cyl_flln_odd_superpoly`:
     $$\forall \varepsilon \in (0, 1),\; \eta > 0,\; A \in \mathbb{N},\; \exists C > 0,\; \forall X \ge 2,\quad \#\bigl(\mathrm{Icc}\; 1\; X \cap \mathrm{BadCyl}\; w\; \varepsilon\; \eta\bigr) \;\le\; \frac{C X}{(\log X)^A}.$$
   - **Odd-to-all lift (`syracuse_cyl_flln_all_superpoly`)**: Identical to `TaoFLLN.syracuse_partial_sum_flln_all_superpoly` (splitting by `twoVal n < a_0(X)` and `n ≥ √X`, adjusting `ε` slightly to absorb `twoVal n = O(log log X)`). `□`

---

### Theorem 2A (`tao_cylinder_freq_rpow_superpoly` & `tao_cylinder_freq_natDensityOne`)

**Theorem 2A-1 (`n^ε` superpolynomial cylinder law)**:
Let `w : List ℕ` (`w.length ≥ 1`, `∀ v ∈ w, 1 ≤ v`), `ε ∈ (0, 1)`, `δ > 0`, `A : ℕ`. Set `T_ε(n) := ⌊((1 - ε) / log (4/3)) * log n⌋₊`. Then there exists `C > 0` such that for all `X ≥ 2`, the number of `n ∈ Finset.Icc 2 X` failing
$$\mathrm{reachesLe}\; (n^\varepsilon)\; (\mathrm{stripTwos}\; n) \;\wedge\; \left|\frac{\mathrm{cylCount}\; w\; (T_\varepsilon(n))\; (\mathrm{stripTwos}\; n)}{T_\varepsilon(n)} - \mathrm{cylWeight}\; w\right| < \delta$$
$$\wedge\; \left|\frac{\mathrm{cylCount}\; w\; (\mathrm{firstPassageTime}\; (n^\varepsilon)\; (\mathrm{stripTwos}\; n))\; (\mathrm{stripTwos}\; n)}{\mathrm{firstPassageTime}\; (n^\varepsilon)\; (\mathrm{stripTwos}\; n)} - \mathrm{cylWeight}\; w\right| < \delta$$
is `≤ C * X / (Real.log X)^A`.

**Proof**:
1. For `T_ε(n)`: Take `η := (δ / 2) * ((1 - ε) / log(4/3))` in `syracuse_cyl_flln_all_superpoly`. Since `T_ε(n) / log n → (1 - ε) / log(4/3)`, `|cylCount w T_ε N - p_w T_ε| ≤ η log n` immediately gives `|cylCount w T_ε N / T_ε - p_w| < δ` for `n ≥ √X ≥ X_0`.
2. For `τ := firstPassageTime (n^ε) N`: Intersect `syracuse_cyl_flln_all_superpoly` at `(ε / 2, η := (δ / 4) * ((1 - ε) / log(4/3)), A)` with `TaoFLLN.tao_hitting_time_rpow_syracuse_superpoly` at `(ε, δ_hit := (ε / 4) / log(4/3), A)`. Then `τ ≤ T_{ε/2}(n)` AND `τ ≥ ((1 - ε) / log(4/3) - δ_hit) log n ≥ (1/2) ((1 - ε) / log(4/3)) log n`, so `|cylCount w τ N - p_w τ| / τ ≤ η log n / τ < δ`! `□`

**Theorem 2A-2 (`HasNatDensityOne` down to every diverging `f(n) = o(n^ε)`)**:
Let `w : List ℕ` (`w.length ≥ 1`, `∀ v ∈ w, 1 ≤ v`), `f : ℕ → ℝ` with `f → +∞` and `∀ ε > 0, eventually f n ≤ n^ε`, and `δ > 0`. Then:
$$\mathrm{HasNatDensityOne}\!\left(\mathrm{fun}\; n \Rightarrow \mathrm{reachesLe}\; (f\; n)\; (\mathrm{stripTwos}\; n) \;\wedge\; \left|\frac{\mathrm{cylCount}\; w\; (\mathrm{firstPassageTime}\; (f\; n)\; (\mathrm{stripTwos}\; n))\; (\mathrm{stripTwos}\; n)}{\mathrm{firstPassageTime}\; (f\; n)\; (\mathrm{stripTwos}\; n)} - \mathrm{cylWeight}\; w\right| < \delta\right).$$

**Proof (10 lines via Lemma 1.0b!)**:
1. Set `ε := min (1 / 4) (δ / 8) > 0` and `T_ε(n) := ⌊((1 - ε) / log (4/3)) * log n⌋₊`.
2. Intersect TWO `HasNatDensityOne` events:
   - Theorem 2A-1 at `(ε, δ / 4, A := 1)` + `hasNatDensityOne_of_Icc2_log_saving`: `|cylCount w T_ε N / T_ε - p_w| < δ / 4`.
   - `LagariasWeissLaw.lagarias_weiss_syracuse_natDensityOne` for `f` at `δ_1 := (ε / 2) / log (4/3)`: `reachesLe (f n) N` and `|τ / log n - 1 / log (4/3)| < (ε / 2) / log (4/3)` (where `τ := firstPassageTime (f n) N`).
3. For `n` large enough (`log n ≥ 4 / ε`), `1 ≤ T_ε(n) < τ` AND:
   $$\frac{\tau - T_\varepsilon(n)}{\tau} \;\le\; \frac{(3 \varepsilon / 2) / \log(4/3) \cdot \log n + 1}{(1 - \varepsilon / 2) / \log(4/3) \cdot \log n} \;\le\; \frac{2 \varepsilon}{1 - 1/8} < 3 \varepsilon \le \frac{3 \delta}{8}.$$
4. By Lemma 1.0b (`empFreq_tail_stability`) applied to `t ↦ cylCount w t N` at `t₁ = T_ε(n) ≤ t₂ = τ`:
   $$\left|\frac{\mathrm{cylCount}\; w\; \tau\; N}{\tau} - p_w\right| \le \left|\frac{\mathrm{cylCount}\; w\; \tau\; N}{\tau} - \frac{\mathrm{cylCount}\; w\; T_\varepsilon\; N}{T_\varepsilon}\right| + \left|\frac{\mathrm{cylCount}\; w\; T_\varepsilon\; N}{T_\varepsilon} - p_w\right| < \frac{3 \delta}{8} + \frac{\delta}{4} < \delta. \quad \square$$

---

### Theorem 2B (`tao_syrMeasure_birkhoff_rpow_superpoly` & `tao_syrMeasure_birkhoff_natDensityOne`): Exact `3`-Adic `syrMeasure` Birkhoff Equidistribution

**Definition**:
```lean
/-- Empirical `3`-adic residue counter along the first `T` Syracuse steps of `N`. -/
def syrModCount (m : ℕ) (r : ZMod (3 ^ m)) (T N : ℕ) : ℕ :=
  ((Finset.range T).filter (fun j => (syracuseIter j N : ZMod (3 ^ m)) = r)).card
```

**Statement (Both `n^ε` superpolynomial AND `f(n) = o(n^ε)` `HasNatDensityOne`)**:
For every `m ≥ 1`, `r : ZMod (3^m)`, `δ > 0`:
1. **At `n^ε` (`O_{m, ε, δ, A}(X / (log X)^A)` exceptions)**: For every `ε ∈ (0, 1)` and `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`, the number of `n ∈ Icc 2 X` failing
   `reachesLe (n^ε) (stripTwos n) ∧ |syrModCount m r T (stripTwos n) / T - syrMeasure m r| < δ`
   (both for `T = T_ε(n)` and for `T = firstPassageTime (n^ε) (stripTwos n)`) is `≤ C * X / (Real.log X)^A`.
2. **Down to every diverging `f(n) = o(n^ε)` (`HasNatDensityOne`)**:
   $$\mathrm{HasNatDensityOne}\!\left(\mathrm{fun}\; n \Rightarrow \mathrm{reachesLe}\; (f\; n)\; (\mathrm{stripTwos}\; n) \;\wedge\; \left|\frac{\mathrm{syrModCount}\; m\; r\; (\mathrm{firstPassageTime}\; (f\; n)\; (\mathrm{stripTwos}\; n))\; (\mathrm{stripTwos}\; n)}{\mathrm{firstPassageTime}\; (f\; n)\; (\mathrm{stripTwos}\; n)} - \mathrm{syrMeasure}\; m\; r\right| < \delta\right).$$

**Complete Proof (~25 Lines of Pure Arithmetic from Theorem 2A + `TaoReduction.sum_bounded_tuples_eq_syrKernel`!)**:
Fix `m ≥ 1`, `r : ZMod (3^m)`, `δ > 0`.
1. **Choose finite period-aligned valuation cutoff `B := Q * syrPeriod m`**:
   Since `syrPeriod m = 2 * 3^{m - 1} ≥ 2`, choose `Q ≥ 1` so that `1 - (1 - (1/2)^B)^m < δ / 4` (by Bernoulli's inequality, `1 - (1 - 2^{-B})^m ≤ m / 2^B`, so any `Q` with `2^{Q * syrPeriod m} > 4 * m / δ` suffices!).
   Let `W_all : Finset (Fin m → Fin B) := Finset.univ` (`M := W_all.card = B ^ m ≥ 1`).
   For each `t : Fin m → Fin B`, let `word(t) : List ℕ := List.ofFn (fun i => (t i).val + 1)` (injective in `t`, length `m ≥ 1`, every entry `≥ 1`).
   Define the target subset:
   `W_r := W_all.filter (fun t => syrWalkMod m (word t) 0 = r)`.
2. **Exact weight identities (zero extra work — direct from `TaoReduction` + `LogDensity`!)**:
   - By `TaoReduction.sum_bounded_tuples_eq_syrKernel hm Q m 0 r` and the **definitional equality** `syrMeasure m r = syrKernel m m 0 r` (`LogDensity.lean:1368`, literally `rfl`!):
     $$\sum_{t \in W_r} \mathrm{cylWeight}(\mathrm{word}\; t) \;=\; \left(1 - 2^{-B}\right)^m \cdot \mathrm{syrMeasure}\; m\; r.$$
   - Summing over `W_all` (or `sum_geomTupleWeight m B`):
     $$\sum_{t \in W_{\mathrm{all}}} \mathrm{cylWeight}(\mathrm{word}\; t) \;=\; \left(1 - 2^{-B}\right)^m.$$
3. **Deterministic `3`-adic sandwich for EVERY `T ≥ m` and EVERY `N : ℕ`**:
   For every `j ∈ [m, T)`, write `j = i + m` with `i ∈ Finset.range (T - m)`.
   By `LogDensity.syrWalkMod_realizes_syracuseIter m m (syracuseIter i N)` and `LogDensity.syrWalkMod_indep_of_le_length m (syracuseVals m (syracuseIter i N)) (by rw [syracuseVals_length]) _ 0`:
   $$\bigl(\mathrm{syracuseIter}\; (i + m)\; N : \mathrm{ZMod}\; (3^m)\bigr) \;=\; \mathrm{syrWalkMod}\; m\; \bigl(\mathrm{syracuseVals}\; m\; (\mathrm{syracuseIter}\; i\; N)\bigr)\; 0!!$$
   Since the sets `{i < T - m | syracuseVals m (syracuseIter i N) = word t}` are **pairwise disjoint** across `t ∈ W_all`:
   - **Lower sandwich**: Every `i < T - m` matching some `t ∈ W_r` produces `j = i + m < T` with `(S^j N : ZMod (3^m)) = r`, hence:
     $$\sum_{t \in W_r} \mathrm{cylCount}\; (\mathrm{word}\; t)\; (T - m)\; N \;\le\; \mathrm{syrModCount}\; m\; r\; T\; N.$$
   - **Upper sandwich**: Every `j < T` with `(S^j N : ZMod (3^m)) = r` is EITHER `j < m` (at most `m` indices), OR `j = i + m` where `syracuseVals m (S^i N)` matches some `t ∈ W_r`, OR `j = i + m` where `syracuseVals m (S^i N)` has an entry `> B` (not matching any `t ∈ W_all` — at most `(T - m) - ∑_{t ∈ W_all} cylCount (word t) (T - m) N` indices!). Hence:
     $$\mathrm{syrModCount}\; m\; r\; T\; N \;\le\; m + \sum_{t \in W_r} \mathrm{cylCount}\; (\mathrm{word}\; t)\; (T - m)\; N + \left((T - m) - \sum_{t \in W_{\mathrm{all}}} \mathrm{cylCount}\; (\mathrm{word}\; t)\; (T - m)\; N\right).$$
4. **Finite union bound of Theorem 2A over the `M = B^m` words `word t` (`t ∈ W_all`)**:
   Apply Theorem 2A-1 (for `n^ε`) with tolerance `δ' := δ / (4 * M)` to each of the `M` words `word t` (`t ∈ W_all`)!
   Outside a finite union of `M` superpolynomial exception sets (total count `≤ (∑_{t ∈ W_all} C_t) * X / (log X)^A`), for EVERY `t ∈ W_all`:
   `|(cylCount (word t) (T - m) N : ℝ) / (T - m) - cylWeight (word t)| < δ / (4 * M)`
   *(using Lemma 1.0b with `t₁ = T - m`, `t₂ = T` to pass from `T` to `T - m`, paying at most `m / T < δ / 8` for `T > 8 m / δ`)*.
   Plugging these `M` bounds into the lower and upper sandwiches (and noting `0 ≤ syrMeasure m r ≤ 1`):
   - Lower bound on `syrModCount m r T N / T`:
     $$\ge \frac{T - m}{T} \left(\left(1 - 2^{-B}\right)^m \mathrm{syrMeasure}\; m\; r - \frac{\delta}{4}\right) > \mathrm{syrMeasure}\; m\; r - \frac{m}{T} - \frac{\delta}{4} - \frac{\delta}{4} > \mathrm{syrMeasure}\; m\; r - \delta.$$
   - Upper bound on `syrModCount m r T N / T`:
     $$\le \frac{m}{T} + \left(\left(1 - 2^{-B}\right)^m \mathrm{syrMeasure}\; m\; r + \frac{\delta}{4}\right) + \left(1 - \left(1 - 2^{-B}\right)^m + \frac{\delta}{4}\right) < \mathrm{syrMeasure}\; m\; r + \delta.$$
5. **Deduction of `HasNatDensityOne` down to `f(n) = o(n^ε)`**:
   Identical 10-line application of Lemma 1.0b (`empFreq_tail_stability`) to `T ↦ syrModCount m r T N` (which satisfies `c 0 = 0` and `c t ≤ c (t + 1) ≤ c t + 1`!) between `t₁ = T_ε(n)` and `t₂ = firstPassageTime (f n) N` (`ε := min (1/4) (δ/8)`). `□`

---

## §4. Theorem 3: Exact `1/3` Odd / `2/3` Even Collatz Parity Law, Exact `τ^{Col}/τ^{Syr} → 3`, & Exact Average Halving `S_{τ^{Syr}}/τ^{Syr} → 2`

**Target File**: `Collatz/TaoBirkhoffErgodic.lean` (final section, ~300 LOC).

### Exact Definitions & Zero-Error Deterministic Hit Identity

```lean
/-- Number of odd Collatz steps (`3k + 1`) among the first `K` steps starting from `n`. -/
def collatzOddSteps (K n : ℕ) : ℕ :=
  ((Finset.range K).filter (fun k => collatzIter k n % 2 = 1)).card

/-- Number of even Collatz steps (`k / 2`) among the first `K` steps starting from `n`. -/
def collatzEvenSteps (K n : ℕ) : ℕ :=
  ((Finset.range K).filter (fun k => collatzIter k n % 2 = 0)).card
```

### Lemma 3.0 (`collatzOddSteps_collatzFirstPassageTime_eq`): Exact Hit Identity (Zero Approximation Error!)

**Statements**:
1. **Exact partition**: `∀ K n, collatzOddSteps K n + collatzEvenSteps K n = K`.
2. **Exact parity along Collatz blocks**: For `1 ≤ n`, set `a := twoVal n`, `N := stripTwos n`, `t_j := a + syracuseCollatzSteps j N`:
   - `∀ k < a, collatzIter k n % 2 = 0` (`collatzIter k n = 2^{a - k} * N`);
   - `∀ j, collatzIter t_j n % 2 = 1` (`collatzIter t_j n = S^j(N)` is odd);
   - `∀ j k, t_j < k → k < t_{j + 1} → collatzIter k n % 2 = 0` (`collatzIter (t_j + 1 + s) n = 2^{v_j - s} * S^{j + 1}(N)` for `0 ≤ s < v_j`).
3. **Exact checkpoint counts**:
   - `∀ K ≤ a, collatzOddSteps K n = 0`;
   - `∀ j K, t_j < K → K ≤ t_{j + 1} → collatzOddSteps K n = j + 1`;
   - `∀ m, collatzOddSteps t_m n = m` and `collatzEvenSteps t_m n = a + (syracuseVals m N).sum`.
4. **EXACT HIT IDENTITY**: For ALL `n ≥ 1` and ALL `B : ℝ` with `hr : reachesLe B (stripTwos n)`:
   $$\mathrm{collatzOddSteps}\; (\mathrm{collatzFirstPassageTime}\; B\; n)\; n \;=\; \mathrm{firstPassageTime}\; B\; (\mathrm{stripTwos}\; n).$$

**Proof of (4) (5 lines!)**:
Let `m_* := firstPassageTime B N` and `K := collatzFirstPassageTime B n`.
- If `m_* = 0`: by `TaoFLLN.collatzFirstPassageTime_le_add_syracuseCollatzSteps`, `K ≤ a + syracuseCollatzSteps 0 N = a`, so (3) gives `collatzOddSteps K n = 0 = m_*`.
- If `1 ≤ m_*`: by `TaoFLLN.add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime` and `TaoFLLN.collatzFirstPassageTime_le_add_syracuseCollatzSteps`, `t_{m_* - 1} < K ≤ t_{m_*}`, so (3) gives `collatzOddSteps K n = (m_* - 1) + 1 = m_*`! `□`

---

### Lemma 3.1 (`syracuse_last_val_o_log_natDensityOne`): Controlling the Final Valuation `v_{τ - 1}` via Deterministic Anchor `T_0`

*(Resolves the subtle edge case where a single giant valuation jumps straight across a random `n^ε`-threshold so `firstPassageTime (n^{ε_0}) N = firstPassageTime (f n) N`!)*

**Statement**:
For every `f : ℕ → ℝ` with `f → +∞` and `∀ ε > 0, eventually f n ≤ n^ε`, and every `δ' > 0`:
$$\mathrm{HasNatDensityOne}\!\left(\mathrm{fun}\; n \Rightarrow \mathrm{reachesLe}\; (f\; n)\; (\mathrm{stripTwos}\; n) \;\wedge\; 1 \le \mathrm{firstPassageTime}\; (f\; n)\; (\mathrm{stripTwos}\; n) \;\wedge\; (\mathrm{syracuseVal}\; (\mathrm{syracuseIter}\; (\mathrm{firstPassageTime}\; (f\; n)\; (\mathrm{stripTwos}\; n) - 1)\; (\mathrm{stripTwos}\; n)) : \mathbb{R}) < \delta' \cdot \mathrm{Real.log}\; (n : \mathbb{R})\right).$$

**Complete Proof (12 lines, Zero Jump Gap!)**:
1. Set `ε_0 := min (1 / 8) (δ' / 12) > 0` and deterministic anchor `T_0(n) := ⌊((1 - ε_0 / 2) / Real.log (4 / 3)) * Real.log n⌋₊`.
2. Intersect two `HasNatDensityOne` events:
   - `TaoFLLN.tao_flln_uniform_trajectory_superpoly` at `(ε_0 / 2, ε_0 / 4, A := 1)` + `hasNatDensityOne_of_Icc2_log_saving`: for all `m ≤ T_0(n)`, `|log(S^m N) / log n - (1 - (log(4/3)/log n) m)| < ε_0 / 4`.
   - `LagariasWeissLaw.lagarias_weiss_syracuse_natDensityOne` for `f` at `δ_1 := ε_0`: `reachesLe (f n) N` and `τ := firstPassageTime (f n) N < (1 / log(4/3) + ε_0) * log n`.
3. Take `n` large enough that `f n ≤ n^{ε_0 / 4}` (by `hf_sub (ε_0 / 4)`) and `log n ≥ max (4 * log(4/3) / ε_0) (4 / δ')`:
   - **Deterministic strict separation `T_0(n) < τ`**: For every `m ≤ T_0(n)`, `log(S^m N) / log n > ε_0 / 2 - ε_0 / 4 = ε_0 / 4`, so `S^m(N) > n^{ε_0 / 4} ≥ f n`. Hence `T_0(n) < τ` (so `1 ≤ τ` and `T_0(n) ≤ τ - 1`)!
   - **Anchor size bound**: At `m = T_0(n)`, `log(S^{T_0}(N)) / log n < ε_0 / 2 + log(4/3) / log n + ε_0 / 4 < ε_0`, so `S^{T_0}(N) < n^{ε_0}`.
   - **Step gap**: `(τ - 1) - T_0(n) = τ - (T_0(n) + 1) < (1/log(4/3) + ε_0) log n - ((1 - ε_0/2)/log(4/3)) log n = ((ε_0/2)/log(4/3) + ε_0) log n < 3 ε_0 log n` (using `log(4/3) > 1/4`).
   - **Exponential bound (`Odd (S^{T_0}(N))`)**:
     `S^{τ - 1}(N) ≤ 2^{(τ - 1) - T_0} * S^{T_0}(N) < 2^{3 ε_0 log n} * n^{ε_0} = n^{(3 log 2 + 1) ε_0} < n^{4 ε_0}` (since `3 log 2 + 1 < 3.1 < 4`).
   - **Valuation bound**:
     `2^{v_{τ - 1}} ≤ 2^{v_{τ - 1}} * S^τ(N) = 3 S^{τ - 1}(N) + 1 ≤ 4 S^{τ - 1}(N) < 4 * n^{4 ε_0}`,
     taking `log` gives `v_{τ - 1} < 2 + (4 / log 2) ε_0 log n < 2 + 6 ε_0 log n ≤ (δ'/2) log n + (δ'/2) log n = δ' log n`! `□`

---

### Theorem 3A (`collatz_parity_law_rpow_superpoly`) & Theorem 3B (`collatz_parity_law_natDensityOne`)

**Theorem 3A (`n^ε` superpolynomial parity & average-halving law)**:
For every `ε ∈ (0, 1)`, `δ > 0`, and `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`, the number of `n ∈ Finset.Icc 2 X` failing (with `N := stripTwos n`, `τ := firstPassageTime (n^ε) N`, `τ_C := collatzFirstPassageTime (n^ε) n`):
1. `reachesLe (n^ε) N ∧ collatzReachesLe (n^ε) n ∧ 1 ≤ τ ∧ 1 ≤ τ_C`,
2. `|(collatzOddSteps τ_C n : ℝ) / τ_C - 1 / 3| < δ`,
3. `|(collatzEvenSteps τ_C n : ℝ) / τ_C - 2 / 3| < δ`,
4. `|(τ_C : ℝ) / τ - 3| < δ`, AND
5. `|((syracuseVals τ N).sum : ℝ) / τ - 2| < δ`

is `≤ C * X / (Real.log X)^A`.

**Proof**:
Intersect `TaoFLLN.tao_hitting_time_rpow_superpoly` at `(ε, δ_1, A)` with `TaoFLLN.syracuse_partial_sum_flln_all_superpoly` at `(ε / 2, η_1, A)` for small `δ_1, η_1 > 0` depending only on `(ε, δ)`:
- By Lemma 3.0(4), `collatzOddSteps τ_C n = τ`, so `(collatzOddSteps τ_C n) / τ_C = τ / τ_C = (τ / log n) / (τ_C / log n) → ((1 - ε)/log(4/3)) / (3(1 - ε)/log(4/3)) = 1/3`, `(collatzEvenSteps τ_C n) / τ_C = 1 - τ / τ_C → 2/3`, and `τ_C / τ → 3`.
- Since `τ ≤ T_{ε/2}(n)` (for `δ_1 ≤ (ε/4)/log(4/3)`), `syracuse_partial_sum_flln_all_superpoly` gives `|S_τ(N) - 2 τ| ≤ η_1 log n`, hence `|S_τ(N) / τ - 2| ≤ η_1 / ((1 - ε)/log(4/3) - δ_1) < δ`. `□`

**Theorem 3B (`HasNatDensityOne` down to every diverging `f(n) = o(n^ε)`, plus AP version)**:
For every `f : ℕ → ℝ` with `f → +∞` and `∀ ε > 0, eventually f n ≤ n^ε`, and every `δ > 0`, `HasNatDensityOne` holds for the conjunction of (1)–(5) above with `n^ε` replaced by `f n`!

**Proof**:
1. Items (1)–(4) follow immediately from `LagariasWeissLaw.lagarias_weiss_joint_natDensityOne` (at sufficiently small `δ_1 > 0`) + Lemma 3.0 (`collatzOddSteps τ_C n = τ`, `collatzOddSteps + collatzEvenSteps = τ_C`)!
2. Item (5) (`|S_τ(N) / τ - 2| < δ`): Intersect `lagarias_weiss_joint_natDensityOne` (at `δ_1`), `LagariasWeissLaw.upperNatDensity_twoVal_ge_log_eq_zero` (at `c := δ / 2`), and Lemma 3.1 (`v_{τ - 1} < (δ / 2) log n`).
   From `t_{τ - 1} < τ_C ≤ t_τ` (`1 ≤ τ`):
   - `τ_C ≤ a + τ + S_τ` (`syracuseCollatzSteps_eq_add_sum`), so `S_τ / τ ≥ τ_C / τ - 1 - a / τ`;
   - `a + (τ - 1) + S_{τ - 1} < τ_C` and `S_τ = S_{τ - 1} + v_{τ - 1}` (using `syracuseVals_add (τ - 1) 1 N`), so `S_τ / τ < τ_C / τ - 1 + (1 + v_{τ - 1}) / τ`.
   Since `τ / log n > 2`, `a / τ < δ / 4`, `(1 + v_{τ - 1}) / τ < δ / 3`, and `|τ_C / τ - 3| < δ / 3`, we conclude `|S_τ(N) / τ - 2| < δ`!
3. **AP Corollary (`collatz_parity_law_ap_natDensityOne`)**: Immediate via `f_tilde m := f ((m - b) / a)` and `upperNatDensity (fun n => P (a * n + b)) ≤ a * upperNatDensity P = 0`. `□`

---

## §5. Lean 4 Formalization Architecture & Honest Mathematical Frontiers

### Clean Two-Module Zero-Conflict Split

| New Module | Imports | Public Theorems | Est. LOC |
|---|---|---|---|
| `Collatz/TaoCramerPeak.lean` | `Collatz.LagariasWeissLaw` (transitively pulls `TaoFLLN`, `TaoProp108`, `TaoNaturalDensityCore`, `TaoSection2`, `Basic`) | `dyadicOdd_syracuseVals_tv`, `empFreq_tail_stability`, `collatz_peak_le_four_mul_syracuse_peak`, `geomTrunc_doob_supermartingale_max_le`, `syracuseIter_lt_ratio_add_one_mul`, `tao_cramer_peak_rpow_superpoly`, `tao_cramer_peak_rpow_syracuse_superpoly`, `collatz_post_rpow_peak_lt_self`, `tao_cramer_peak_cutoff_quant_natDensity`, `tao_linear_peak_natDensityOne`, `tao_linear_peak_ap_natDensityOne` | **~850 LOC** |
| `Collatz/TaoBirkhoffErgodic.lean` | `Collatz.TaoCramerPeak`, `Collatz.TaoReduction` | `cylCount`, `cylWeight`, `cylCount_add`, `geomTrunc_cylCount_chernoff`, `geomTrunc_cylCount_max_chernoff`, `syracuse_cyl_flln_odd_superpoly`, `tao_cylinder_freq_rpow_superpoly`, `tao_cylinder_freq_natDensityOne`, `syrModCount`, `tao_syrMeasure_birkhoff_rpow_superpoly`, `tao_syrMeasure_birkhoff_natDensityOne`, `collatzOddSteps`, `collatzEvenSteps`, `collatzOddSteps_collatzFirstPassageTime_eq`, `tao_collatz_parity_law_rpow_superpoly`, `tao_collatz_parity_law_natDensityOne`, `tao_collatz_parity_law_ap_natDensityOne` | **~1,200 LOC** |

- **Zero edits** to any existing `.lean` file in `Collatz/` (only add imports to `Collatz.lean` / canonical checks in `Collatz/Verify.lean` after build verification).
- **Zero `MeasureTheory`, zero `tsum`, zero `sorry`**, strictly standard axioms `{propext, Classical.choice, Quot.sound}`.
- **Parallelizability**: If two builders work simultaneously, `Collatz/TaoCramerPeak.lean` and `Collatz/TaoBirkhoffErgodic.lean` can be developed cleanly in parallel (sharing the tiny ~60 LOC `dyadicOdd_syracuseVals_tv` + `empFreq_tail_stability` either via a tiny shared `Collatz/TaoDyadicTV.lean` or by building `TaoCramerPeak.lean` first).

### Honest Assessment of Remaining Open Mathematical Frontiers

1. **Stopping at `1` (`f(n) = 1`) vs. arbitrarily slowly diverging `f(n) → +∞`**:
   Theorems 1C, 2A-2, 2B, and 3B reach **every** diverging `f(n) → +∞` (with `f(n) = o(n^ε)` where lower bounds are required), matching the absolute boundary of Tao's (2019) method. Reaching `f(n) = 1` (the full Collatz conjecture, or even natural density `1` of `ReachesOne`) remains genuinely open because the finite-modulus `3`-adic mixing engine loses control once an orbit enters a fixed bounded window `[1, N₀]`.
2. **Matching Lower Tail `c_0 / Λ` for the Cramér–Lundberg Law**:
   Theorem 1A establishes the sharp upper tail `≤ 8 / Λ + O_A((log X)^{-A})` (and `≤ 2 / Λ` for Syracuse), matching the exact exponent `Λ^{-1}` predicted by Cramér–Lundberg renewal theory (`𝔼[3 / 2^v] = 1`). Proving the matching asymptotic constant `lim_{Λ → ∞} Λ · d(M_f(n) ≥ Λ n) = c_* > 0` (the renewal overshoot constant of the Syracuse random walk) requires the Spitzer–Wiener–Hopf overshoot renewal limit on top of `dyadicOdd_syracuseVals_tv`, which is naturally accessible from our same single-block `dyadicOdd_syracuseVals_tv` + FLLN Regime-II reduction if desired in a future stage.
3. **Sub-polynomial `n^ε` vs. `O((log X)^{-A})` in Theorem 1B**:
   In Theorem 1B, the error term `K_η (log N₀)^{-1/10 + η}` inherits the exact exponent from `LagariasWeissLaw.tao_timed_cutoff_quant_natDensity` (coming from Tao's `Prop 1.10` log-density decay `(log N₀)^{-1/5}` lifted via weak-`L²` Cauchy–Schwarz exponent `1/2 - η`). Improving `(log N₀)^{-1/10 + η}` to `(log N₀)^{-c}` with larger `c` requires strengthening Tao's Proposition 1.10 itself.
